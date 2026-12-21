//! Optional Vampire first-order theorem prover backend for deciding holdout formulas.
//!
//! Invokes the `vampire` CLI over stdin/stdout using SMT-LIB2 with non-negativity
//! guards over `Int` to model N = {0, 1, 2, ...}. Because Vampire is a refutation
//! prover (not a model generator), it is best used after witness search / Z3 to:
//! - prove `Unsatisfiable` (refute `∃x ≥ 0. φ(x)`),
//! - prove `Unique(k)` when a witness `k` is already known (refute `∃x ≥ 0. x ≠ k ∧ φ(x)`),
//! - prove `NotUnique` (refute uniqueness `∀x1 x2 ≥ 0. φ(x1) ∧ φ(x2) → x1 = x2`).

use std::collections::BTreeMap;
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::process::{Child, Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use num_bigint::BigUint;

use crate::decider::{Decision, NotUniqueReason};
use crate::formula::Formula;
use crate::smt::{formula_to_smt, formula_to_smt_with_x};

/// Histogram bucket upper bounds in milliseconds for solved formulas.
pub const HIST_LABELS: &[&str] = &[
    "<50ms",
    "50-200ms",
    "200-500ms",
    "500ms-1s",
    "1s-2s",
    "2s-5s",
    "5s-10s",
    ">10s",
];

fn hist_bucket(elapsed_ms: u128) -> usize {
    match elapsed_ms {
        0..=49 => 0,
        50..=199 => 1,
        200..=499 => 2,
        500..=999 => 3,
        1000..=1999 => 4,
        2000..=4999 => 5,
        5000..=9999 => 6,
        _ => 7,
    }
}

/// Aggregate diagnostics for Vampire runs across a batch of formulas.
#[derive(Debug, Clone, Default)]
pub struct VampireStats {
    pub strategies: Vec<(String, usize)>,
    pub solve_time_hist: [usize; 8],
    pub internal_timeouts: usize,
    pub external_timeouts: usize,
    pub gave_up_early: usize,
    pub fast_examples: Vec<(u128, String, String)>,
    pub slow_examples: Vec<(u128, String, String)>,
}

#[derive(Default)]
struct RawVampireStats {
    strategies: BTreeMap<String, usize>,
    solve_time_hist: [usize; 8],
    internal_timeouts: usize,
    external_timeouts: usize,
    gave_up_early: usize,
    fast_examples: Vec<(u128, String, String)>,
    slow_examples: Vec<(u128, String, String)>,
}

fn stats_store() -> &'static Mutex<RawVampireStats> {
    static STATS: OnceLock<Mutex<RawVampireStats>> = OnceLock::new();
    STATS.get_or_init(|| Mutex::new(RawVampireStats::default()))
}

/// Strip `:random_seed=<digits>` from a Vampire strategy string so identical
/// strategies aggregate cleanly.
fn normalize_strategy(s: &str) -> String {
    s.split(':')
        .filter(|part| !part.starts_with("random_seed="))
        .collect::<Vec<_>>()
        .join(":")
}

/// Extract the winning strategy name from Vampire's `casc` stdout.
fn extract_winning_strategy(stdout: &str) -> Option<String> {
    let mut last_strategy: Option<&str> = None;
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("% ") {
            if let Some(idx) = rest.find(" on ") {
                if rest[idx..].contains(" for (") {
                    last_strategy = Some(rest[..idx].trim());
                }
            }
        }
        if trimmed.starts_with("% SZS status Unsatisfiable") {
            return Some(last_strategy.unwrap_or("<unknown>").to_string());
        }
    }
    None
}

/// Return a snapshot of Vampire strategy, histogram, and timeout statistics.
pub fn vampire_stats() -> VampireStats {
    let Ok(raw) = stats_store().lock() else {
        return VampireStats::default();
    };
    let mut strategies: Vec<(String, usize)> = raw
        .strategies
        .iter()
        .map(|(k, &v)| (k.clone(), v))
        .collect();
    strategies.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut slow_examples = raw.slow_examples.clone();
    slow_examples.sort_by(|a, b| b.0.cmp(&a.0));
    slow_examples.truncate(15);
    VampireStats {
        strategies,
        solve_time_hist: raw.solve_time_hist,
        internal_timeouts: raw.internal_timeouts,
        external_timeouts: raw.external_timeouts,
        gave_up_early: raw.gave_up_early,
        fast_examples: raw.fast_examples.clone(),
        slow_examples,
    }
}

/// Convert milliseconds to Vampire's decisecond timeout format (e.g. `500ms` -> `"5d"`).
fn format_vampire_timeout(timeout_ms: u64) -> String {
    let ds = timeout_ms.max(100).div_ceil(100);
    format!("{ds}d")
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SingleRunOutcome {
    Unsat(String),
    InternalTimeout,
    ExternalTimeout,
    GaveUp,
}

/// Send `SIGKILL` to an entire Unix process group (`-pgid`) so that any
/// `--mode casc` grandchildren forked by Vampire are terminated along with it.
#[cfg(unix)]
fn kill_process_group(pgid: u32) {
    unsafe extern "C" {
        fn kill(pid: i32, sig: i32) -> i32;
    }
    const SIGKILL: i32 = 9;
    if let Ok(p) = i32::try_from(pgid) {
        if p > 0 {
            // SAFETY: `pgid` was created via `process_group(0)` for this Vampire child,
            // so signaling `-pgid` only affects this child and its forked workers.
            unsafe {
                kill(-p, SIGKILL);
            }
        }
    }
}

#[cfg(not(unix))]
fn kill_process_group(_pgid: u32) {}

/// RAII guard ensuring a spawned Vampire child and its entire process group are
/// killed and reaped on every exit path (normal exit, timeout, I/O error, or panic).
struct VampireProcessGuard {
    child: Child,
    pgid: u32,
    reaped: bool,
}

impl VampireProcessGuard {
    fn new(child: Child) -> Self {
        let pgid = child.id();
        Self {
            child,
            pgid,
            reaped: false,
        }
    }

    fn kill_and_reap(&mut self) {
        kill_process_group(self.pgid);
        if !self.reaped {
            let _ = self.child.kill();
            let _ = self.child.wait();
            self.reaped = true;
        }
    }
}

impl Drop for VampireProcessGuard {
    fn drop(&mut self) {
        self.kill_and_reap();
    }
}

/// Run Vampire in `--mode casc --cores 1` on an SMT-LIB2 script.
///
/// Uses a dedicated Unix process group (`process_group(0)`) and a Rust-side
/// wall-clock guard (`max(2 * timeout_ms, timeout_ms + 2000ms)`) so that
/// `--mode casc` forked grandchildren are always killed and reaped.
fn run_vampire_unsat(vampire_path: &str, timeout_ms: u64, script: &str) -> SingleRunOutcome {
    let timeout_arg = format_vampire_timeout(timeout_ms);
    let mut cmd = Command::new(vampire_path);
    cmd.args([
        "--input_syntax",
        "smtlib2",
        "--mode",
        "casc",
        "--cores",
        "1",
        "-p",
        "off",
        "-t",
        &timeout_arg,
    ])
    .stdin(Stdio::piped())
    .stdout(Stdio::piped())
    .stderr(Stdio::null());

    #[cfg(unix)]
    cmd.process_group(0);

    let mut guard = match cmd.spawn() {
        Ok(c) => VampireProcessGuard::new(c),
        Err(_) => return SingleRunOutcome::GaveUp,
    };

    if let Some(mut stdin) = guard.child.stdin.take() {
        if stdin.write_all(script.as_bytes()).is_err() {
            guard.kill_and_reap();
            return SingleRunOutcome::GaveUp;
        }
    }

    // Drain stdout on a background thread to avoid pipe-buffer deadlocks.
    let stdout_handle = guard.child.stdout.take().map(|mut out| {
        thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = out.read_to_end(&mut buf);
            buf
        })
    });

    let wall_limit = Duration::from_millis((timeout_ms.saturating_mul(2)).max(timeout_ms + 2000));
    let start = Instant::now();
    let mut hit_external_timeout = false;
    loop {
        match guard.child.try_wait() {
            Ok(Some(_)) => {
                guard.reaped = true;
                // Clean up any straggling `--mode casc` grandchildren in this process group.
                kill_process_group(guard.pgid);
                break;
            }
            Ok(None) => {
                if start.elapsed() >= wall_limit {
                    hit_external_timeout = true;
                    guard.kill_and_reap();
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(_) => {
                guard.kill_and_reap();
                break;
            }
        }
    }

    // Now that the entire process group is dead, the stdout pipe write-end is closed
    // and joining `stdout_handle` will not hang or leak threads.
    let stdout_bytes = stdout_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();

    if hit_external_timeout {
        return SingleRunOutcome::ExternalTimeout;
    }

    let stdout = String::from_utf8_lossy(&stdout_bytes);

    if let Some(strategy) = extract_winning_strategy(&stdout) {
        return SingleRunOutcome::Unsat(strategy);
    }
    if stdout
        .lines()
        .any(|line| line.trim().starts_with("% Termination reason: Time limit"))
    {
        return SingleRunOutcome::InternalTimeout;
    }
    SingleRunOutcome::GaveUp
}

fn record_solved(formula: &Formula, label: &str, strategy: &str, elapsed: Duration) {
    let normalized = normalize_strategy(strategy);
    let ms = elapsed.as_millis();
    let bucket = hist_bucket(ms);
    if let Ok(mut raw) = stats_store().lock() {
        *raw.strategies.entry(normalized).or_insert(0) += 1;
        raw.solve_time_hist[bucket] += 1;
        if ms < 50 && raw.fast_examples.len() < 8 {
            raw.fast_examples
                .push((ms, label.to_string(), formula.to_string()));
        } else if ms >= 2000 {
            raw.slow_examples
                .push((ms, label.to_string(), formula.to_string()));
        }
    }
}

fn record_unresolved(q1: &SingleRunOutcome, q2: &SingleRunOutcome) {
    let had_external = matches!(q1, SingleRunOutcome::ExternalTimeout)
        || matches!(q2, SingleRunOutcome::ExternalTimeout);
    let had_internal = matches!(q1, SingleRunOutcome::InternalTimeout)
        || matches!(q2, SingleRunOutcome::InternalTimeout);
    if let Ok(mut raw) = stats_store().lock() {
        if had_external {
            raw.external_timeouts += 1;
        } else if had_internal {
            raw.internal_timeouts += 1;
        } else {
            raw.gave_up_early += 1;
        }
    }
}

/// Attempt to decide whether `formula` has a unique solution in `N` using Vampire.
pub fn decide_with_vampire(
    formula: &Formula,
    known_witness: Option<&BigUint>,
    vampire_path: &str,
    timeout_ms: u64,
) -> Decision {
    let formula_start = Instant::now();
    let mut smt_formula = String::new();
    formula_to_smt(formula, 0, &mut smt_formula);

    if let Some(k) = known_witness {
        // Step 1: Try to prove k is the ONLY solution (refute x >= 0 ∧ φ(x) ∧ x != k).
        let unique_script = format!(
            "(declare-const x Int)\n\
             (assert (>= x 0))\n\
             (assert {smt_formula})\n\
             (assert (not (= x {k})))\n\
             (check-sat)\n"
        );
        let q1 = run_vampire_unsat(vampire_path, timeout_ms, &unique_script);
        if let SingleRunOutcome::Unsat(strategy) = q1 {
            record_solved(formula, "Unique", &strategy, formula_start.elapsed());
            return Decision::Unique(k.clone());
        }

        // Step 2: Try to prove another solution exists (refute ∀x >= 0. φ(x) => x = k).
        let not_unique_script = format!(
            "(assert (forall ((x Int)) (=> (and (>= x 0) {smt_formula}) (= x {k}))))\n\
             (check-sat)\n"
        );
        let q2 = run_vampire_unsat(vampire_path, timeout_ms, &not_unique_script);
        if let SingleRunOutcome::Unsat(strategy) = q2 {
            record_solved(formula, "NotUnique", &strategy, formula_start.elapsed());
            return Decision::NotUnique(NotUniqueReason::SmtNotUnique(Some(k.clone())));
        }

        record_unresolved(&q1, &q2);
        return Decision::HoldoutWithWitness(k.clone());
    }

    // No known witness:
    // Step 1: Try to prove Unsatisfiable (refute x >= 0 ∧ φ(x)).
    let unsat_script = format!(
        "(declare-const x Int)\n\
         (assert (>= x 0))\n\
         (assert {smt_formula})\n\
         (check-sat)\n"
    );
    let q1 = run_vampire_unsat(vampire_path, timeout_ms, &unsat_script);
    if let SingleRunOutcome::Unsat(strategy) = q1 {
        record_solved(formula, "Unsat", &strategy, formula_start.elapsed());
        return Decision::NotUnique(NotUniqueReason::Unsatisfiable);
    }

    // Step 2: Try to prove NotUnique (refute ∀x1 x2 >= 0. φ(x1) ∧ φ(x2) => x1 = x2).
    let mut smt_x1 = String::new();
    formula_to_smt_with_x(formula, 0, "x1", &mut smt_x1);
    let mut smt_x2 = String::new();
    formula_to_smt_with_x(formula, 0, "x2", &mut smt_x2);
    let not_unique_script = format!(
        "(assert (forall ((x1 Int) (x2 Int)) (=> (and (>= x1 0) (>= x2 0) {smt_x1} {smt_x2}) (= x1 x2))))\n\
         (check-sat)\n"
    );
    let q2 = run_vampire_unsat(vampire_path, timeout_ms, &not_unique_script);
    if let SingleRunOutcome::Unsat(strategy) = q2 {
        record_solved(formula, "NotUnique", &strategy, formula_start.elapsed());
        return Decision::NotUnique(NotUniqueReason::SmtNotUnique(None));
    }

    record_unresolved(&q1, &q2);
    Decision::Holdout
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::Term;

    fn vampire_available() -> bool {
        Command::new("vampire")
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok()
    }

    #[test]
    fn vampire_decides_unsat_unique_and_not_unique() {
        if !vampire_available() {
            return;
        }

        // S(x) = 0 -> Unsatisfiable
        let f_unsat = Formula::eq(Term::succ(Term::var(0)), Term::zero());
        assert_eq!(
            decide_with_vampire(&f_unsat, None, "vampire", 2000),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );

        // ∃y1. (y1 = S(S(0)) ∧ x = y1 * y1) with witness 4 -> Unique(4)
        let f_unique = Formula::exists(Formula::and(
            Formula::eq(Term::var(1), Term::numeral(2)),
            Formula::eq(Term::var(0), Term::mul(Term::var(1), Term::var(1))),
        ));
        let w = BigUint::from(4u32);
        assert_eq!(
            decide_with_vampire(&f_unique, Some(&w), "vampire", 2000),
            Decision::Unique(BigUint::from(4u32))
        );

        // ∃y1. (x = y1 + y1) -> NotUnique (multiple solutions)
        let f_even = Formula::exists(Formula::eq(
            Term::var(0),
            Term::add(Term::var(1), Term::var(1)),
        ));
        assert_eq!(
            decide_with_vampire(&f_even, None, "vampire", 2000),
            Decision::NotUnique(NotUniqueReason::SmtNotUnique(None))
        );
    }
}
