//! Multi-stage sound decider for determining whether a first-order Peano
//! arithmetic formula `φ(x)` is satisfied by a unique `k ∈ N = {0, 1, 2, ...}`.
//!
//! **Soundness invariant**: Every `Decision::Unique(k)` and
//! `Decision::NotUnique(_)` is mathematically proven. Any arithmetic overflow,
//! unbounded quantifier, or solver timeout returns `Decision::Holdout`.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, Zero};

use crate::formula::{Formula, Term};
use crate::vampire_solver;
use crate::z3_solver;

/// Result of attempting to decide a formula.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision {
    /// Proven to be satisfied by exactly one `k ∈ N`.
    Unique(BigUint),
    /// Proven NOT to have a unique solution.
    NotUnique(NotUniqueReason),
    /// Provably dominated/subsumed for champion search (e.g., contains a positive
    /// `x = S^k 0` atom as a proper subformula, or implies `x = k` with `k + 3 < size`),
    /// so it can never beat the trivial `x = S^(n-3) 0` baseline or a strictly smaller
    /// formula for either `Rayo_FOA` or `Mayo_FOA`.
    Pruned,
    /// Found one verified solution `k`, but could not prove whether another
    /// solution exists. (Can never uniquely define any value other than `k`.)
    HoldoutWithWitness(BigUint),
    /// Could not find any solution and could not prove unsatisfiable.
    Holdout,
}

/// Evidence about `min(sat(φ))` for `Mayo_FOA`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MayoEvidence {
    /// Proven unsatisfiable, or `0 ∈ sat(φ)` (so `min = 0`), or no free var (`min ∈ {∅, 0}`).
    Eliminated,
    /// Proven exact minimum solution: `min(sat(φ)) = k`.
    ExactMin(BigUint),
    /// Verified witness `w ∈ sat(φ)` giving upper bound `min(sat(φ)) ≤ w`,
    /// without ruling out smaller solutions.
    UpperBound(BigUint),
    /// No witness found and not proven unsatisfiable (Mayo holdout).
    Unknown,
}

/// Explanation for why a formula was proven not to have a unique solution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotUniqueReason {
    /// Free variable `x` does not appear (either 0 or infinitely many solutions).
    NoFreeVar,
    /// Proven to have 0 solutions in `N`.
    Unsatisfiable,
    /// Found two distinct verified solutions `k1 != k2` in `N`.
    /// If the third field is `true`, `k1.min(k2)` is proven to be `min(sat(φ))`.
    MultipleSolutions(u128, u128, bool),
    /// Proven to have infinitely many solutions in `N`, with accompanying Mayo evidence.
    InfinitelyMany(MayoEvidence),
    /// Proven not unique by external SMT/ATP solver, with optional verified witness.
    SmtNotUnique(Option<BigUint>),
}

impl Decision {
    /// Extract sound evidence about `min(sat(φ))` for `Mayo_FOA`.
    pub fn mayo_evidence(&self) -> MayoEvidence {
        match self {
            Decision::Unique(k) => MayoEvidence::ExactMin(k.clone()),
            Decision::Pruned => MayoEvidence::Eliminated,
            Decision::HoldoutWithWitness(k) => MayoEvidence::UpperBound(k.clone()),
            Decision::Holdout => MayoEvidence::Unknown,
            Decision::NotUnique(reason) => match reason {
                NotUniqueReason::NoFreeVar | NotUniqueReason::Unsatisfiable => {
                    MayoEvidence::Eliminated
                }
                NotUniqueReason::MultipleSolutions(k1, k2, exact_min) => {
                    let m = (*k1).min(*k2);
                    if *exact_min {
                        MayoEvidence::ExactMin(BigUint::from(m))
                    } else {
                        MayoEvidence::UpperBound(BigUint::from(m))
                    }
                }
                NotUniqueReason::InfinitelyMany(ev) => ev.clone(),
                NotUniqueReason::SmtNotUnique(Some(w)) => MayoEvidence::UpperBound(w.clone()),
                NotUniqueReason::SmtNotUnique(None) => MayoEvidence::Unknown,
            },
        }
    }
}

/// Configuration for the decider pipeline.
#[derive(Debug, Clone)]
pub struct DeciderConfig {
    /// Max `k` tested during top-level witness search for multiple solutions.
    pub witness_limit: u128,
    /// Max bound variable value tested for nested quantifiers without an exact solver path.
    pub inner_quantifier_limit: u128,
    /// If true, pass remaining holdouts to the Z3 SMT solver.
    pub use_z3: bool,
    /// Path or command name for the Z3 binary.
    pub z3_path: String,
    /// Per-formula Z3 timeout in milliseconds.
    pub z3_timeout_ms: u64,
    /// If true, pass remaining holdouts to the Vampire theorem prover.
    pub use_vampire: bool,
    /// Path or command name for the Vampire binary.
    pub vampire_path: String,
    /// Per-formula Vampire timeout in milliseconds.
    pub vampire_timeout_ms: u64,
    /// If true, pass remaining elliptic-curve holdouts to SageMath in a batch.
    pub use_sage: bool,
    /// Path or command name for the SageMath binary.
    pub sage_path: String,
    /// If true, prune formulas provably dominated/subsumed by a strictly smaller
    /// formula or the trivial `x = S^(n-3) 0` baseline (returns `Decision::Pruned`).
    pub prune_dominated: bool,
    /// If true, record per-stage call counts, solve counts, and CPU time.
    pub profile: bool,
}

impl Default for DeciderConfig {
    fn default() -> Self {
        Self {
            witness_limit: 4,
            inner_quantifier_limit: 16,
            use_z3: false,
            z3_path: "z3".to_string(),
            z3_timeout_ms: 500,
            use_vampire: false,
            vampire_path: "vampire".to_string(),
            vampire_timeout_ms: 500,
            use_sage: false,
            sage_path: "sage".to_string(),
            prune_dominated: true,
            profile: false,
        }
    }
}

const STAGE_PRUNE: usize = 0;
const STAGE_SIMPLIFY: usize = 1;
const STAGE_QF: usize = 2;
const STAGE_EX_LIN_X: usize = 3;
const STAGE_EX_LIN_Y: usize = 4;
const STAGE_MOD_2VAR: usize = 5;
const STAGE_FORCED_CONST: usize = 6;
const STAGE_CONJ_FILTER: usize = 7;
const STAGE_WITNESS: usize = 8;
const STAGE_EX_MOD_PARAM: usize = 9;
const STAGE_ALT_PATTERNS: usize = 10;
const STAGE_INSTANTIATION: usize = 11;
const STAGE_SAGE: usize = 12;
const STAGE_Z3: usize = 13;
const STAGE_VAMPIRE: usize = 14;

/// Ordered list of decider pipeline stages for `--profile`.
pub const STAGE_NAMES: [&str; 15] = [
    "0.   Prune dominated (pos x = S*0)",
    "1-2. Simplify + closed/taut/contra",
    "3.   QF univariate poly (solve_qf)",
    "3.5a ∃y1 linear in x",
    "3.5b ∃y1 linear in y1 (pos/neg)",
    "3.5c 2-var modular obstruction",
    "3.6  Forced by small const (0..=4)",
    "4.   Conjunction / univ-inst filter",
    "5.   Witness search (0..=limit)",
    "5.5a Existential mod + parametric",
    "5.5b Alternating patterns",
    "5.5c General instantiation",
    "6.   SageMath (batched)",
    "7.   Z3 SMT solver",
    "8.   Vampire theorem prover",
];

struct StageAtomic {
    calls: AtomicU64,
    decided: AtomicU64,
    total_ns: AtomicU64,
}

impl StageAtomic {
    const fn new() -> Self {
        Self {
            calls: AtomicU64::new(0),
            decided: AtomicU64::new(0),
            total_ns: AtomicU64::new(0),
        }
    }
}

static STAGE_STATS: [StageAtomic; 15] = [
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
    StageAtomic::new(),
];

const WITNESS_HIST_LABELS: [&str; 8] = [
    "k=1", "k=2", "k=3..4", "k=5..8", "k=9..16", "k=17..32", "k=33..64", "k>64",
];

static WITNESS_HIST: [AtomicU64; 8] = [
    AtomicU64::new(0),
    AtomicU64::new(0),
    AtomicU64::new(0),
    AtomicU64::new(0),
    AtomicU64::new(0),
    AtomicU64::new(0),
    AtomicU64::new(0),
    AtomicU64::new(0),
];

fn witness_hist_bucket(k: u128) -> usize {
    match k {
        0..=1 => 0,
        2 => 1,
        3..=4 => 2,
        5..=8 => 3,
        9..=16 => 4,
        17..=32 => 5,
        33..=64 => 6,
        _ => 7,
    }
}

/// Snapshot of per-stage profiling statistics.
#[derive(Debug, Clone)]
pub struct StageStat {
    pub name: &'static str,
    pub calls: u64,
    pub decided: u64,
    pub total_ns: u64,
}

/// Reset all per-stage profiling counters to zero.
pub fn reset_profile_stats() {
    for s in &STAGE_STATS {
        s.calls.store(0, Ordering::Relaxed);
        s.decided.store(0, Ordering::Relaxed);
        s.total_ns.store(0, Ordering::Relaxed);
    }
    for h in &WITNESS_HIST {
        h.store(0, Ordering::Relaxed);
    }
}

/// Return a snapshot of per-stage profiling statistics.
pub fn profile_stats() -> Vec<StageStat> {
    STAGE_NAMES
        .iter()
        .enumerate()
        .map(|(i, &name)| StageStat {
            name,
            calls: STAGE_STATS[i].calls.load(Ordering::Relaxed),
            decided: STAGE_STATS[i].decided.load(Ordering::Relaxed),
            total_ns: STAGE_STATS[i].total_ns.load(Ordering::Relaxed),
        })
        .collect()
}

/// Print a formatted per-stage breakdown table to stdout.
pub fn print_profile_table() {
    let stats = profile_stats();
    let total_calls = stats.first().map(|s| s.calls).unwrap_or(0);
    let total_ns: u64 = stats.iter().map(|s| s.total_ns).sum();
    println!("\n=== Decider Stage Profile ===");
    println!(
        "{:<36} {:>10} {:>10} {:>7} {:>10} {:>9} {:>7}",
        "Stage", "Calls", "Decided", "%Dec", "CPU(ms)", "µs/call", "%CPU"
    );
    for s in &stats {
        if s.calls == 0 {
            continue;
        }
        let pct_dec = if total_calls == 0 {
            0.0
        } else {
            (s.decided as f64) * 100.0 / (total_calls as f64)
        };
        let cpu_ms = (s.total_ns as f64) / 1_000_000.0;
        let us_per_call = (s.total_ns as f64) / 1_000.0 / (s.calls as f64);
        let pct_cpu = if total_ns == 0 {
            0.0
        } else {
            (s.total_ns as f64) * 100.0 / (total_ns as f64)
        };
        println!(
            "{:<36} {:>10} {:>10} {:>6.2}% {:>10.2} {:>9.2} {:>6.2}%",
            s.name, s.calls, s.decided, pct_dec, cpu_ms, us_per_call, pct_cpu
        );
    }
    let w_counts: Vec<u64> = WITNESS_HIST
        .iter()
        .map(|h| h.load(Ordering::Relaxed))
        .collect();
    let w_total: u64 = w_counts.iter().sum();
    if w_total > 0 {
        println!("\n=== Witness Search (Stage 5) 2nd-Witness Histogram ===");
        let mut cum = 0u64;
        for (label, &cnt) in WITNESS_HIST_LABELS.iter().zip(w_counts.iter()) {
            cum += cnt;
            let pct = (cnt as f64) * 100.0 / (w_total as f64);
            let cum_pct = (cum as f64) * 100.0 / (w_total as f64);
            println!(
                "  {:<10} {:>10} ({:6.2}%)  cum: {:6.2}%",
                label, cnt, pct, cum_pct
            );
        }
    }
}

/// Record batched SageMath profiling statistics (Stage 6).
pub fn record_sage_profile(calls: u64, decided: u64, elapsed: Duration) {
    let ns = elapsed.as_nanos().min(u64::MAX as u128) as u64;
    STAGE_STATS[STAGE_SAGE].calls.fetch_add(calls, Ordering::Relaxed);
    STAGE_STATS[STAGE_SAGE].decided.fetch_add(decided, Ordering::Relaxed);
    STAGE_STATS[STAGE_SAGE].total_ns.fetch_add(ns, Ordering::Relaxed);
}

#[inline]
fn record_stage(idx: usize, start: Option<Instant>, decided: bool) {
    if let Some(t0) = start {
        let ns = t0.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        STAGE_STATS[idx].calls.fetch_add(1, Ordering::Relaxed);
        if decided {
            STAGE_STATS[idx].decided.fetch_add(1, Ordering::Relaxed);
        }
        STAGE_STATS[idx].total_ns.fetch_add(ns, Ordering::Relaxed);
    }
}

/// Three-valued truth value for sound partial evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TriBool {
    True,
    False,
    Unknown,
}

impl TriBool {
    fn not(self) -> Self {
        match self {
            TriBool::True => TriBool::False,
            TriBool::False => TriBool::True,
            TriBool::Unknown => TriBool::Unknown,
        }
    }

    fn and(self, other: Self) -> Self {
        match (self, other) {
            (TriBool::False, _) | (_, TriBool::False) => TriBool::False,
            (TriBool::True, TriBool::True) => TriBool::True,
            _ => TriBool::Unknown,
        }
    }
}

/// Exact Boolean algebra of finite and cofinite subsets of `N`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SolutionSet {
    Finite(BTreeSet<u128>),
    /// `N \ excluded`
    Cofinite(BTreeSet<u128>),
}

impl SolutionSet {
    fn empty() -> Self {
        SolutionSet::Finite(BTreeSet::new())
    }

    fn all() -> Self {
        SolutionSet::Cofinite(BTreeSet::new())
    }

    fn singleton(k: u128) -> Self {
        let mut s = BTreeSet::new();
        s.insert(k);
        SolutionSet::Finite(s)
    }

    fn is_empty(&self) -> bool {
        matches!(self, SolutionSet::Finite(s) if s.is_empty())
    }

    fn complement(self) -> Self {
        match self {
            SolutionSet::Finite(s) => SolutionSet::Cofinite(s),
            SolutionSet::Cofinite(s) => SolutionSet::Finite(s),
        }
    }

    fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (SolutionSet::Finite(a), SolutionSet::Finite(b)) => {
                SolutionSet::Finite(a.intersection(&b).copied().collect())
            }
            (SolutionSet::Finite(f), SolutionSet::Cofinite(c))
            | (SolutionSet::Cofinite(c), SolutionSet::Finite(f)) => {
                SolutionSet::Finite(f.difference(&c).copied().collect())
            }
            (SolutionSet::Cofinite(a), SolutionSet::Cofinite(b)) => {
                SolutionSet::Cofinite(a.union(&b).copied().collect())
            }
        }
    }

    fn union(self, other: Self) -> Self {
        match (self, other) {
            (SolutionSet::Finite(a), SolutionSet::Finite(b)) => {
                SolutionSet::Finite(a.union(&b).copied().collect())
            }
            (SolutionSet::Finite(f), SolutionSet::Cofinite(c))
            | (SolutionSet::Cofinite(c), SolutionSet::Finite(f)) => {
                SolutionSet::Cofinite(c.difference(&f).copied().collect())
            }
            (SolutionSet::Cofinite(a), SolutionSet::Cofinite(b)) => {
                SolutionSet::Cofinite(a.intersection(&b).copied().collect())
            }
        }
    }

    fn into_decision(self) -> Decision {
        match self {
            SolutionSet::Finite(s) => match s.len() {
                0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                1 => Decision::Unique(BigUint::from(*s.iter().next().unwrap())),
                _ => {
                    let mut it = s.iter();
                    let k1 = *it.next().unwrap();
                    let k2 = *it.next().unwrap();
                    Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, true))
                }
            },
            SolutionSet::Cofinite(excluded) => {
                let min_k = (0u128..).find(|k| !excluded.contains(k)).unwrap();
                Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::ExactMin(
                    BigUint::from(min_k),
                )))
            }
        }
    }
}

/// Univariate polynomial `∑ coeffs[i] * v^i` in `Z[v]`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Poly {
    /// Trimmed so the highest coefficient is non-zero; empty means identically 0.
    coeffs: Vec<i128>,
}

impl Poly {
    fn constant(c: i128) -> Self {
        if c == 0 {
            Self { coeffs: Vec::new() }
        } else {
            Self { coeffs: vec![c] }
        }
    }

    fn var() -> Self {
        Self { coeffs: vec![0, 1] }
    }

    fn trim(&mut self) {
        while matches!(self.coeffs.last(), Some(&0)) {
            self.coeffs.pop();
        }
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.coeffs.get(i).copied().unwrap_or(0);
            let b = other.coeffs.get(i).copied().unwrap_or(0);
            coeffs.push(a.checked_add(b)?);
        }
        let mut p = Self { coeffs };
        p.trim();
        Some(p)
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.coeffs.get(i).copied().unwrap_or(0);
            let b = other.coeffs.get(i).copied().unwrap_or(0);
            coeffs.push(a.checked_sub(b)?);
        }
        let mut p = Self { coeffs };
        p.trim();
        Some(p)
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        if self.coeffs.is_empty() || other.coeffs.is_empty() {
            return Some(Self { coeffs: Vec::new() });
        }
        let mut coeffs = vec![0i128; self.coeffs.len() + other.coeffs.len() - 1];
        for (i, &a) in self.coeffs.iter().enumerate() {
            if a == 0 {
                continue;
            }
            for (j, &b) in other.coeffs.iter().enumerate() {
                if b == 0 {
                    continue;
                }
                let prod = a.checked_mul(b)?;
                coeffs[i + j] = coeffs[i + j].checked_add(prod)?;
            }
        }
        let mut p = Self { coeffs };
        p.trim();
        Some(p)
    }

    fn from_term(t: &Term, target_var: u8, env: &[u128]) -> Option<Self> {
        match t {
            Term::Zero => Some(Self::constant(0)),
            Term::Var(v) => {
                if *v == target_var {
                    Some(Self::var())
                } else {
                    let val = *env.get(*v as usize)?;
                    let c = i128::try_from(val).ok()?;
                    Some(Self::constant(c))
                }
            }
            Term::Succ(inner) => {
                let p = Self::from_term(inner, target_var, env)?;
                p.add(&Self::constant(1))
            }
            Term::Add(a, b) => {
                let pa = Self::from_term(a, target_var, env)?;
                let pb = Self::from_term(b, target_var, env)?;
                pa.add(&pb)
            }
            Term::Mul(a, b) => {
                let pa = Self::from_term(a, target_var, env)?;
                let pb = Self::from_term(b, target_var, env)?;
                pa.mul(&pb)
            }
        }
    }

    /// Evaluate polynomial at `k` using Horner's method with checked arithmetic.
    fn eval(&self, k: u128) -> Option<i128> {
        let x = i128::try_from(k).ok()?;
        let mut acc: i128 = 0;
        for &c in self.coeffs.iter().rev() {
            acc = acc.checked_mul(x)?.checked_add(c)?;
        }
        Some(acc)
    }

    /// Exact arbitrary-precision evaluation at `k` (never overflows).
    fn eval_big(&self, k: u128) -> BigInt {
        let x = BigInt::from(k);
        let mut acc = BigInt::zero();
        for &c in self.coeffs.iter().rev() {
            acc = acc * &x + BigInt::from(c);
        }
        acc
    }

    fn degree(&self) -> Option<usize> {
        if self.coeffs.is_empty() {
            None
        } else {
            Some(self.coeffs.len() - 1)
        }
    }

    fn leading_coeff(&self) -> i128 {
        self.coeffs.last().copied().unwrap_or(0)
    }

    fn scale(&self, factor: i128) -> Option<Self> {
        if factor == 0 || self.coeffs.is_empty() {
            return Some(Self { coeffs: Vec::new() });
        }
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for &c in &self.coeffs {
            coeffs.push(c.checked_mul(factor)?);
        }
        let mut p = Self { coeffs };
        p.trim();
        Some(p)
    }

    /// Pseudo-division of `self` (`B(y)`) by non-zero `divisor` (`A(y)`).
    /// Returns `(c, Q, R)` with `c > 0`, `deg(R) < deg(A)` (or `R == 0`), and
    /// `c * B(y) = Q(y) * A(y) + R(y)`.
    fn pseudo_div(&self, divisor: &Self) -> Option<(i128, Self, Self)> {
        let deg_a = divisor.degree()?;
        let lc_a = divisor.leading_coeff();
        let mut r = self.clone();
        let mut c: i128 = 1;

        let deg_b = match self.degree() {
            Some(d) => d,
            None => return Some((1, Self::constant(0), Self::constant(0))),
        };
        if deg_b < deg_a {
            return Some((1, Self::constant(0), r));
        }

        let mut q_coeffs = vec![0i128; deg_b - deg_a + 1];
        // Make the scaling factor positive so `c > 0`
        let mult_sign: i128 = if lc_a < 0 { -1 } else { 1 };
        let abs_lc = lc_a.checked_abs()?;

        while let Some(deg_r) = r.degree() {
            if deg_r < deg_a {
                break;
            }
            let shift = deg_r - deg_a;
            let lc_r = r.leading_coeff();

            // Multiply r, q, and c by abs_lc, then subtract (lc_r * mult_sign) * y^shift * divisor
            c = c.checked_mul(abs_lc)?;
            for qc in &mut q_coeffs {
                *qc = qc.checked_mul(abs_lc)?;
            }
            r = r.scale(abs_lc)?;

            let q_term = lc_r.checked_mul(mult_sign)?;
            q_coeffs[shift] = q_coeffs[shift].checked_add(q_term)?;

            for (i, &ac) in divisor.coeffs.iter().enumerate() {
                let sub_val = q_term.checked_mul(ac)?;
                r.coeffs[i + shift] = r.coeffs[i + shift].checked_sub(sub_val)?;
            }
            r.trim();
        }

        let mut q = Self { coeffs: q_coeffs };
        q.trim();
        Some((c, q, r))
    }

    /// Find the exact set of roots in `N = {0, 1, 2, ...}`.
    /// Returns `None` if coefficients/bounds are too large to verify exhaustively.
    fn roots_in_nat(&self) -> Option<SolutionSet> {
        if self.coeffs.is_empty() {
            return Some(SolutionSet::all());
        }
        let deg = self.coeffs.len() - 1;
        if deg == 0 {
            return Some(SolutionSet::empty());
        }
        if deg == 1 {
            let a0 = self.coeffs[0];
            let a1 = self.coeffs[1];
            // a0 + a1 * x = 0 => x = -a0 / a1
            let neg_a0 = a0.checked_neg()?;
            if neg_a0 % a1 == 0 {
                let root = neg_a0 / a1;
                if root >= 0 {
                    return Some(SolutionSet::singleton(root as u128));
                }
            }
            return Some(SolutionSet::empty());
        }

        // Factor out x^m where m is the lowest non-zero degree
        let mut roots = BTreeSet::new();
        let m = self.coeffs.iter().position(|&c| c != 0).unwrap();
        if m > 0 {
            roots.insert(0);
        }

        let reduced = Poly {
            coeffs: self.coeffs[m..].to_vec(),
        };
        let rdeg = reduced.coeffs.len() - 1;
        if rdeg == 0 {
            return Some(SolutionSet::Finite(roots));
        }
        if rdeg == 1 {
            let b0 = reduced.coeffs[0];
            let b1 = reduced.coeffs[1];
            let neg_b0 = b0.checked_neg()?;
            if neg_b0 % b1 == 0 {
                let root = neg_b0 / b1;
                if root > 0 {
                    roots.insert(root as u128);
                }
            }
            return Some(SolutionSet::Finite(roots));
        }

        // Rational root theorem + Cauchy's bound:
        // Any positive integer root k divides |b_0| and satisfies k <= 1 + max(|b_i|) / |b_d|.
        let abs_b0 = reduced.coeffs[0].unsigned_abs();
        let abs_lead = reduced.coeffs[rdeg].unsigned_abs();
        let max_other = reduced.coeffs[..rdeg]
            .iter()
            .map(|c| c.unsigned_abs())
            .max()
            .unwrap_or(0);
        let cauchy_bound = 1u128.saturating_add(max_other / abs_lead);
        let limit = cauchy_bound.min(abs_b0);

        if limit <= 50_000 {
            for k in 1..=limit {
                if abs_b0 % k == 0 {
                    let val = reduced.eval(k)?;
                    if val == 0 {
                        roots.insert(k);
                    }
                }
            }
            return Some(SolutionSet::Finite(roots));
        }

        // For larger bounds, enumerate divisors of |b_0| if sqrt(|b_0|) is small
        if abs_b0 <= 1_000_000_000_000 {
            let mut d: u128 = 1;
            while d.saturating_mul(d) <= abs_b0 {
                if abs_b0 % d == 0 {
                    if d <= cauchy_bound && reduced.eval(d)? == 0 {
                        roots.insert(d);
                    }
                    let q = abs_b0 / d;
                    if q != d && q <= cauchy_bound && reduced.eval(q)? == 0 {
                        roots.insert(q);
                    }
                }
                d += 1;
            }
            return Some(SolutionSet::Finite(roots));
        }

        None
    }
}

/// Solve a quantifier-free formula in a single unknown `target_var` with all
/// other variables fixed by `env`.
fn solve_qf(f: &Formula, target_var: u8, env: &[u128]) -> Option<SolutionSet> {
    match f {
        Formula::Eq(a, b) => {
            let pa = Poly::from_term(a, target_var, env)?;
            let pb = Poly::from_term(b, target_var, env)?;
            let diff = pa.sub(&pb)?;
            diff.roots_in_nat()
        }
        Formula::Not(inner) => Some(solve_qf(inner, target_var, env)?.complement()),
        Formula::And(a, b) => {
            let sa = solve_qf(a, target_var, env)?;
            if sa.is_empty() {
                return Some(SolutionSet::empty());
            }
            let sb = solve_qf(b, target_var, env)?;
            Some(sa.intersect(sb))
        }
        Formula::Exists(_) => None,
    }
}

/// Canonical constant formulas for `⊤` and `⊥`.
fn tautology() -> Formula {
    Formula::eq(Term::zero(), Term::zero())
}

fn contradiction() -> Formula {
    Formula::eq(Term::succ(Term::zero()), Term::zero())
}

fn is_tautology(f: &Formula) -> bool {
    matches!(f, Formula::Eq(a, b) if a == b)
}

fn is_contradiction(f: &Formula) -> bool {
    matches!(
        f,
        Formula::Eq(Term::Succ(_), Term::Zero) | Formula::Eq(Term::Zero, Term::Succ(_))
    )
}

/// Flatten top-level `And` nodes into a list of conjuncts.
fn flatten_and<'a>(f: &'a Formula, out: &mut Vec<&'a Formula>) {
    match f {
        Formula::And(a, b) => {
            flatten_and(a, out);
            flatten_and(b, out);
        }
        other => out.push(other),
    }
}

fn rebuild_and(mut items: Vec<Formula>) -> Formula {
    if items.is_empty() {
        return tautology();
    }
    let mut acc = items.remove(0);
    for item in items {
        acc = Formula::and(acc, item);
    }
    acc
}

/// Simplify arithmetic identities (`0 + t`, `0 * t`, `1 * t`, `S(a) + b -> S(a + b)`,
/// and canonical commutative ordering of `Add`/`Mul`) in a term.
fn simplify_term(t: &Term) -> Term {
    match t {
        Term::Zero | Term::Var(_) => t.clone(),
        Term::Succ(inner) => Term::succ(simplify_term(inner)),
        Term::Add(a, b) => {
            let sa = simplify_term(a);
            let sb = simplify_term(b);
            if sa == Term::Zero {
                return sb;
            }
            if sb == Term::Zero {
                return sa;
            }
            if let Term::Succ(ia) = sa {
                return Term::succ(simplify_term(&Term::add(*ia, sb)));
            }
            if let Term::Succ(ib) = sb {
                return Term::succ(simplify_term(&Term::add(sa, *ib)));
            }
            if sa <= sb {
                Term::add(sa, sb)
            } else {
                Term::add(sb, sa)
            }
        }
        Term::Mul(a, b) => {
            let sa = simplify_term(a);
            let sb = simplify_term(b);
            if sa == Term::Zero || sb == Term::Zero {
                Term::Zero
            } else if matches!(&sa, Term::Succ(inner) if **inner == Term::Zero) {
                sb
            } else if matches!(&sb, Term::Succ(inner) if **inner == Term::Zero) {
                sa
            } else if sa <= sb {
                Term::mul(sa, sb)
            } else {
                Term::mul(sb, sa)
            }
        }
    }
}

fn peel_succ_term(mut t: Term) -> (usize, Term) {
    let mut k = 0;
    while let Term::Succ(inner) = t {
        k += 1;
        t = *inner;
    }
    (k, t)
}

fn collect_summands(t: Term, out: &mut Vec<Term>) {
    match t {
        Term::Zero => {}
        Term::Add(a, b) => {
            collect_summands(*a, out);
            collect_summands(*b, out);
        }
        other => out.push(other),
    }
}

fn rebuild_sum(k: usize, mut summands: Vec<Term>) -> Term {
    let mut base = if summands.is_empty() {
        Term::Zero
    } else {
        summands.sort();
        let mut it = summands.into_iter();
        let mut acc = it.next().unwrap();
        for s in it {
            acc = Term::add(acc, s);
        }
        acc
    };
    for _ in 0..k {
        base = Term::succ(base);
    }
    base
}

fn collect_factors(t: Term, out: &mut Vec<Term>) {
    match t {
        Term::Mul(a, b) => {
            collect_factors(*a, out);
            collect_factors(*b, out);
        }
        other => out.push(other),
    }
}

fn rebuild_prod(mut factors: Vec<Term>) -> Term {
    if factors.is_empty() {
        return Term::numeral(1);
    }
    factors.sort();
    let mut it = factors.into_iter();
    let mut acc = it.next().unwrap();
    for f in it {
        acc = Term::mul(acc, f);
    }
    acc
}

/// Provable lower bound on `t` for all natural assignments `v ∈ N`.
fn term_min_val(t: &Term) -> u64 {
    match t {
        Term::Zero | Term::Var(_) => 0,
        Term::Succ(inner) => term_min_val(inner).saturating_add(1),
        Term::Add(a, b) => term_min_val(a).saturating_add(term_min_val(b)),
        Term::Mul(a, b) => term_min_val(a).saturating_mul(term_min_val(b)),
    }
}

/// Returns true if `big >= small` is provably true for all natural assignments,
/// bounded by `budget` recursive steps to avoid exponential blowup on deeply
/// nested substituted terms.
fn term_ge_bounded(big: &Term, small: &Term, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    if big == small || *small == Term::Zero {
        return true;
    }
    if let Some(c) = small.eval_const() {
        if (term_min_val(big) as u128) >= c {
            return true;
        }
    }
    if let (Term::Succ(b), Term::Succ(s)) = (big, small) {
        if term_ge_bounded(b, s, budget) {
            return true;
        }
    }
    match big {
        Term::Zero | Term::Var(_) => false,
        Term::Succ(b) => term_ge_bounded(b, small, budget),
        Term::Add(b1, b2) => {
            if term_ge_bounded(b1, small, budget) || term_ge_bounded(b2, small, budget) {
                return true;
            }
            if let Term::Add(s1, s2) = small {
                return (term_ge_bounded(b1, s1, budget) && term_ge_bounded(b2, s2, budget))
                    || (term_ge_bounded(b1, s2, budget) && term_ge_bounded(b2, s1, budget));
            }
            false
        }
        Term::Mul(b1, b2) => {
            if (term_is_pos(b2) && term_ge_bounded(b1, small, budget))
                || (term_is_pos(b1) && term_ge_bounded(b2, small, budget))
                // For all s ∈ N, b1 >= s ∧ b2 >= s => b1 * b2 >= s^2 >= s.
                || (term_ge_bounded(b1, small, budget) && term_ge_bounded(b2, small, budget))
            {
                return true;
            }
            if let Term::Mul(s1, s2) = small {
                return (term_ge_bounded(b1, s1, budget) && term_ge_bounded(b2, s2, budget))
                    || (term_ge_bounded(b1, s2, budget) && term_ge_bounded(b2, s1, budget));
            }
            false
        }
    }
}

/// Returns true if `big > small` is provably true for all natural assignments,
/// bounded by `budget` recursive steps.
fn term_gt_bounded(big: &Term, small: &Term, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    if big == small {
        return false;
    }
    if *small == Term::Zero {
        return term_is_pos(big);
    }
    if let Some(c) = small.eval_const() {
        if (term_min_val(big) as u128) > c {
            return true;
        }
    }
    if let (Term::Succ(b), Term::Succ(s)) = (big, small) {
        if term_gt_bounded(b, s, budget) {
            return true;
        }
    }
    match big {
        Term::Zero | Term::Var(_) => false,
        Term::Succ(b) => term_ge_bounded(b, small, budget),
        Term::Add(b1, b2) => {
            if term_gt_bounded(b1, small, budget)
                || term_gt_bounded(b2, small, budget)
                || (term_is_pos(b2) && term_ge_bounded(b1, small, budget))
                || (term_is_pos(b1) && term_ge_bounded(b2, small, budget))
            {
                return true;
            }
            if let Term::Add(s1, s2) = small {
                return (term_gt_bounded(b1, s1, budget) && term_ge_bounded(b2, s2, budget))
                    || (term_ge_bounded(b1, s1, budget) && term_gt_bounded(b2, s2, budget))
                    || (term_gt_bounded(b1, s2, budget) && term_ge_bounded(b2, s1, budget))
                    || (term_ge_bounded(b1, s2, budget) && term_gt_bounded(b2, s1, budget));
            }
            false
        }
        Term::Mul(b1, b2) => {
            if (term_is_pos(b2) && term_gt_bounded(b1, small, budget))
                || (term_is_pos(b1) && term_gt_bounded(b2, small, budget))
                || (term_min_val(b2) >= 2 && term_is_pos(b1) && term_ge_bounded(b1, small, budget))
                || (term_min_val(b1) >= 2 && term_is_pos(b2) && term_ge_bounded(b2, small, budget))
            {
                return true;
            }
            if let Term::Mul(s1, s2) = small {
                return (term_is_pos(b2)
                    && term_gt_bounded(b1, s1, budget)
                    && term_ge_bounded(b2, s2, budget))
                    || (term_is_pos(b1)
                        && term_ge_bounded(b1, s1, budget)
                        && term_gt_bounded(b2, s2, budget))
                    || (term_is_pos(b2)
                        && term_gt_bounded(b1, s2, budget)
                        && term_ge_bounded(b2, s1, budget))
                    || (term_is_pos(b1)
                        && term_ge_bounded(b1, s2, budget)
                        && term_gt_bounded(b2, s1, budget));
            }
            false
        }
    }
}

/// Returns true if `big > small` is provably true for all natural assignments.
fn term_gt(big: &Term, small: &Term) -> bool {
    let mut budget = 128;
    term_gt_bounded(big, small, &mut budget)
}

/// Cancel matching outer `Succ`s and common additive summands on both sides of `a = b`,
/// and apply exact Peano equivalences for `0 = sum`, `0 = pos * prod`, and `S0 = prod`.
fn simplify_eq(a: Term, b: Term) -> Formula {
    let (ka, base_a) = peel_succ_term(a);
    let (kb, base_b) = peel_succ_term(b);
    let common_k = ka.min(kb);
    let ka = ka - common_k;
    let kb = kb - common_k;

    let mut sa = Vec::new();
    let mut sb = Vec::new();
    collect_summands(base_a, &mut sa);
    collect_summands(base_b, &mut sb);

    // Cancel identical summands one-for-one
    let mut rem_a = Vec::with_capacity(sa.len());
    for item in sa {
        if let Some(pos) = sb.iter().position(|x| x == &item) {
            sb.swap_remove(pos);
        } else {
            rem_a.push(item);
        }
    }

    if rem_a.is_empty() && sb.is_empty() {
        return if ka == kb {
            tautology()
        } else {
            contradiction()
        };
    }
    if (rem_a.is_empty() && ka == 0 && kb > 0) || (sb.is_empty() && kb == 0 && ka > 0) {
        return contradiction();
    }

    // Exact equivalence over N: `0 = t1 + t2 + ... + tr` <=> `0 = t1 ∧ ... ∧ 0 = tr`.
    if rem_a.is_empty() && ka == 0 && kb == 0 && sb.len() >= 2 {
        let mut parts = Vec::with_capacity(sb.len());
        for t in sb {
            let sub = simplify_eq(Term::Zero, t);
            if is_contradiction(&sub) {
                return contradiction();
            }
            if !is_tautology(&sub) {
                parts.push(sub);
            }
        }
        return rebuild_and(parts);
    }
    if sb.is_empty() && kb == 0 && ka == 0 && rem_a.len() >= 2 {
        let mut parts = Vec::with_capacity(rem_a.len());
        for t in rem_a {
            let sub = simplify_eq(Term::Zero, t);
            if is_contradiction(&sub) {
                return contradiction();
            }
            if !is_tautology(&sub) {
                parts.push(sub);
            }
        }
        return rebuild_and(parts);
    }

    let lhs = rebuild_sum(ka, rem_a);
    let rhs = rebuild_sum(kb, sb);
    if lhs == rhs {
        return tautology();
    }

    // Exact equivalence over N: `0 = f1 * ... * fr`:
    // drop provably positive factors (`term_is_pos`) and deduplicate remaining factors.
    if let Some(prod) = match (&lhs, &rhs) {
        (Term::Zero, Term::Mul(_, _)) => Some(rhs.clone()),
        (Term::Mul(_, _), Term::Zero) => Some(lhs.clone()),
        _ => None,
    } {
        let mut factors = Vec::new();
        collect_factors(prod, &mut factors);
        let mut non_pos: Vec<Term> = factors.into_iter().filter(|f| !term_is_pos(f)).collect();
        if non_pos.is_empty() {
            return contradiction();
        }
        non_pos.sort();
        non_pos.dedup();
        if non_pos.len() == 1 {
            return simplify_eq(Term::Zero, non_pos.pop().unwrap());
        }
        return Formula::eq(Term::Zero, rebuild_prod(non_pos));
    }

    // Exact equivalence over N: `S0 = f1 * ... * fr` <=> `S0 = f1 ∧ ... ∧ S0 = fr`.
    if let Some(prod) = match (&lhs, &rhs) {
        (Term::Succ(i), Term::Mul(_, _)) if **i == Term::Zero => Some(rhs.clone()),
        (Term::Mul(_, _), Term::Succ(i)) if **i == Term::Zero => Some(lhs.clone()),
        _ => None,
    } {
        let mut factors = Vec::new();
        collect_factors(prod, &mut factors);
        factors.sort();
        factors.dedup();
        let mut parts = Vec::with_capacity(factors.len());
        for f in factors {
            let sub = simplify_eq(Term::numeral(1), f);
            if is_contradiction(&sub) {
                return contradiction();
            }
            if !is_tautology(&sub) {
                parts.push(sub);
            }
        }
        return rebuild_and(parts);
    }

    if term_gt(&lhs, &rhs) || term_gt(&rhs, &lhs) {
        return contradiction();
    }

    Formula::eq(lhs, rhs)
}

/// Returns true if `t` is strictly increasing in `var` (occurs at least once
/// and only under `Succ` / `Add`, never multiplied by a potentially-zero term).
fn is_strictly_increasing_in(t: &Term, var: u8) -> bool {
    match t {
        Term::Zero => false,
        Term::Var(v) => *v == var,
        Term::Succ(inner) => is_strictly_increasing_in(inner, var),
        Term::Add(a, b) => {
            is_strictly_increasing_in(a, var) || is_strictly_increasing_in(b, var)
        }
        Term::Mul(_, _) => false,
    }
}

fn replace_var_in_term(t: &Term, target: u8, repl: &Term) -> Term {
    match t {
        Term::Zero => Term::Zero,
        Term::Var(v) if *v == target => repl.clone(),
        Term::Var(v) => Term::Var(*v),
        Term::Succ(inner) => Term::succ(replace_var_in_term(inner, target, repl)),
        Term::Add(a, b) => Term::add(
            replace_var_in_term(a, target, repl),
            replace_var_in_term(b, target, repl),
        ),
        Term::Mul(a, b) => Term::mul(
            replace_var_in_term(a, target, repl),
            replace_var_in_term(b, target, repl),
        ),
    }
}

/// Sound equivalence-preserving simplification at binder `depth`.
fn simplify(f: &Formula, depth: u8) -> Formula {
    match f {
        Formula::Eq(a, b) => {
            let sa = simplify_term(a);
            let sb = simplify_term(b);
            if sa == sb {
                return tautology();
            }
            if let (Some(va), Some(vb)) = (sa.eval_const(), sb.eval_const()) {
                return if va == vb {
                    tautology()
                } else {
                    contradiction()
                };
            }
            simplify_eq(sa, sb)
        }
        Formula::Not(inner) => {
            let s = simplify(inner, depth);
            if let Formula::Not(double_inner) = s {
                return *double_inner;
            }
            if is_tautology(&s) {
                return contradiction();
            }
            if is_contradiction(&s) {
                return tautology();
            }
            // Inner universal check for `¬(∃y. ebody)` at any depth:
            // If any instantiation `y := t` makes `ebody` a tautology, then `¬(∃y. ebody)` is ⊥.
            if let Formula::Exists(ebody) = &s {
                let bound_var = depth + 1;
                let mut samples = vec![Term::zero(), Term::numeral(1)];
                for v in 0..=depth {
                    samples.push(Term::var(v));
                }
                for t in &samples {
                    let inst = simplify(&ebody.substitute_and_eliminate(bound_var, t), depth);
                    if is_tautology(&inst) {
                        return contradiction();
                    }
                }

                // Also for `¬(∃y. ¬(a = b))` (i.e. `∀y. a = b`): check `y = 0` and `y = 1`
                if let Formula::Not(neg_inner) = ebody.as_ref() {
                    if let Formula::Eq(a, b) = neg_inner.as_ref() {
                        let eq0 = simplify(
                            &Formula::eq(
                                a.substitute_and_eliminate(bound_var, &Term::zero()),
                                b.substitute_and_eliminate(bound_var, &Term::zero()),
                            ),
                            depth,
                        );
                        if is_contradiction(&eq0) {
                            return contradiction();
                        }
                        let eq1 = simplify(
                            &Formula::eq(
                                a.substitute_and_eliminate(bound_var, &Term::numeral(1)),
                                b.substitute_and_eliminate(bound_var, &Term::numeral(1)),
                            ),
                            depth,
                        );
                        if is_contradiction(&eq1) {
                            return contradiction();
                        }
                        if let (Formula::Eq(l0, r0), Formula::Eq(l1, r1)) = (&eq0, &eq1) {
                            let conflict = (l0 == l1
                                && (r1 == &Term::succ(r0.clone()) || r0 == &Term::succ(r1.clone())))
                                || (r0 == r1
                                    && (l1 == &Term::succ(l0.clone())
                                        || l0 == &Term::succ(l1.clone())));
                            if conflict {
                                return contradiction();
                            }
                            // If eq0 forces `Var(v) = 0`, substitute `Var(v) := 0` into eq1
                            let zero_var = if let (Term::Var(v), Term::Zero) = (l0, r0) {
                                Some(*v)
                            } else if let (Term::Zero, Term::Var(v)) = (l0, r0) {
                                Some(*v)
                            } else {
                                None
                            };
                            if let Some(zv) = zero_var {
                                let sub_eq1 = simplify(
                                    &Formula::eq(
                                        replace_var_in_term(l1, zv, &Term::zero()),
                                        replace_var_in_term(r1, zv, &Term::zero()),
                                    ),
                                    depth,
                                );
                                if is_contradiction(&sub_eq1) {
                                    return contradiction();
                                }
                            }
                        }
                    }
                }
            }
            Formula::not(s)
        }
        Formula::And(a, b) => {
            let sa = simplify(a, depth);
            if is_contradiction(&sa) {
                return contradiction();
            }
            let sb = simplify(b, depth);
            if is_contradiction(&sb) {
                return contradiction();
            }
            if is_tautology(&sa) {
                return sb;
            }
            if is_tautology(&sb) {
                return sa;
            }
            Formula::and(sa, sb)
        }
        Formula::Exists(body) => {
            let bound_var = depth + 1;
            let sbody = simplify(body, bound_var);

            if is_tautology(&sbody) {
                return tautology();
            }
            if is_contradiction(&sbody) {
                return contradiction();
            }

            // Unused bound variable: ∃y. φ ≡ φ
            let bound_bit = 1u64 << (bound_var as u32);
            if (sbody.var_mask() & bound_bit) == 0 {
                return sbody.shift_down_above(bound_var);
            }

            // Swappable existential elimination: `∃y1. ∃y2. (y1 = t)` with y1 not in t is ⊤
            if let Formula::Exists(inner2) = &sbody {
                if let Formula::Eq(a, b) = inner2.as_ref() {
                    if (*a == Term::Var(bound_var) && (b.var_mask() & bound_bit) == 0)
                        || (*b == Term::Var(bound_var) && (a.var_mask() & bound_bit) == 0)
                    {
                        return tautology();
                    }
                }
            }

            // `∃y. ¬(a = b)` is always true if `y` appears strictly monotonically on one side only
            if let Formula::Not(inner) = &sbody {
                if let Formula::Eq(a, b) = inner.as_ref() {
                    let a_has = (a.var_mask() & bound_bit) != 0;
                    let b_has = (b.var_mask() & bound_bit) != 0;
                    if (a_has && !b_has && is_strictly_increasing_in(a, bound_var))
                        || (b_has && !a_has && is_strictly_increasing_in(b, bound_var))
                    {
                        return tautology();
                    }
                }
            }

            // Collect conjuncts of body for scope extrusion / substitution / constant-root elimination
            let mut conjuncts = Vec::new();
            flatten_and(&sbody, &mut conjuncts);

            // Scope extrusion: pull `bound_var`-free conjuncts outside `∃y`
            if conjuncts.len() > 1 {
                let mut without_y = Vec::new();
                let mut with_y = Vec::new();
                for c in &conjuncts {
                    if (c.var_mask() & bound_bit) == 0 {
                        without_y.push(c.shift_down_above(bound_var));
                    } else {
                        with_y.push((*c).clone());
                    }
                }
                if !without_y.is_empty() {
                    let exists_part = if with_y.is_empty() {
                        tautology()
                    } else {
                        Formula::exists(rebuild_and(with_y))
                    };
                    without_y.push(exists_part);
                    return simplify(&rebuild_and(without_y), depth);
                }
            }

            // Look for `y = t` or `t = y` with `y` not in `t`
            for (idx, c) in conjuncts.iter().enumerate() {
                if let Formula::Eq(a, b) = c {
                    let replacement = if *a == Term::Var(bound_var)
                        && (b.var_mask() & bound_bit) == 0
                        && b.is_valid_at(depth)
                    {
                        Some(b)
                    } else if *b == Term::Var(bound_var)
                        && (a.var_mask() & bound_bit) == 0
                        && a.is_valid_at(depth)
                    {
                        Some(a)
                    } else {
                        None
                    };

                    if let Some(repl) = replacement {
                        let remaining: Vec<Formula> = conjuncts
                            .iter()
                            .enumerate()
                            .filter(|&(i, _)| i != idx)
                            .map(|(_, f)| f.substitute_and_eliminate(bound_var, repl))
                            .collect();
                        let rebuilt = rebuild_and(remaining);
                        return simplify(&rebuilt, depth);
                    }
                }
            }

            // Propagate `¬(0 = y)` (i.e. `y >= 1`) by substituting `y := S(y)` in remaining conjuncts:
            // `∃y ∈ N. (y ≠ 0 ∧ ψ(y))` <=> `∃y' ∈ N. ψ(y' + 1)`.
            if conjuncts.len() > 1 {
                for (idx, c) in conjuncts.iter().enumerate() {
                    let is_y_nonzero = matches!(
                        c,
                        Formula::Not(inner)
                            if matches!(
                                inner.as_ref(),
                                Formula::Eq(Term::Zero, Term::Var(v))
                                    | Formula::Eq(Term::Var(v), Term::Zero)
                                    if *v == bound_var
                            )
                    );
                    if is_y_nonzero {
                        let repl = Term::succ(Term::Var(bound_var));
                        let remaining: Vec<Formula> = conjuncts
                            .iter()
                            .enumerate()
                            .filter(|&(i, _)| i != idx)
                            .map(|(_, f)| replace_var_in_formula(f, bound_var, &repl))
                            .collect();
                        let rebuilt = Formula::exists(rebuild_and(remaining));
                        return simplify(&rebuilt, depth);
                    }
                }
            }

            // Look for a conjunct mentioning ONLY `bound_var` whose exact root set is empty or singleton
            for (idx, c) in conjuncts.iter().enumerate() {
                if c.is_quantifier_free() && c.var_mask() == bound_bit {
                    if let Some(sols) = solve_qf(c, bound_var, &[]) {
                        match sols {
                            SolutionSet::Finite(set) if set.is_empty() => {
                                return contradiction();
                            }
                            SolutionSet::Finite(set) if set.len() == 1 => {
                                let root = *set.iter().next().unwrap();
                                if root <= 256 {
                                    let repl = Term::numeral(root as usize);
                                    let remaining: Vec<Formula> = conjuncts
                                        .iter()
                                        .enumerate()
                                        .filter(|&(i, _)| i != idx)
                                        .map(|(_, f)| f.substitute_and_eliminate(bound_var, &repl))
                                        .collect();
                                    let rebuilt = rebuild_and(remaining);
                                    return simplify(&rebuilt, depth);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }

            Formula::exists(sbody)
        }
    }
}

/// Sound 3-valued evaluation of `f` under variable assignment `env`.
pub fn eval_formula(f: &Formula, env: &mut Vec<u128>, inner_limit: u128) -> TriBool {
    match f {
        Formula::Eq(a, b) => match (a.eval(env), b.eval(env)) {
            (Some(va), Some(vb)) => {
                if va == vb {
                    TriBool::True
                } else {
                    TriBool::False
                }
            }
            _ => TriBool::Unknown,
        },
        Formula::Not(inner) => eval_formula(inner, env, inner_limit).not(),
        Formula::And(a, b) => {
            let ta = eval_formula(a, env, inner_limit);
            if ta == TriBool::False {
                return TriBool::False;
            }
            let tb = eval_formula(b, env, inner_limit);
            ta.and(tb)
        }
        Formula::Exists(body) => {
            let bound_var = env.len() as u8;
            // Exact path: if body is quantifier-free, solve univariate polynomial formula in bound_var
            if body.is_quantifier_free() {
                if let Some(set) = solve_qf(body, bound_var, env) {
                    return if set.is_empty() {
                        TriBool::False
                    } else {
                        TriBool::True
                    };
                }
            }

            // Fallback: witness search for nested quantifiers
            for val in 0..=inner_limit {
                env.push(val);
                let res = eval_formula(body, env, inner_limit);
                env.pop();
                if res == TriBool::True {
                    return TriBool::True;
                }
            }
            TriBool::Unknown
        }
    }
}

/// Representation of a 2-variable term `t(var0, var1)` that is linear in
/// `lin_var`: `t = coeff_lin(other_var) * lin_var + const_other(other_var)`.
struct LinearInVar {
    coeff_lin: Poly,
    const_other: Poly,
}

impl LinearInVar {
    fn from_term(t: &Term, lin_var: u8, other_var: u8) -> Option<Self> {
        match t {
            Term::Zero => Some(Self {
                coeff_lin: Poly::constant(0),
                const_other: Poly::constant(0),
            }),
            Term::Var(v) if *v == lin_var => Some(Self {
                coeff_lin: Poly::constant(1),
                const_other: Poly::constant(0),
            }),
            Term::Var(v) if *v == other_var => Some(Self {
                coeff_lin: Poly::constant(0),
                const_other: Poly::var(),
            }),
            Term::Var(_) => None,
            Term::Succ(inner) => {
                let l = Self::from_term(inner, lin_var, other_var)?;
                Some(Self {
                    coeff_lin: l.coeff_lin,
                    const_other: l.const_other.add(&Poly::constant(1))?,
                })
            }
            Term::Add(a, b) => {
                let la = Self::from_term(a, lin_var, other_var)?;
                let lb = Self::from_term(b, lin_var, other_var)?;
                Some(Self {
                    coeff_lin: la.coeff_lin.add(&lb.coeff_lin)?,
                    const_other: la.const_other.add(&lb.const_other)?,
                })
            }
            Term::Mul(a, b) => {
                let la = Self::from_term(a, lin_var, other_var)?;
                let lb = Self::from_term(b, lin_var, other_var)?;
                // Non-linear in lin_var if both factors contain lin_var
                if !la.coeff_lin.coeffs.is_empty() && !lb.coeff_lin.coeffs.is_empty() {
                    return None;
                }
                let cx1 = la.coeff_lin.mul(&lb.const_other)?;
                let cx2 = lb.coeff_lin.mul(&la.const_other)?;
                Some(Self {
                    coeff_lin: cx1.add(&cx2)?,
                    const_other: la.const_other.mul(&lb.const_other)?,
                })
            }
        }
    }
}

fn cauchy_bound(p: &Poly) -> u128 {
    let Some(deg) = p.degree() else {
        return 0;
    };
    if deg == 0 {
        return 0;
    }
    let abs_lc = p.leading_coeff().unsigned_abs();
    let max_other = p.coeffs[..deg]
        .iter()
        .map(|c| c.unsigned_abs())
        .max()
        .unwrap_or(0);
    1u128.saturating_add(max_other / abs_lc)
}

/// Exact solver for the set of `x ∈ N` satisfying `∃y1 ∈ N. P(x, y1) = Q(x, y1)`
/// when `y1` appears linearly: `A(x) * y1 = B(x)` for `A, B ∈ Z[x]`.
fn solve_exists_linear_in_y_set(lhs: &Term, rhs: &Term) -> Option<SolutionSet> {
    let l = LinearInVar::from_term(lhs, 1, 0)?;
    let r = LinearInVar::from_term(rhs, 1, 0)?;

    // A(x) * y1 = B(x)
    let a = l.coeff_lin.sub(&r.coeff_lin)?;
    let b = r.const_other.sub(&l.const_other)?;

    // Case 1: A(x) == 0 => holds iff B(x) == 0
    let Some(deg_a) = a.degree() else {
        return b.roots_in_nat();
    };

    // Case 2: B(x) == 0 => y1 = 0 always works for every x ∈ N
    if b.degree().is_none() {
        return Some(SolutionSet::all());
    }

    let satisfies_at = |x: u128| -> Option<bool> {
        let ax = a.eval(x)?;
        let bx = b.eval(x)?;
        if ax == 0 {
            Some(bx == 0)
        } else {
            Some(bx % ax == 0 && (bx / ax) >= 0)
        }
    };

    // Case 3: Constant denominator A(x) = a0 != 0
    if deg_a == 0 {
        let a0 = a.coeffs[0];
        let abs_a0 = a0.unsigned_abs();
        if abs_a0 == 0 || abs_a0 > 10_000 {
            return None;
        }

        // Check divisibility across all residues r in 0..abs_a0
        let mut div_count: u128 = 0;
        for r in 0..abs_a0 {
            if b.eval(r)? % a0 == 0 {
                div_count += 1;
            }
        }
        if div_count == 0 {
            return Some(SolutionSet::empty());
        }
        if div_count == abs_a0 {
            // a0 | B(x) for ALL x ∈ N, so holds iff (B(x) / a0) >= 0
            let p = if a0 > 0 { b.clone() } else { b.scale(-1)? };
            let Some(deg_p) = p.degree() else {
                return Some(SolutionSet::all());
            };
            if deg_p == 0 {
                return if p.coeffs[0] >= 0 {
                    Some(SolutionSet::all())
                } else {
                    Some(SolutionSet::empty())
                };
            }
            let bound = cauchy_bound(&p);
            if bound > 100_000 {
                return None;
            }
            if p.leading_coeff() > 0 {
                let mut excluded = BTreeSet::new();
                for x in 0..=bound {
                    if p.eval(x)? < 0 {
                        excluded.insert(x);
                    }
                }
                return Some(SolutionSet::Cofinite(excluded));
            } else {
                let mut sols = BTreeSet::new();
                for x in 0..=bound {
                    if p.eval(x)? >= 0 {
                        sols.insert(x);
                    }
                }
                return Some(SolutionSet::Finite(sols));
            }
        }
    }

    // Case 4: B(x) / A(x) < 0 asymptotically (leading coeffs have opposite signs) => Finite
    let same_sign = (a.leading_coeff() > 0) == (b.leading_coeff() > 0);
    if !same_sign {
        let bound = cauchy_bound(&a).max(cauchy_bound(&b));
        if bound > 100_000 {
            return None;
        }
        let mut sols = BTreeSet::new();
        for x in 0..=bound {
            if satisfies_at(x)? {
                sols.insert(x);
            }
        }
        return Some(SolutionSet::Finite(sols));
    }

    // Case 5: deg(A) >= 1 — use polynomial pseudo-division:
    // c * B(x) = Q(x) * A(x) + R(x), deg(R) < deg(A), c > 0
    if deg_a >= 1 {
        let (c, q, rem) = b.pseudo_div(&a)?;

        if rem.coeffs.is_empty() {
            // Exact division: for all x with A(x) != 0, y = Q(x) / c
            let abs_c = c.unsigned_abs();
            if abs_c == 0 || abs_c > 10_000 {
                return None;
            }
            let mut div_count: u128 = 0;
            for r in 0..abs_c {
                if q.eval(r)? % c == 0 {
                    div_count += 1;
                }
            }
            let bound = cauchy_bound(&a).max(cauchy_bound(&q));
            if bound > 100_000 {
                return None;
            }
            if div_count == 0 {
                // Only roots of A(x) = 0 could possibly work (where B(x) = 0 too)
                let mut sols = BTreeSet::new();
                for x in 0..=bound {
                    if satisfies_at(x)? {
                        sols.insert(x);
                    }
                }
                return Some(SolutionSet::Finite(sols));
            }
            if div_count == abs_c {
                // c | Q(x) for all x; check asymptotic sign of Q(x)
                let goes_nonneg = match q.degree() {
                    None => true,
                    Some(_) => q.leading_coeff() > 0,
                };
                if goes_nonneg {
                    let mut excluded = BTreeSet::new();
                    for x in 0..=bound {
                        if !satisfies_at(x)? {
                            excluded.insert(x);
                        }
                    }
                    return Some(SolutionSet::Cofinite(excluded));
                } else {
                    let mut sols = BTreeSet::new();
                    for x in 0..=bound {
                        if satisfies_at(x)? {
                            sols.insert(x);
                        }
                    }
                    return Some(SolutionSet::Finite(sols));
                }
            }
        } else {
            // Non-zero remainder R(x) with deg(R) < deg(A):
            // A(x) | B(x) => A(x) | R(x), impossible for x > bound!
            let abs_ad = a.leading_coeff().unsigned_abs();
            let s_a = a.coeffs[..deg_a]
                .iter()
                .try_fold(0u128, |acc, &v| acc.checked_add(v.unsigned_abs()))?;
            let s_r = rem
                .coeffs
                .iter()
                .try_fold(0u128, |acc, &v| acc.checked_add(v.unsigned_abs()))?;
            let bound = (s_a.checked_add(s_r)? / abs_ad).max(s_r.checked_add(1)?);
            if bound > 100_000 {
                return None;
            }
            let mut sols = BTreeSet::new();
            for x in 0..=bound {
                if satisfies_at(x)? {
                    sols.insert(x);
                }
            }
            return Some(SolutionSet::Finite(sols));
        }
    }

    None
}

/// Evaluate a 2-variable term modulo `m` at `(x, y)`.
fn eval_term_mod(t: &Term, x: u64, y: u64, m: u64) -> Option<u64> {
    match t {
        Term::Zero => Some(0),
        Term::Var(0) => Some(x % m),
        Term::Var(1) => Some(y % m),
        Term::Var(_) => None,
        Term::Succ(inner) => Some((eval_term_mod(inner, x, y, m)? + 1) % m),
        Term::Add(a, b) => Some((eval_term_mod(a, x, y, m)? + eval_term_mod(b, x, y, m)?) % m),
        Term::Mul(a, b) => Some((eval_term_mod(a, x, y, m)? * eval_term_mod(b, x, y, m)?) % m),
    }
}

/// Returns true if `lhs(x, y) = rhs(x, y)` has NO solution modulo `m` for some
/// small modulus `m ∈ {2, 3, 4}` (proving `∃y. lhs = rhs` is unsatisfiable).
fn has_modular_obstruction_2var(lhs: &Term, rhs: &Term) -> bool {
    for &m in &[2u64, 3, 4] {
        let mut any_sol = false;
        'outer: for x in 0..m {
            for y in 0..m {
                match (eval_term_mod(lhs, x, y, m), eval_term_mod(rhs, x, y, m)) {
                    (Some(a), Some(b)) if a == b => {
                        any_sol = true;
                        break 'outer;
                    }
                    (Some(_), Some(_)) => {}
                    _ => return false,
                }
            }
        }
        if !any_sol {
            return true;
        }
    }
    false
}

/// Evaluate `f` at concrete `x = k`, falling back to concrete substitution +
/// simplification when `eval_formula` returns `Unknown` for small `k`.
fn eval_at_x(f: &Formula, k: u128, inner_limit: u128) -> TriBool {
    let mut env = vec![k];
    let res = eval_formula(f, &mut env, inner_limit);
    if res != TriBool::Unknown || k > 32 {
        return res;
    }
    // Concrete substitution: replace Var(0) with k (without shifting binders,
    // since Var(0) is the free variable; instead substitute into Term::numeral(k)
    // directly).
    let substituted = substitute_free_x(f, &Term::numeral(k as usize));
    let simp = simplify(&substituted, 0);
    if is_tautology(&simp) {
        return TriBool::True;
    }
    if is_contradiction(&simp) {
        return TriBool::False;
    }
    let mut env2 = vec![k];
    eval_formula(&simp, &mut env2, inner_limit)
}

fn substitute_free_x_term(t: &Term, repl: &Term) -> Term {
    match t {
        Term::Zero => Term::Zero,
        Term::Var(0) => repl.clone(),
        Term::Var(v) => Term::Var(*v),
        Term::Succ(inner) => Term::succ(substitute_free_x_term(inner, repl)),
        Term::Add(a, b) => Term::add(
            substitute_free_x_term(a, repl),
            substitute_free_x_term(b, repl),
        ),
        Term::Mul(a, b) => Term::mul(
            substitute_free_x_term(a, repl),
            substitute_free_x_term(b, repl),
        ),
    }
}

fn substitute_free_x(f: &Formula, repl: &Term) -> Formula {
    match f {
        Formula::Eq(a, b) => {
            Formula::eq(substitute_free_x_term(a, repl), substitute_free_x_term(b, repl))
        }
        Formula::Not(inner) => Formula::not(substitute_free_x(inner, repl)),
        Formula::And(a, b) => {
            Formula::and(substitute_free_x(a, repl), substitute_free_x(b, repl))
        }
        Formula::Exists(body) => Formula::exists(substitute_free_x(body, repl)),
    }
}

/// Extract a sound necessary `SolutionSet` for `x` from a single instantiated
/// condition `inst` (which must hold for every solution `x`).
fn necessary_set_from(inst: &Formula) -> Option<SolutionSet> {
    if is_contradiction(inst) {
        return Some(SolutionSet::empty());
    }
    if is_tautology(inst) {
        return Some(SolutionSet::all());
    }
    if inst.is_quantifier_free() {
        return solve_qf(inst, 0, &[]);
    }
    if let Formula::Exists(body) = inst {
        if let Formula::Eq(lhs, rhs) = body.as_ref() {
            if let Some(set) = solve_exists_linear_in_y_set(lhs, rhs) {
                return Some(set);
            }
            match solve_exists_linear_in_x(lhs, rhs) {
                Some(Decision::Unique(k)) => {
                    if let Ok(ku) = u128::try_from(k) {
                        return Some(SolutionSet::singleton(ku));
                    }
                }
                Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable)) => {
                    return Some(SolutionSet::empty());
                }
                _ => {}
            }
        }
    }
    if let Formula::Not(inner) = inst {
        if let Formula::Exists(body) = inner.as_ref() {
            if let Formula::Eq(lhs, rhs) = body.as_ref() {
                if let Some(set) = solve_exists_linear_in_y_set(lhs, rhs) {
                    return Some(set.complement());
                }
            }
        }
    }
    None
}

/// Universal instantiation for `Not(Exists(body))` (i.e. `∀y1. ¬body(x, y1)`).
/// Instantiates `y1` (and `y2` if `body` is `Exists(...)`) with small terms
/// `{0, 1, 2, x, S(x)}` to derive a sound necessary set of candidate `x` values.
fn universal_instantiation_candidates(body: &Formula) -> SolutionSet {
    let samples = [
        Term::zero(),
        Term::numeral(1),
        Term::numeral(2),
        Term::var(0),
        Term::succ(Term::var(0)),
    ];
    let inner_samples = [Term::zero(), Term::numeral(1), Term::var(0), Term::succ(Term::var(0))];

    let mut candidates = SolutionSet::all();

    for t1 in &samples {
        let inst1 = simplify(&Formula::not(body.substitute_and_eliminate(1, t1)), 0);
        if let Some(set) = necessary_set_from(&inst1) {
            candidates = candidates.intersect(set);
            if candidates.is_empty() {
                return candidates;
            }
        }
        // If body was `∃y2. ψ`, then `inst1` is `¬∃y2. ψ'`, so instantiate `y2` too
        if let Formula::Not(inner1) = &inst1 {
            if let Formula::Exists(body2) = inner1.as_ref() {
                for t2 in &inner_samples {
                    let inst2 = simplify(&Formula::not(body2.substitute_and_eliminate(1, t2)), 0);
                    if let Some(set) = necessary_set_from(&inst2) {
                        candidates = candidates.intersect(set);
                        if candidates.is_empty() {
                            return candidates;
                        }
                    }
                }
            }
        }
    }

    candidates
}

/// Helper: solve `denom * x = num(y)` for constant `denom != 0`, optionally
/// excluding any `y` where `excluded_a(y) == 0`.
fn solve_const_denom(num: &Poly, denom: i128, excluded_a: Option<&Poly>) -> Option<Decision> {
    let abs_d = denom.checked_abs()? as u128;
    if abs_d == 0 {
        return None;
    }

    match num.degree() {
        None => {
            // denom * x = 0 => x = 0, provided there exists y in N with excluded_a(y) != 0
            // (since excluded_a is non-zero polynomial, infinitely many y have excluded_a(y) != 0).
            Some(Decision::Unique(BigUint::zero()))
        }
        Some(0) => {
            let c0 = num.coeffs[0];
            if c0 % denom == 0 {
                let x = c0 / denom;
                if x >= 0 {
                    return Some(Decision::Unique(BigUint::from(x as u128)));
                }
            }
            Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable))
        }
        Some(deg) => {
            // Check whether num(y) / denom -> +inf or -inf as y -> +inf
            let lc = num.leading_coeff();
            let goes_positive = (lc > 0 && denom > 0) || (lc < 0 && denom < 0);

            if goes_positive {
                // If any residue r in 0..abs_d has num(r) % denom == 0, then
                // for all sufficiently large m, y = r + m * abs_d yields distinct
                // increasing non-negative x values => InfinitelyMany.
                if abs_d > 50_000 {
                    return None;
                }
                let mut found_residue: Option<u128> = None;
                for r in 0..abs_d {
                    let val = num.eval(r)?;
                    if val % denom == 0 {
                        found_residue = Some(r);
                        break;
                    }
                }
                if let Some(r) = found_residue {
                    // Compute monotonicity threshold `y_mono` via Cauchy's bound on `num'(y)`:
                    // for all `y >= y_mono`, `num(y) / denom` is strictly increasing.
                    let sign_d: i128 = if denom > 0 { 1 } else { -1 };
                    let all_nonneg_deriv = (1..=deg).all(|i| {
                        num.coeffs[i].checked_mul(sign_d).map_or(false, |v| v >= 0)
                    });
                    let y_mono: Option<u128> = if all_nonneg_deriv {
                        Some(0)
                    } else {
                        let lead_deriv = (deg as u128).checked_mul(lc.unsigned_abs());
                        let max_other_deriv = (1..deg)
                            .filter_map(|i| (i as u128).checked_mul(num.coeffs[i].unsigned_abs()))
                            .max()
                            .unwrap_or(0);
                        lead_deriv
                            .map(|ld| 1u128.saturating_add(max_other_deriv / ld))
                            .filter(|&b| b <= 100_000)
                    };

                    if let Some(ym) = y_mono {
                        // Exact minimum: scan 0..=ym, then find the first valid y > ym.
                        let mut best_x: Option<u128> = None;
                        let mut exact_ok = true;
                        for y in 0..=ym {
                            if let Some(a_poly) = excluded_a {
                                if a_poly.eval(y) == Some(0) {
                                    continue;
                                }
                            }
                            if let Some(val) = num.eval(y) {
                                if val % denom == 0 {
                                    let x = val / denom;
                                    if x >= 0 {
                                        let xu = x as u128;
                                        best_x = Some(best_x.map_or(xu, |b| b.min(xu)));
                                    }
                                }
                            } else {
                                exact_ok = false;
                                break;
                            }
                        }
                        if exact_ok && best_x == Some(0) {
                            return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                                MayoEvidence::ExactMin(BigUint::zero()),
                            )));
                        }
                        if exact_ok {
                            // Scan y > ym until the first valid non-negative x; since
                            // num(y) / denom is strictly increasing for y >= ym, no larger y
                            // can produce a smaller x.
                            let scan_end = ym.saturating_add(100_000);
                            let mut found_after: Option<u128> = None;
                            for y in (ym + 1)..=scan_end {
                                if let Some(a_poly) = excluded_a {
                                    if a_poly.eval(y) == Some(0) {
                                        continue;
                                    }
                                }
                                if let Some(val) = num.eval(y) {
                                    if val % denom == 0 {
                                        let x = val / denom;
                                        if x >= 0 {
                                            found_after = Some(x as u128);
                                            break;
                                        }
                                    }
                                } else {
                                    break;
                                }
                            }
                            if let Some(after_x) = found_after {
                                let exact_min = best_x.map_or(after_x, |b| b.min(after_x));
                                return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                                    MayoEvidence::ExactMin(BigUint::from(exact_min)),
                                )));
                            }
                        }
                    }

                    // Fallback: find any concrete non-negative witness x = num(y) / denom.
                    let mut witness: Option<u128> = None;
                    for m in 0u128..10_000 {
                        let Some(y) = m.checked_mul(abs_d).and_then(|v| v.checked_add(r)) else {
                            break;
                        };
                        if let Some(a_poly) = excluded_a {
                            if a_poly.eval(y) == Some(0) {
                                continue;
                            }
                        }
                        if let Some(val) = num.eval(y) {
                            if val % denom == 0 {
                                let x = val / denom;
                                if x >= 0 {
                                    witness = Some(x as u128);
                                    break;
                                }
                            }
                        } else {
                            break;
                        }
                    }
                    let mayo_ev = match witness {
                        Some(0) => MayoEvidence::Eliminated,
                        Some(w) => MayoEvidence::UpperBound(BigUint::from(w)),
                        None => MayoEvidence::Unknown,
                    };
                    return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                        mayo_ev,
                    )));
                } else {
                    return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                }
            } else {
                // num(y) / denom -> -inf: only finitely many y can have num(y) / denom >= 0.
                // Bound y using Cauchy's bound on num(y).
                let abs_lc = lc.unsigned_abs();
                let max_other = num.coeffs[..deg]
                    .iter()
                    .map(|c| c.unsigned_abs())
                    .max()
                    .unwrap_or(0);
                let bound = 1u128.saturating_add(max_other / abs_lc);
                if bound > 100_000 {
                    return None;
                }
                let mut sols = BTreeSet::new();
                for y in 0..=bound {
                    if let Some(a_poly) = excluded_a {
                        if a_poly.eval(y)? == 0 {
                            continue;
                        }
                    }
                    let val = num.eval(y)?;
                    if val % denom == 0 {
                        let x = val / denom;
                        if x >= 0 {
                            sols.insert(x as u128);
                            if sols.len() >= 2 {
                                let mut it = sols.iter();
                                return Some(Decision::NotUnique(
                                    NotUniqueReason::MultipleSolutions(
                                        *it.next().unwrap(),
                                        *it.next().unwrap(),
                                        false,
                                    ),
                                ));
                            }
                        }
                    }
                }
                Some(SolutionSet::Finite(sols).into_decision())
            }
        }
    }
}

/// Exact solver for `∃y1. P(x, y1) = Q(x, y1)` when `x` appears linearly,
/// i.e. `A(y) * x = B(y)` for univariate polynomials `A, B ∈ Z[y]`.
fn solve_exists_linear_in_x(lhs: &Term, rhs: &Term) -> Option<Decision> {
    let l = LinearInVar::from_term(lhs, 0, 1)?;
    let r = LinearInVar::from_term(rhs, 0, 1)?;

    // A(y) * x = B(y)
    let a = l.coeff_lin.sub(&r.coeff_lin)?;
    let b = r.const_other.sub(&l.const_other)?;

    // Case 1: A(y) == 0 (x cancels out)
    let Some(deg_a) = a.degree() else {
        let b_roots = b.roots_in_nat()?;
        return if b_roots.is_empty() {
            Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable))
        } else {
            Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                MayoEvidence::Eliminated,
            )))
        };
    };

    // Case 2: deg(A) == 0 (constant denominator)
    if deg_a == 0 {
        return solve_const_denom(&b, a.coeffs[0], None);
    }

    // Case 3: deg(A) >= 1
    // First check if A(y) = 0 has any root y0 in N where B(y0) = 0 too (=> all x work!)
    if let SolutionSet::Finite(a_roots) = a.roots_in_nat()? {
        for y0 in a_roots {
            if b.eval(y0)? == 0 {
                return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                    MayoEvidence::Eliminated,
                )));
            }
        }
    } else {
        return None;
    }

    // Pseudo-division: c * B(y) = Q(y) * A(y) + R(y), deg(R) < deg(A), c > 0
    let (c, q, rem) = b.pseudo_div(&a)?;

    // Subcase 3a: R(y) == 0 => exact division, x = Q(y) / c for all y with A(y) != 0
    if rem.coeffs.is_empty() {
        return solve_const_denom(&q, c, Some(&a));
    }

    // Subcase 3b: R(y) != 0 and deg(R) < deg(A) => A(y) | R(y) has only FINITELY MANY y in N!
    let mut sols: BTreeSet<BigUint> = BTreeSet::new();

    if deg_a == 1 {
        // A(y) = a1 * y + a0, R(y) = r0 (non-zero constant).
        // Every solution satisfies (a1 * y + a0) | r0.
        let a0 = a.coeffs[0];
        let a1 = a.coeffs[1];
        let abs_r0 = rem.coeffs[0].unsigned_abs();
        if abs_r0 > 1_000_000_000_000 {
            return None;
        }

        let mut test_divisor = |div: i128| -> Option<bool> {
            // Solve a1 * y + a0 = div
            let num_y = div.checked_sub(a0)?;
            if num_y % a1 == 0 {
                let y = num_y / a1;
                if y >= 0 {
                    let yu = y as u128;
                    let ay = a.eval(yu)?;
                    if ay != 0 {
                        if let Some(by) = b.eval(yu) {
                            if by % ay == 0 {
                                let x = by / ay;
                                if x >= 0 {
                                    sols.insert(BigUint::from(x as u128));
                                    if sols.len() >= 2 {
                                        return Some(true);
                                    }
                                }
                            }
                        } else {
                            // BigInt fallback when B(y) overflows i128
                            let by_big = b.eval_big(yu);
                            let ay_big = BigInt::from(ay);
                            if (&by_big % &ay_big).is_zero() {
                                let x_big = by_big / ay_big;
                                if !x_big.is_negative() {
                                    sols.insert(x_big.to_biguint().unwrap());
                                    if sols.len() >= 2 {
                                        return Some(true);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Some(false)
        };

        let find_all = abs_r0 <= 1_000_000;
        if !find_all {
            // Check y = 0 first so x = 0 (if valid) is immediately captured.
            let _ = test_divisor(a0);
        }

        let mut d: u128 = 1;
        while d.saturating_mul(d) <= abs_r0 {
            if abs_r0 % d == 0 {
                let d_i = i128::try_from(d).ok()?;
                let hit1 = test_divisor(d_i)? || test_divisor(d_i.checked_neg()?)?;
                if !find_all && hit1 {
                    let mut it = sols.iter();
                    let k1 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                    let k2 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        k1, k2, false,
                    )));
                }
                let q_div = abs_r0 / d;
                if q_div != d {
                    let q_i = i128::try_from(q_div).ok()?;
                    let hit2 = test_divisor(q_i)? || test_divisor(q_i.checked_neg()?)?;
                    if !find_all && hit2 {
                        let mut it = sols.iter();
                        let k1 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                        let k2 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                        return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                            k1, k2, false,
                        )));
                    }
                }
            }
            d += 1;
        }

        return Some(match sols.len() {
            0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
            1 => Decision::Unique(sols.into_iter().next().unwrap()),
            _ => {
                let mut it = sols.iter();
                let k1 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                let k2 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, find_all))
            }
        });
    }

    // deg(A) >= 2:
    // For all y >= 1: |A(y)| >= y^(d-1) * (|a_d| * y - S_A) and |R(y)| <= S_R * y^(d-1),
    // and every root of R(y) = 0 satisfies y <= 1 + S_R.
    // Hence for all y > max(floor((S_A + S_R) / |a_d|), 1 + S_R), 0 < |R(y)| < |A(y)|,
    // so A(y) cannot divide R(y).
    let abs_ad = a.leading_coeff().unsigned_abs();
    let s_a = a.coeffs[..deg_a]
        .iter()
        .try_fold(0u128, |acc, &v| acc.checked_add(v.unsigned_abs()))?;
    let s_r = rem
        .coeffs
        .iter()
        .try_fold(0u128, |acc, &v| acc.checked_add(v.unsigned_abs()))?;
    let div_bound = s_a.checked_add(s_r)? / abs_ad;
    let root_bound = s_r.checked_add(1)?;
    let y_max = div_bound.max(root_bound);

    if y_max > 100_000 {
        return None;
    }

    for y in 0..=y_max {
        let ay = a.eval(y)?;
        if ay == 0 {
            continue;
        }
        if let Some(by) = b.eval(y) {
            if by % ay == 0 {
                let x = by / ay;
                if x >= 0 {
                    sols.insert(BigUint::from(x as u128));
                    if sols.len() >= 2 {
                        let mut it = sols.iter();
                        let k1 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                        let k2 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                        return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                            k1, k2, false,
                        )));
                    }
                }
            }
        } else {
            let by_big = b.eval_big(y);
            let ay_big = BigInt::from(ay);
            if (&by_big % &ay_big).is_zero() {
                let x_big = by_big / ay_big;
                if !x_big.is_negative() {
                    sols.insert(x_big.to_biguint().unwrap());
                    if sols.len() >= 2 {
                        let mut it = sols.iter();
                        let k1 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                        let k2 = it.next().unwrap().try_into().unwrap_or(u128::MAX);
                        return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                            k1, k2, false,
                        )));
                    }
                }
            }
        }
    }

    Some(match sols.len() {
        0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
        1 => Decision::Unique(sols.into_iter().next().unwrap()),
        _ => unreachable!(),
    })
}

/// Decide whether `formula` (with free variable `x = Var(0)`) is satisfied by
/// a unique `k ∈ N`.
pub fn decide(formula: &Formula, config: &DeciderConfig) -> Decision {
    let prof = config.profile;
    let tick = || if prof { Some(Instant::now()) } else { None };

    // Stage 0: Dominance/subsumption pruning for champion search.
    // A positive `x = S^k 0` atom as a proper subformula is provably dominated
    // by either the trivial `x = S^(n-3) 0` baseline or a strictly smaller formula.
    if config.prune_dominated {
        let t = tick();
        if !matches!(formula, Formula::Eq(_, _)) && has_positive_x_numeral(formula) {
            record_stage(STAGE_PRUNE, t, true);
            return Decision::Pruned;
        }
        record_stage(STAGE_PRUNE, t, false);
    }

    decide_inner(formula, config, 0, Some(formula.size()))
}

fn numeral_value(t: &Term) -> Option<usize> {
    let mut k = 0usize;
    let mut cur = t;
    while let Term::Succ(inner) = cur {
        k += 1;
        cur = inner;
    }
    if *cur == Term::Zero {
        Some(k)
    } else {
        None
    }
}

fn x_numeral_value(a: &Term, b: &Term) -> Option<usize> {
    if *a == Term::Var(0) {
        numeral_value(b)
    } else if *b == Term::Var(0) {
        numeral_value(a)
    } else {
        None
    }
}

/// True iff `f` contains an atom `x = S^k 0` in positive polarity (under an
/// even number of `¬`; `∧` and `∃` preserve polarity).
///
/// With the atom `A` replaced by `⊥`/`⊤` we get `φ_F ⊆ φ ⊆ φ_T`, and `A` holds
/// only at `x = k`. So either `k ∈ sat(φ)` (so `min ≤ k < size - 3`, beaten by
/// `x = S^(n-3) 0`), or `sat(φ) = sat(φ_F)`, which collapses its parent connective
/// and is equivalent to a strictly smaller formula.
pub fn has_positive_x_numeral(f: &Formula) -> bool {
    fn go(f: &Formula, positive: bool) -> bool {
        match f {
            Formula::Eq(a, b) => positive && x_numeral_value(a, b).is_some(),
            Formula::Not(i) => go(i, !positive),
            Formula::Exists(i) => go(i, positive),
            Formula::And(a, b) => go(a, positive) || go(b, positive),
        }
    }
    go(f, true)
}

/// If `f` syntactically implies `x = k` (so `sat(f) ⊆ {k}`), return `Some(k)`.
fn necessary_x_numeral(f: &Formula) -> Option<usize> {
    match f {
        Formula::Eq(a, b) => x_numeral_value(a, b),
        Formula::And(a, b) => necessary_x_numeral(a).or_else(|| necessary_x_numeral(b)),
        Formula::Exists(body) => necessary_x_numeral(body),
        // `∀y. body` is `¬∃y. ¬body`, which implies `body[y := 0]`.
        Formula::Not(inner) => match inner.as_ref() {
            Formula::Exists(ebody) => match ebody.as_ref() {
                Formula::Not(ubody) => necessary_x_numeral(ubody),
                _ => None,
            },
            _ => None,
        },
    }
}

type Assign = Vec<(u8, u8)>;

fn merge_assign(a: &Assign, b: &Assign) -> Option<Assign> {
    let mut out = a.clone();
    for &(v, val) in b {
        match out.iter().find(|(w, _)| *w == v) {
            Some(&(_, old)) if old != val => return None,
            Some(_) => {}
            None => out.push((v, val)),
        }
    }
    out.sort_unstable();
    Some(out)
}

fn cross_assign_bounded(a: &[Assign], b: &[Assign], limit: usize) -> Option<Vec<Assign>> {
    let mut out = Vec::new();
    for x in a {
        for y in b {
            if let Some(m) = merge_assign(x, y) {
                out.push(m);
                if out.len() > limit {
                    return None;
                }
            }
        }
    }
    Some(out)
}

/// Exact disjunction of variable-to-small-constant assignments under which `t = k`
/// over `N`, capped at `limit` alternatives (returns `None` if it exceeds `limit`).
fn forced_eq_const(t: &Term, k: u8, limit: usize) -> Option<Vec<Assign>> {
    let mut out = match t {
        Term::Zero => {
            if k == 0 {
                vec![vec![]]
            } else {
                vec![]
            }
        }
        Term::Var(v) => vec![vec![(*v, k)]],
        Term::Succ(u) => {
            if k == 0 {
                vec![]
            } else {
                forced_eq_const(u, k - 1, limit)?
            }
        }
        Term::Add(a, b) => {
            let mut acc = Vec::new();
            for ka in 0..=k {
                let kb = k - ka;
                let la = forced_eq_const(a, ka, limit)?;
                if la.is_empty() {
                    continue;
                }
                let lb = forced_eq_const(b, kb, limit)?;
                if lb.is_empty() {
                    continue;
                }
                let prod = cross_assign_bounded(&la, &lb, limit)?;
                acc.extend(prod);
                if acc.len() > limit {
                    return None;
                }
            }
            acc
        }
        Term::Mul(a, b) => {
            if k == 0 {
                let mut acc = forced_eq_const(a, 0, limit)?;
                let b0 = forced_eq_const(b, 0, limit)?;
                acc.extend(b0);
                acc
            } else {
                let mut acc = Vec::new();
                for d in 1..=k {
                    if k % d != 0 {
                        continue;
                    }
                    let la = forced_eq_const(a, d, limit)?;
                    if la.is_empty() {
                        continue;
                    }
                    let lb = forced_eq_const(b, k / d, limit)?;
                    if lb.is_empty() {
                        continue;
                    }
                    let prod = cross_assign_bounded(&la, &lb, limit)?;
                    acc.extend(prod);
                    if acc.len() > limit {
                        return None;
                    }
                }
                acc
            }
        }
    };
    for asg in &mut out {
        asg.sort_unstable();
    }
    out.sort();
    out.dedup();
    if out.len() > limit {
        return None;
    }
    Some(out)
}

fn replace_var_in_formula(f: &Formula, target: u8, repl: &Term) -> Formula {
    match f {
        Formula::Eq(a, b) => Formula::eq(
            replace_var_in_term(a, target, repl),
            replace_var_in_term(b, target, repl),
        ),
        Formula::Not(i) => Formula::not(replace_var_in_formula(i, target, repl)),
        Formula::Exists(i) => Formula::exists(replace_var_in_formula(i, target, repl)),
        Formula::And(a, b) => Formula::and(
            replace_var_in_formula(a, target, repl),
            replace_var_in_formula(b, target, repl),
        ),
    }
}

fn replace_vars_in_formula(f: &Formula, assign: &Assign) -> Formula {
    fn term(t: &Term, assign: &Assign) -> Term {
        let mut out = t.clone();
        for &(v, val) in assign {
            out = replace_var_in_term(&out, v, &Term::numeral(val as usize));
        }
        out
    }
    match f {
        Formula::Eq(a, b) => Formula::eq(term(a, assign), term(b, assign)),
        Formula::Not(i) => Formula::not(replace_vars_in_formula(i, assign)),
        Formula::Exists(i) => Formula::exists(replace_vars_in_formula(i, assign)),
        Formula::And(a, b) => Formula::and(
            replace_vars_in_formula(a, assign),
            replace_vars_in_formula(b, assign),
        ),
    }
}

/// Find the conjunct of `body` equating a small constant `k ∈ 0..=4` to an
/// `Add`/`Mul` term with the fewest assignment alternatives (all vars `<= m`).
fn find_best_forced_const_split(body: &Formula, m: usize) -> Option<Vec<Assign>> {
    const MAX_CONST: u8 = 4;
    const MAX_ALTS: usize = 8;

    let mut conjuncts = Vec::new();
    flatten_and(body, &mut conjuncts);
    let mut best: Option<Vec<Assign>> = None;

    for c in conjuncts {
        if let Formula::Eq(l, r) = c {
            let (k, t) = if let Some(kv) = numeral_value(l) {
                if kv <= MAX_CONST as usize {
                    (kv as u8, r)
                } else {
                    continue;
                }
            } else if let Some(kv) = numeral_value(r) {
                if kv <= MAX_CONST as usize {
                    (kv as u8, l)
                } else {
                    continue;
                }
            } else {
                continue;
            };
            if !matches!(t, Term::Add(_, _) | Term::Mul(_, _)) {
                continue;
            }
            let Some(alts) = forced_eq_const(t, k, MAX_ALTS) else {
                continue;
            };
            if alts.iter().any(|asg| asg.iter().any(|(v, _)| (*v as usize) > m)) {
                continue;
            }
            if best.as_ref().map_or(true, |b| alts.len() < b.len()) {
                let is_empty = alts.is_empty();
                best = Some(alts);
                if is_empty {
                    break;
                }
            }
        }
    }
    best
}

fn instantiate_branch(body: &Formula, m: usize, asg: &Assign) -> Formula {
    let mut branch = replace_vars_in_formula(body, asg);
    for _ in 0..m {
        branch = Formula::exists(branch);
    }
    if let Some(&(_, k)) = asg.iter().find(|(v, _)| *v == 0) {
        branch = Formula::and(Formula::eq(Term::numeral(k as usize), Term::Var(0)), branch);
    }
    branch
}

/// Exact `SolutionSet` solver for `∃... (k = t ∧ ...)` via small-constant splitting,
/// enabling exact complementation for negated formulas `¬(...)`.
fn solve_forced_set(f: &Formula, depth: usize) -> Option<SolutionSet> {
    let owned;
    let s = if depth == 0 {
        f
    } else {
        owned = simplify(f, 0);
        &owned
    };
    if is_contradiction(s) {
        return Some(SolutionSet::empty());
    }
    if is_tautology(s) {
        return Some(SolutionSet::all());
    }
    if s.is_quantifier_free() {
        return solve_qf(s, 0, &[]);
    }
    if let Formula::Not(inner) = s {
        return Some(solve_forced_set(inner, depth)?.complement());
    }
    if let Formula::And(a, b) = s {
        let sa = solve_forced_set(a, depth)?;
        let sb = solve_forced_set(b, depth)?;
        return Some(sa.intersect(sb));
    }
    if let Formula::Exists(body) = s {
        if let Formula::Eq(lhs, rhs) = body.as_ref() {
            if let Some(set) = solve_exists_linear_in_y_set(lhs, rhs) {
                return Some(set);
            }
        }
    }
    if depth >= 3 {
        return None;
    }

    let mut m = 0usize;
    let mut body = s;
    while let Formula::Exists(inner) = body {
        m += 1;
        body = inner;
    }
    let alts = find_best_forced_const_split(body, m)?;
    let mut acc = SolutionSet::empty();
    for asg in &alts {
        let branch = instantiate_branch(body, m, asg);
        let sub_set = solve_forced_set(&branch, depth + 1)?;
        acc = acc.union(sub_set);
    }
    Some(acc)
}

/// Combine `MayoEvidence` values for a non-empty union of satisfiable branches.
fn union_mayo_evidence(evs: &[MayoEvidence]) -> MayoEvidence {
    let mut best_exact: Option<BigUint> = None;
    let mut best_any: Option<BigUint> = None;
    let mut all_exact = true;

    for ev in evs {
        match ev {
            MayoEvidence::Eliminated => {
                // For a satisfiable (InfinitelyMany) branch, Eliminated means 0 ∈ sat.
                return MayoEvidence::Eliminated;
            }
            MayoEvidence::ExactMin(k) => {
                if k.is_zero() {
                    return MayoEvidence::ExactMin(BigUint::zero());
                }
                best_exact = Some(match best_exact {
                    None => k.clone(),
                    Some(b) => b.min(k.clone()),
                });
                best_any = Some(match best_any {
                    None => k.clone(),
                    Some(b) => b.min(k.clone()),
                });
            }
            MayoEvidence::UpperBound(w) => {
                all_exact = false;
                if w.is_zero() {
                    return MayoEvidence::ExactMin(BigUint::zero());
                }
                best_any = Some(match best_any {
                    None => w.clone(),
                    Some(b) => b.min(w.clone()),
                });
            }
            MayoEvidence::Unknown => {
                all_exact = false;
            }
        }
    }

    if all_exact {
        MayoEvidence::ExactMin(best_exact.unwrap())
    } else if let Some(w) = best_any {
        MayoEvidence::UpperBound(w)
    } else {
        MayoEvidence::Unknown
    }
}

/// Soundly combine decisions of branches whose union equals `sat(f)`.
fn combine_union_decisions(decisions: Vec<Decision>) -> Option<Decision> {
    let mut live: Vec<Decision> = decisions
        .into_iter()
        .filter(|d| !matches!(d, Decision::NotUnique(NotUniqueReason::Unsatisfiable)))
        .collect();

    if live.is_empty() {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    if live.len() == 1 {
        let d = live.pop().unwrap();
        return match d {
            Decision::Unique(_) | Decision::NotUnique(_) => Some(d),
            _ => None,
        };
    }

    let mut has_inf = false;
    let mut all_exact_min = true;
    let mut witnesses: BTreeSet<BigUint> = BTreeSet::new();
    let mut mayo_evs: Vec<MayoEvidence> = Vec::with_capacity(live.len());

    for d in &live {
        match d {
            Decision::Unique(k) => {
                witnesses.insert(k.clone());
                mayo_evs.push(MayoEvidence::ExactMin(k.clone()));
            }
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, exact)) => {
                witnesses.insert(BigUint::from(*k1));
                witnesses.insert(BigUint::from(*k2));
                if !exact {
                    all_exact_min = false;
                }
                mayo_evs.push(d.mayo_evidence());
            }
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(ev)) => {
                has_inf = true;
                mayo_evs.push(ev.clone());
            }
            // NoFreeVar, SmtNotUnique, Pruned, Holdout* could be empty or unknown
            _ => return None,
        }
    }

    if has_inf {
        return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
            union_mayo_evidence(&mayo_evs),
        )));
    }

    if witnesses.len() == 1 {
        return Some(Decision::Unique(witnesses.into_iter().next().unwrap()));
    }

    let mut it = witnesses.into_iter();
    let w1 = u128::try_from(it.next()?).ok()?;
    let w2 = u128::try_from(it.next()?).ok()?;
    Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
        w1,
        w2,
        all_exact_min,
    )))
}

/// Decide `∃... (k = t ∧ ...)` and `¬(∃... (k = t ∧ ...))` for small constants
/// `k ∈ 0..=4` and `+`/`*` terms `t` by case-splitting on the exact finite
/// disjunction of variable assignments forcing `t = k`.
fn decide_forced_by_small_const(
    f: &Formula,
    config: &DeciderConfig,
    depth: usize,
) -> Option<Decision> {
    if depth >= 3 {
        return None;
    }

    // Negated case: `¬(...)` via exact SolutionSet union/intersection + complement.
    if let Formula::Not(inner) = f {
        if let Some(set) = solve_forced_set(inner, depth) {
            return Some(set.complement().into_decision());
        }
        return None;
    }

    let mut m = 0usize;
    let mut body = f;
    while let Formula::Exists(inner) = body {
        m += 1;
        body = inner;
    }

    let alts = find_best_forced_const_split(body, m)?;
    if alts.is_empty() {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }

    // Never invoke external solvers, double-count profiling, or prune sub-branches.
    let mut sub_config = config.clone();
    sub_config.use_z3 = false;
    sub_config.use_vampire = false;
    sub_config.use_sage = false;
    sub_config.profile = false;
    sub_config.prune_dominated = false;

    let mut branch_decisions = Vec::with_capacity(alts.len());
    for asg in &alts {
        let branch = instantiate_branch(body, m, asg);
        let dec = decide_inner(&branch, &sub_config, depth + 1, None);
        if matches!(
            dec,
            Decision::Holdout | Decision::HoldoutWithWitness(_) | Decision::Pruned
        ) {
            return None;
        }
        branch_decisions.push(dec);
    }

    combine_union_decisions(branch_decisions)
}

fn decide_inner(
    formula: &Formula,
    config: &DeciderConfig,
    depth: usize,
    orig_size: Option<usize>,
) -> Decision {
    let prof = config.profile;
    let tick = || if prof { Some(Instant::now()) } else { None };

    // Stage 1-2: Free variable check + simplification
    let t = tick();
    if !formula.has_free_var() {
        record_stage(STAGE_SIMPLIFY, t, true);
        return Decision::NotUnique(NotUniqueReason::NoFreeVar);
    }
    let simplified = simplify(formula, 0);
    if !simplified.has_free_var() {
        let dec = if is_contradiction(&simplified) {
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        } else if is_tautology(&simplified) {
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
        } else {
            Decision::NotUnique(NotUniqueReason::NoFreeVar)
        };
        record_stage(STAGE_SIMPLIFY, t, true);
        return dec;
    }
    record_stage(STAGE_SIMPLIFY, t, false);

    // Stage 3: Exact univariate polynomial solver for quantifier-free formulas
    if simplified.is_quantifier_free() {
        let t = tick();
        if let Some(set) = solve_qf(&simplified, 0, &[]) {
            record_stage(STAGE_QF, t, true);
            return set.into_decision();
        }
        record_stage(STAGE_QF, t, false);
    }

    // Stage 3.5: Exact solvers for `∃y1. P(x, y1) = Q(x, y1)` (and its negation)
    if let Formula::Exists(body) = &simplified {
        if let Formula::Eq(lhs, rhs) = body.as_ref() {
            let t = tick();
            if let Some(decision) = solve_exists_linear_in_x(lhs, rhs) {
                record_stage(STAGE_EX_LIN_X, t, true);
                return decision;
            }
            record_stage(STAGE_EX_LIN_X, t, false);

            let t = tick();
            if let Some(set) = solve_exists_linear_in_y_set(lhs, rhs) {
                record_stage(STAGE_EX_LIN_Y, t, true);
                return set.into_decision();
            }
            record_stage(STAGE_EX_LIN_Y, t, false);

            let t = tick();
            if has_modular_obstruction_2var(lhs, rhs) {
                record_stage(STAGE_MOD_2VAR, t, true);
                return Decision::NotUnique(NotUniqueReason::Unsatisfiable);
            }
            record_stage(STAGE_MOD_2VAR, t, false);
        }
    }
    if let Formula::Not(inner) = &simplified {
        if let Formula::Exists(body) = inner.as_ref() {
            if let Formula::Eq(lhs, rhs) = body.as_ref() {
                let t = tick();
                if let Some(set) = solve_exists_linear_in_y_set(lhs, rhs) {
                    record_stage(STAGE_EX_LIN_Y, t, true);
                    return set.complement().into_decision();
                }
                record_stage(STAGE_EX_LIN_Y, t, false);
            }
        }
    }

    // Stage 3.6: Small-constant forced assignment splitting (`k = a + b`, `k = a * b` for k ∈ 0..=4)
    {
        let t = tick();
        if let Some(dec) = decide_forced_by_small_const(&simplified, config, depth) {
            record_stage(STAGE_FORCED_CONST, t, true);
            return dec;
        }
        record_stage(STAGE_FORCED_CONST, t, false);
    }

    // Stage 4: Conjunction & universal-instantiation candidate filtering
    let t = tick();
    let mut conjuncts = Vec::new();
    flatten_and(&simplified, &mut conjuncts);
    {
        let mut candidate_set = SolutionSet::all();
        let mut remaining = Vec::new();
        for c in conjuncts {
            if c.is_quantifier_free() {
                if let Some(s) = solve_qf(c, 0, &[]) {
                    candidate_set = candidate_set.intersect(s);
                    if candidate_set.is_empty() {
                        record_stage(STAGE_CONJ_FILTER, t, true);
                        return Decision::NotUnique(NotUniqueReason::Unsatisfiable);
                    }
                    continue;
                }
            } else if let Formula::Not(inner) = c {
                if let Formula::Exists(body) = inner.as_ref() {
                    let univ_set = universal_instantiation_candidates(body);
                    candidate_set = candidate_set.intersect(univ_set);
                    if candidate_set.is_empty() {
                        record_stage(STAGE_CONJ_FILTER, t, true);
                        return Decision::NotUnique(NotUniqueReason::Unsatisfiable);
                    }
                }
            }
            remaining.push(c);
        }

        if let SolutionSet::Finite(candidates) = candidate_set {
            let mut trues = Vec::new();
            let mut has_unknown = false;
            for k in candidates {
                let mut status = TriBool::True;
                for q in &remaining {
                    status = status.and(eval_at_x(q, k, config.inner_quantifier_limit));
                    if status == TriBool::False {
                        break;
                    }
                }
                match status {
                    TriBool::True => {
                        trues.push(k);
                        if trues.len() >= 2 {
                            record_stage(STAGE_CONJ_FILTER, t, true);
                            return Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                                trues[0], trues[1], !has_unknown,
                            ));
                        }
                    }
                    TriBool::False => {}
                    TriBool::Unknown => {
                        has_unknown = true;
                    }
                }
            }

            if !has_unknown {
                record_stage(STAGE_CONJ_FILTER, t, true);
                return match trues.len() {
                    0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                    1 => Decision::Unique(BigUint::from(trues[0])),
                    _ => unreachable!(),
                };
            }
        }
    }
    record_stage(STAGE_CONJ_FILTER, t, false);

    // If simplification exposed a necessary `x = k` with `k + 3 < orig_size`,
    // then `sat(formula) ⊆ {k}` and it cannot beat `x = S^(n-3) 0`.
    if config.prune_dominated {
        if let Some(n) = orig_size {
            if let Some(k) = necessary_x_numeral(&simplified) {
                if k + 3 < n {
                    return Decision::Pruned;
                }
            }
        }
    }

    // Stage 5: Witness search for 2+ solutions
    let t = tick();
    let mut first_witness: Option<u128> = None;
    let mut all_below_first_false = true;
    for k in 0..=config.witness_limit {
        match eval_at_x(&simplified, k, config.inner_quantifier_limit) {
            TriBool::True => {
                if let Some(k1) = first_witness {
                    if prof {
                        WITNESS_HIST[witness_hist_bucket(k)].fetch_add(1, Ordering::Relaxed);
                    }
                    record_stage(STAGE_WITNESS, t, true);
                    return Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        k1,
                        k,
                        all_below_first_false,
                    ));
                }
                first_witness = Some(k);
            }
            TriBool::False => {}
            TriBool::Unknown => {
                if first_witness.is_none() {
                    all_below_first_false = false;
                }
            }
        }
    }
    record_stage(STAGE_WITNESS, t, false);

    // Stage 5.5: Pure-Rust modular obstruction, parametric witness,
    // alternating-quantifier deciders, and general existential instantiation.
    let t = tick();
    if let Some(dec) = decide_existential_modular_and_parametric(&simplified) {
        record_stage(STAGE_EX_MOD_PARAM, t, true);
        return dec;
    }
    record_stage(STAGE_EX_MOD_PARAM, t, false);

    let t = tick();
    if let Some(dec) = decide_alternating_patterns(&simplified) {
        record_stage(STAGE_ALT_PATTERNS, t, true);
        return dec;
    }
    record_stage(STAGE_ALT_PATTERNS, t, false);

    let t = tick();
    if let Some(dec) = decide_by_instantiation(&simplified, config) {
        record_stage(STAGE_INSTANTIATION, t, true);
        return dec;
    }
    record_stage(STAGE_INSTANTIATION, t, false);

    // Stage 7-8: Optional Z3 / Vampire fallbacks
    decide_external_simplified(&simplified, first_witness.map(BigUint::from), config)
}

/// Run only the external solver fallbacks (Stage 7: Z3, Stage 8: Vampire) on
/// a formula that survived pure-Rust stages (and optionally batched SageMath).
pub fn decide_external(
    formula: &Formula,
    witness: Option<BigUint>,
    config: &DeciderConfig,
) -> Decision {
    let simplified = simplify(formula, 0);
    decide_external_simplified(&simplified, witness, config)
}

fn decide_external_simplified(
    simplified: &Formula,
    mut witness: Option<BigUint>,
    config: &DeciderConfig,
) -> Decision {
    let prof = config.profile;
    let tick = || if prof { Some(Instant::now()) } else { None };

    // Stage 7: Optional Z3 fallback
    if config.use_z3 {
        let t = tick();
        let z3_res = z3_solver::decide_with_z3(simplified, &config.z3_path, config.z3_timeout_ms);
        match z3_res {
            Decision::Unique(k) => {
                record_stage(STAGE_Z3, t, true);
                return Decision::Unique(k);
            }
            Decision::NotUnique(r) => {
                record_stage(STAGE_Z3, t, true);
                return Decision::NotUnique(r);
            }
            Decision::Pruned => {
                record_stage(STAGE_Z3, t, true);
                return Decision::Pruned;
            }
            Decision::HoldoutWithWitness(k) => {
                record_stage(STAGE_Z3, t, false);
                witness = Some(k);
            }
            Decision::Holdout => {
                record_stage(STAGE_Z3, t, false);
            }
        }
    }

    // Stage 8: Optional Vampire theorem prover fallback
    if config.use_vampire {
        let t = tick();
        let dec = vampire_solver::decide_with_vampire(
            simplified,
            witness.as_ref(),
            &config.vampire_path,
            config.vampire_timeout_ms,
        );
        let decided = matches!(
            dec,
            Decision::Unique(_) | Decision::NotUnique(_) | Decision::Pruned
        );
        record_stage(STAGE_VAMPIRE, t, decided);
        return dec;
    }

    match witness {
        Some(k) => Decision::HoldoutWithWitness(k),
        None => Decision::Holdout,
    }
}

/// Evaluate a `Term` modulo `m` with `env[0] = x`, `env[i] = yi`.
fn eval_term_mod_env(t: &Term, env: &[u64], m: u64) -> u64 {
    match t {
        Term::Zero => 0,
        Term::Var(v) => env.get(*v as usize).copied().unwrap_or(0) % m,
        Term::Succ(inner) => (eval_term_mod_env(inner, env, m) + 1) % m,
        Term::Add(a, b) => (eval_term_mod_env(a, env, m) + eval_term_mod_env(b, env, m)) % m,
        Term::Mul(a, b) => (eval_term_mod_env(a, env, m) * eval_term_mod_env(b, env, m)) % m,
    }
}

/// Evaluate a `Term` in `i128` with checked arithmetic.
fn eval_term_i128(t: &Term, env: &[i128]) -> Option<i128> {
    match t {
        Term::Zero => Some(0),
        Term::Var(v) => env.get(*v as usize).copied(),
        Term::Succ(inner) => eval_term_i128(inner, env)?.checked_add(1),
        Term::Add(a, b) => eval_term_i128(a, env)?.checked_add(eval_term_i128(b, env)?),
        Term::Mul(a, b) => eval_term_i128(a, env)?.checked_mul(eval_term_i128(b, env)?),
    }
}

/// Upper bound on total degree of a `Term` (assuming linear substitution `y_i = a_i*x + b_i`).
fn term_degree(t: &Term) -> usize {
    match t {
        Term::Zero => 0,
        Term::Var(_) => 1,
        Term::Succ(inner) => term_degree(inner),
        Term::Add(a, b) => term_degree(a).max(term_degree(b)),
        Term::Mul(a, b) => term_degree(a) + term_degree(b),
    }
}

/// Check if `lhs = rhs` has ANY solution `(y1..yk) ∈ (Z/mZ)^k` for fixed `x_mod`.
fn has_sol_mod_fixed_x(lhs: &Term, rhs: &Term, x_mod: u64, num_y: usize, m: u64) -> bool {
    let mut env = [0u64; 5];
    env[0] = x_mod % m;
    match num_y {
        1 => {
            for y1 in 0..m {
                env[1] = y1;
                if eval_term_mod_env(lhs, &env, m) == eval_term_mod_env(rhs, &env, m) {
                    return true;
                }
            }
            false
        }
        2 => {
            for y1 in 0..m {
                env[1] = y1;
                for y2 in 0..m {
                    env[2] = y2;
                    if eval_term_mod_env(lhs, &env, m) == eval_term_mod_env(rhs, &env, m) {
                        return true;
                    }
                }
            }
            false
        }
        3 => {
            for y1 in 0..m {
                env[1] = y1;
                for y2 in 0..m {
                    env[2] = y2;
                    for y3 in 0..m {
                        env[3] = y3;
                        if eval_term_mod_env(lhs, &env, m) == eval_term_mod_env(rhs, &env, m) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        _ => true,
    }
}

/// Pure-Rust modular obstruction and parametric-witness decider for `(¬)∃y1..yk. lhs = rhs`.
fn decide_existential_modular_and_parametric(f: &Formula) -> Option<Decision> {
    let (negated, mut cur) = match f {
        Formula::Not(inner) => (true, inner.as_ref()),
        other => (false, other),
    };
    let mut num_y = 0usize;
    while let Formula::Exists(body) = cur {
        num_y += 1;
        cur = body.as_ref();
    }
    if num_y == 0 || num_y > 3 {
        return None;
    }
    let Formula::Eq(lhs, rhs) = cur else {
        return None;
    };

    // 1. Small-modulus global unsatisfiability for `∃y1..yk. lhs = rhs`
    let moduli: &[u64] = match num_y {
        1 => &[2, 3, 4, 5, 7, 8, 9],
        2 => &[2, 3, 4, 8],
        3 => &[2, 3, 4],
        _ => &[],
    };
    for &m in moduli {
        let mut any_sol = false;
        for x in 0..m {
            if has_sol_mod_fixed_x(lhs, rhs, x, num_y, m) {
                any_sol = true;
                break;
            }
        }
        if !any_sol {
            return Some(if negated {
                Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
            } else {
                Decision::NotUnique(NotUniqueReason::Unsatisfiable)
            });
        }
    }

    // 2. Fixed-`x` modular obstruction for `¬(∃y1..yk. lhs = rhs)`:
    // If two distinct `x` values have no solution mod some `m`, both satisfy `¬(∃...)`.
    if negated {
        let fixed_moduli: &[u64] = match num_y {
            1 | 2 => &[2, 3, 4, 5, 7, 8, 9, 11],
            3 => &[2, 3, 4, 5],
            _ => &[],
        };
        let mut first_x: Option<u128> = None;
        for x in 0u64..=24 {
            let obstructed = fixed_moduli
                .iter()
                .any(|&m| !has_sol_mod_fixed_x(lhs, rhs, x, num_y, m));
            if obstructed {
                if let Some(x1) = first_x {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        x1,
                        x as u128,
                        false,
                    )));
                }
                first_x = Some(x as u128);
            }
        }
    }

    // 3. Parametric linear polynomial witness: `y_i := a_i * x + b_i`
    // If `lhs(x, y(x)) == rhs(x, y(x))` for `deg + 1` distinct values of `x`,
    // the univariate polynomials are identically equal for all `x ∈ N`.
    let max_deg = term_degree(lhs).max(term_degree(rhs));
    if max_deg <= 8 {
        const LINEAR_WITNESSES: &[(i128, i128)] = &[
            (0, 0),
            (0, 1),
            (0, 2),
            (1, 0),
            (1, 1),
            (1, 2),
            (2, 0),
            (2, 1),
        ];
        let check_witness = |w: &[(i128, i128)]| -> bool {
            let mut env = [0i128; 5];
            for x in 0..=(max_deg as i128) {
                env[0] = x;
                for (i, &(a, b)) in w.iter().enumerate() {
                    env[i + 1] = a * x + b;
                }
                match (eval_term_i128(lhs, &env), eval_term_i128(rhs, &env)) {
                    (Some(lv), Some(rv)) if lv == rv => {}
                    _ => return false,
                }
            }
            true
        };

        let found = match num_y {
            1 => LINEAR_WITNESSES.iter().any(|&w1| check_witness(&[w1])),
            2 => LINEAR_WITNESSES
                .iter()
                .any(|&w1| LINEAR_WITNESSES.iter().any(|&w2| check_witness(&[w1, w2]))),
            3 => {
                const SMALL_W: &[(i128, i128)] = &[(0, 0), (0, 1), (1, 0), (1, 1)];
                SMALL_W.iter().any(|&w1| {
                    SMALL_W
                        .iter()
                        .any(|&w2| SMALL_W.iter().any(|&w3| check_witness(&[w1, w2, w3])))
                })
            }
            _ => false,
        };

        if found {
            return Some(if negated {
                Decision::NotUnique(NotUniqueReason::Unsatisfiable)
            } else {
                Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
            });
        }

        // Rule 4: Piecewise parametric witness allowing `y_i = x - 1` (valid for all `x >= 1`),
        // plus direct check at `x = 0` when negated.
        const PIECEWISE_W: &[(i128, i128)] = &[(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)];
        let check_x_ge_1 = |w: &[(i128, i128)]| -> bool {
            let mut env = [0i128; 5];
            for x in 1..=(max_deg as i128 + 1) {
                env[0] = x;
                for (i, &(a, b)) in w.iter().enumerate() {
                    let val = a * x + b;
                    if val < 0 {
                        return false;
                    }
                    env[i + 1] = val;
                }
                match (eval_term_i128(lhs, &env), eval_term_i128(rhs, &env)) {
                    (Some(lv), Some(rv)) if lv == rv => {}
                    _ => return false,
                }
            }
            true
        };

        let found_ge_1 = match num_y {
            1 => PIECEWISE_W.iter().any(|&w1| check_x_ge_1(&[w1])),
            2 => PIECEWISE_W
                .iter()
                .any(|&w1| PIECEWISE_W.iter().any(|&w2| check_x_ge_1(&[w1, w2]))),
            3 => {
                const PW3: &[(i128, i128)] = &[(0, 0), (0, 1), (1, -1), (1, 0)];
                PW3.iter().any(|&w1| {
                    PW3.iter()
                        .any(|&w2| PW3.iter().any(|&w3| check_x_ge_1(&[w1, w2, w3])))
                })
            }
            _ => false,
        };

        if found_ge_1 {
            if !negated {
                return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                    MayoEvidence::UpperBound(BigUint::from(1u32)),
                )));
            }
            // Check if `x = 0` also has a small witness `(y1..yk) ∈ [0..=4]^k`
            let has_zero_witness = match num_y {
                1 => (0..=4i128).any(|y1| {
                    let env = [0, y1, 0, 0, 0];
                    eval_term_i128(lhs, &env) == eval_term_i128(rhs, &env)
                }),
                2 => (0..=4i128).any(|y1| {
                    (0..=4i128).any(|y2| {
                        let env = [0, y1, y2, 0, 0];
                        eval_term_i128(lhs, &env) == eval_term_i128(rhs, &env)
                    })
                }),
                3 => (0..=3i128).any(|y1| {
                    (0..=3i128).any(|y2| {
                        (0..=3i128).any(|y3| {
                            let env = [0, y1, y2, y3, 0];
                            eval_term_i128(lhs, &env) == eval_term_i128(rhs, &env)
                        })
                    })
                }),
                _ => false,
            };
            if has_zero_witness {
                return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
            }
        }
    }

    // 4. For `num_y == 2`: trivariate positivity + `{0, ≥ 1}` splitting (both pos & neg),
    // and small-`x` grid + shifted bivariate positivity witness search for `¬(∃y1 ∃y2. lhs = rhs)`.
    if num_y == 2 {
        if trivar_never_zero(lhs, rhs) {
            return Some(if negated {
                Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
            } else {
                Decision::NotUnique(NotUniqueReason::Unsatisfiable)
            });
        }
        if negated {
            let mut first_w: Option<u128> = None;
            let mut all_below_false = true;
            for x in 0..=8i128 {
                let fixed = [(0u8, x)];
                let is_unsat = SmallBivar::from_2var_term(lhs, 1, 2, &fixed)
                    .and_then(|l| Some((l, SmallBivar::from_2var_term(rhs, 1, 2, &fixed)?)))
                    .and_then(|(l, r)| l.sub(&r))
                    .is_some_and(|d| biv_never_zero(&d, 4));
                if is_unsat {
                    if let Some(k1) = first_w {
                        return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                            k1,
                            x as u128,
                            all_below_false,
                        )));
                    }
                    first_w = Some(x as u128);
                } else if first_w.is_none() {
                    let has_sol = (0..=4i128).any(|y1| {
                        (0..=4i128).any(|y2| {
                            let env = [x, y1, y2, 0, 0];
                            eval_term_i128(lhs, &env) == eval_term_i128(rhs, &env)
                        })
                    });
                    if !has_sol {
                        all_below_false = false;
                    }
                }
            }
        }
    }

    None
}

/// Returns true if `t` contains `Term::Var(v)`.
fn term_has_var(t: &Term, v: u8) -> bool {
    match t {
        Term::Zero => false,
        Term::Var(u) => *u == v,
        Term::Succ(inner) => term_has_var(inner, v),
        Term::Add(a, b) | Term::Mul(a, b) => term_has_var(a, v) || term_has_var(b, v),
    }
}

/// Returns true if `t` is provably `>= 1` for all natural assignments.
fn term_is_pos(t: &Term) -> bool {
    match t {
        Term::Zero | Term::Var(_) => false,
        Term::Succ(_) => true,
        Term::Add(a, b) => term_is_pos(a) || term_is_pos(b),
        Term::Mul(a, b) => term_is_pos(a) && term_is_pos(b),
    }
}

/// Returns true if `t >= var(v)` for all natural assignments to all variables.
fn term_ge_var(t: &Term, v: u8) -> bool {
    match t {
        Term::Zero => false,
        Term::Var(u) => *u == v,
        Term::Succ(inner) => term_ge_var(inner, v),
        Term::Add(a, b) => term_ge_var(a, v) || term_ge_var(b, v),
        Term::Mul(a, b) => {
            (term_ge_var(a, v) && (term_is_pos(b) || term_ge_var(b, v)))
                || (term_ge_var(b, v) && (term_is_pos(a) || term_ge_var(a, v)))
        }
    }
}

/// Small bivariate polynomial in `(x, y1)` of degree <= 4 in each variable.
#[derive(Clone, Default)]
struct SmallBivar {
    c: [[i128; 5]; 5],
}

impl SmallBivar {
    fn from_term(t: &Term, fixed_other: &[(u8, i128)]) -> Option<Self> {
        Self::from_2var_term(t, 0, 1, fixed_other)
    }

    fn from_2var_term(t: &Term, var_u: u8, var_v: u8, fixed_other: &[(u8, i128)]) -> Option<Self> {
        match t {
            Term::Zero => Some(Self::default()),
            Term::Var(v) if *v == var_u => {
                let mut p = Self::default();
                p.c[1][0] = 1;
                Some(p)
            }
            Term::Var(v) if *v == var_v => {
                let mut p = Self::default();
                p.c[0][1] = 1;
                Some(p)
            }
            Term::Var(v) => {
                let val = fixed_other.iter().find(|&&(u, _)| u == *v)?.1;
                let mut p = Self::default();
                p.c[0][0] = val;
                Some(p)
            }
            Term::Succ(inner) => {
                let mut p = Self::from_2var_term(inner, var_u, var_v, fixed_other)?;
                p.c[0][0] = p.c[0][0].checked_add(1)?;
                Some(p)
            }
            Term::Add(a, b) => {
                let pa = Self::from_2var_term(a, var_u, var_v, fixed_other)?;
                let pb = Self::from_2var_term(b, var_u, var_v, fixed_other)?;
                let mut out = Self::default();
                for i in 0..5 {
                    for j in 0..5 {
                        out.c[i][j] = pa.c[i][j].checked_add(pb.c[i][j])?;
                    }
                }
                Some(out)
            }
            Term::Mul(a, b) => {
                let pa = Self::from_2var_term(a, var_u, var_v, fixed_other)?;
                let pb = Self::from_2var_term(b, var_u, var_v, fixed_other)?;
                let mut out = Self::default();
                for i1 in 0..5 {
                    for j1 in 0..5 {
                        if pa.c[i1][j1] == 0 {
                            continue;
                        }
                        for i2 in 0..5 {
                            for j2 in 0..5 {
                                if pb.c[i2][j2] == 0 {
                                    continue;
                                }
                                if i1 + i2 >= 5 || j1 + j2 >= 5 {
                                    return None;
                                }
                                let prod = pa.c[i1][j1].checked_mul(pb.c[i2][j2])?;
                                out.c[i1 + i2][j1 + j2] =
                                    out.c[i1 + i2][j1 + j2].checked_add(prod)?;
                            }
                        }
                    }
                }
                Some(out)
            }
        }
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        let mut out = Self::default();
        for i in 0..5 {
            for j in 0..5 {
                out.c[i][j] = self.c[i][j].checked_sub(other.c[i][j])?;
            }
        }
        Some(out)
    }

    fn neg(&self) -> Option<Self> {
        let mut out = Self::default();
        for i in 0..5 {
            for j in 0..5 {
                out.c[i][j] = self.c[i][j].checked_neg()?;
            }
        }
        Some(out)
    }

    /// Soundly checks `self(u, v) >= 0` for all `(u, v) ∈ N^2`,
    /// absorbing `u^2 - u >= 0` and `v^2 - v >= 0` where valid.
    fn is_nonneg_on_nat(&self) -> bool {
        let mut c = self.c;
        for i in 0..5 {
            if c[i][1] < 0 && c[i][2] >= -c[i][1] {
                c[i][2] += c[i][1];
                c[i][1] = 0;
            }
        }
        for j in 0..5 {
            if c[1][j] < 0 && c[2][j] >= -c[1][j] {
                c[2][j] += c[1][j];
                c[1][j] = 0;
            }
        }
        for i in 0..5 {
            for j in 0..5 {
                if c[i][j] < 0 {
                    return false;
                }
            }
        }
        true
    }

    /// Soundly checks `self(u, v) > 0` for all `(u, v) ∈ N^2`.
    fn is_strictly_pos_on_nat(&self) -> bool {
        self.c[0][0] > 0 && self.is_nonneg_on_nat()
    }

    /// Compute `self(u + du, v + dv)` via exact binomial expansion.
    fn shift(&self, du: i128, dv: i128) -> Option<Self> {
        const BINOM: [[i128; 5]; 5] = [
            [1, 0, 0, 0, 0],
            [1, 1, 0, 0, 0],
            [1, 2, 1, 0, 0],
            [1, 3, 3, 1, 0],
            [1, 4, 6, 4, 1],
        ];
        let mut pu = [1i128; 5];
        let mut pv = [1i128; 5];
        for k in 1..5 {
            pu[k] = pu[k - 1].checked_mul(du)?;
            pv[k] = pv[k - 1].checked_mul(dv)?;
        }
        let mut out = Self::default();
        for i in 0..5 {
            for j in 0..5 {
                let coeff = self.c[i][j];
                if coeff == 0 {
                    continue;
                }
                for a in 0..=i {
                    let fu = coeff.checked_mul(BINOM[i][a])?.checked_mul(pu[i - a])?;
                    for b in 0..=j {
                        let term = fu.checked_mul(BINOM[j][b])?.checked_mul(pv[j - b])?;
                        out.c[a][b] = out.c[a][b].checked_add(term)?;
                    }
                }
            }
        }
        Some(out)
    }

    /// Evaluate `self(u0, v)` as a univariate `Poly` in `v`.
    fn eval_at_u(&self, u0: i128) -> Option<Poly> {
        let mut pu = [1i128; 5];
        for k in 1..5 {
            pu[k] = pu[k - 1].checked_mul(u0)?;
        }
        let mut coeffs = vec![0i128; 5];
        for i in 0..5 {
            for j in 0..5 {
                if self.c[i][j] != 0 {
                    let term = self.c[i][j].checked_mul(pu[i])?;
                    coeffs[j] = coeffs[j].checked_add(term)?;
                }
            }
        }
        let mut p = Poly { coeffs };
        p.trim();
        Some(p)
    }

    /// Evaluate `self(u, v0)` as a univariate `Poly` in `u`.
    fn eval_at_v(&self, v0: i128) -> Option<Poly> {
        let mut pv = [1i128; 5];
        for k in 1..5 {
            pv[k] = pv[k - 1].checked_mul(v0)?;
        }
        let mut coeffs = vec![0i128; 5];
        for i in 0..5 {
            for j in 0..5 {
                if self.c[i][j] != 0 {
                    let term = self.c[i][j].checked_mul(pv[j])?;
                    coeffs[i] = coeffs[i].checked_add(term)?;
                }
            }
        }
        let mut p = Poly { coeffs };
        p.trim();
        Some(p)
    }
}

/// Proves `∀ u, v ∈ N, d(u, v) ≠ 0` by checking direct positivity or splitting
/// `u < bound` / `u >= bound` and `v < bound` / `v >= bound` (grid + shifted positivity).
fn biv_never_zero(d: &SmallBivar, bound: i128) -> bool {
    if d.is_strictly_pos_on_nat() || d.neg().is_some_and(|n| n.is_strictly_pos_on_nat()) {
        return true;
    }
    for b in 1..=bound {
        let Some(shifted) = d.shift(b, b) else {
            continue;
        };
        if !(shifted.is_strictly_pos_on_nat()
            || shifted.neg().is_some_and(|n| n.is_strictly_pos_on_nat()))
        {
            continue;
        }
        let mut ok = true;
        for u0 in 0..b {
            let no_root = d
                .eval_at_u(u0)
                .and_then(|p| p.roots_in_nat())
                .is_some_and(|s| s.is_empty());
            if !no_root {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        for v0 in 0..b {
            let no_root = d
                .eval_at_v(v0)
                .and_then(|p| p.roots_in_nat())
                .is_some_and(|s| s.is_empty());
            if !no_root {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    false
}

/// Small trivariate polynomial in `(x, y1, y2)` of degree <= 3 in each variable.
#[derive(Clone, Default)]
struct SmallTrivar {
    c: [[[i128; 4]; 4]; 4],
}

impl SmallTrivar {
    fn from_term(t: &Term) -> Option<Self> {
        match t {
            Term::Zero => Some(Self::default()),
            Term::Var(0) => {
                let mut p = Self::default();
                p.c[1][0][0] = 1;
                Some(p)
            }
            Term::Var(1) => {
                let mut p = Self::default();
                p.c[0][1][0] = 1;
                Some(p)
            }
            Term::Var(2) => {
                let mut p = Self::default();
                p.c[0][0][1] = 1;
                Some(p)
            }
            Term::Var(_) => None,
            Term::Succ(inner) => {
                let mut p = Self::from_term(inner)?;
                p.c[0][0][0] = p.c[0][0][0].checked_add(1)?;
                Some(p)
            }
            Term::Add(a, b) => {
                let pa = Self::from_term(a)?;
                let pb = Self::from_term(b)?;
                let mut out = Self::default();
                for i in 0..4 {
                    for j in 0..4 {
                        for k in 0..4 {
                            out.c[i][j][k] = pa.c[i][j][k].checked_add(pb.c[i][j][k])?;
                        }
                    }
                }
                Some(out)
            }
            Term::Mul(a, b) => {
                let pa = Self::from_term(a)?;
                let pb = Self::from_term(b)?;
                let mut max_i_a = 0;
                let mut max_j_a = 0;
                let mut max_k_a = 0;
                let mut max_i_b = 0;
                let mut max_j_b = 0;
                let mut max_k_b = 0;
                for i in 0..4 {
                    for j in 0..4 {
                        for k in 0..4 {
                            if pa.c[i][j][k] != 0 {
                                max_i_a = max_i_a.max(i);
                                max_j_a = max_j_a.max(j);
                                max_k_a = max_k_a.max(k);
                            }
                            if pb.c[i][j][k] != 0 {
                                max_i_b = max_i_b.max(i);
                                max_j_b = max_j_b.max(j);
                                max_k_b = max_k_b.max(k);
                            }
                        }
                    }
                }
                if max_i_a + max_i_b >= 4 || max_j_a + max_j_b >= 4 || max_k_a + max_k_b >= 4 {
                    return None;
                }
                let mut out = Self::default();
                for i1 in 0..=max_i_a {
                    for j1 in 0..=max_j_a {
                        for k1 in 0..=max_k_a {
                            let ca = pa.c[i1][j1][k1];
                            if ca == 0 {
                                continue;
                            }
                            for i2 in 0..=max_i_b {
                                for j2 in 0..=max_j_b {
                                    for k2 in 0..=max_k_b {
                                        let cb = pb.c[i2][j2][k2];
                                        if cb == 0 {
                                            continue;
                                        }
                                        let prod = ca.checked_mul(cb)?;
                                        out.c[i1 + i2][j1 + j2][k1 + k2] =
                                            out.c[i1 + i2][j1 + j2][k1 + k2].checked_add(prod)?;
                                    }
                                }
                            }
                        }
                    }
                }
                Some(out)
            }
        }
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        let mut out = Self::default();
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    out.c[i][j][k] = self.c[i][j][k].checked_sub(other.c[i][j][k])?;
                }
            }
        }
        Some(out)
    }

    fn neg(&self) -> Option<Self> {
        let mut out = Self::default();
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    out.c[i][j][k] = self.c[i][j][k].checked_neg()?;
                }
            }
        }
        Some(out)
    }

    fn is_strictly_pos_on_nat(&self) -> bool {
        if self.c[0][0][0] <= 0 {
            return false;
        }
        let mut c = self.c;
        for i in 0..4 {
            for j in 0..4 {
                if c[i][j][1] < 0 && c[i][j][2] >= -c[i][j][1] {
                    c[i][j][2] += c[i][j][1];
                    c[i][j][1] = 0;
                }
            }
        }
        for i in 0..4 {
            for k in 0..4 {
                if c[i][1][k] < 0 && c[i][2][k] >= -c[i][1][k] {
                    c[i][2][k] += c[i][1][k];
                    c[i][1][k] = 0;
                }
            }
        }
        for j in 0..4 {
            for k in 0..4 {
                if c[1][j][k] < 0 && c[2][j][k] >= -c[1][j][k] {
                    c[2][j][k] += c[1][j][k];
                    c[1][j][k] = 0;
                }
            }
        }
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    if c[i][j][k] < 0 {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn shift(&self, dx: i128, dy1: i128, dy2: i128) -> Option<Self> {
        const B: [[i128; 4]; 4] = [[1, 0, 0, 0], [1, 1, 0, 0], [1, 2, 1, 0], [1, 3, 3, 1]];
        let mut px = [1i128; 4];
        let mut py1 = [1i128; 4];
        let mut py2 = [1i128; 4];
        for n in 1..4 {
            px[n] = px[n - 1].checked_mul(dx)?;
            py1[n] = py1[n - 1].checked_mul(dy1)?;
            py2[n] = py2[n - 1].checked_mul(dy2)?;
        }
        let mut out = Self::default();
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    let coeff = self.c[i][j][k];
                    if coeff == 0 {
                        continue;
                    }
                    for a in 0..=i {
                        let fx = coeff.checked_mul(B[i][a])?.checked_mul(px[i - a])?;
                        for b in 0..=j {
                            let fxy = fx.checked_mul(B[j][b])?.checked_mul(py1[j - b])?;
                            for c in 0..=k {
                                let term = fxy.checked_mul(B[k][c])?.checked_mul(py2[k - c])?;
                                out.c[a][b][c] = out.c[a][b][c].checked_add(term)?;
                            }
                        }
                    }
                }
            }
        }
        Some(out)
    }
}

/// Proves `∀ x, y1, y2 ∈ N, lhs(x, y1, y2) ≠ rhs(x, y1, y2)` via trivariate
/// positivity + `(y1, y2) ∈ {0, ≥ 1}` and `x ∈ {0, ≥ 1}` case splitting.
fn trivar_never_zero(lhs: &Term, rhs: &Term) -> bool {
    let (Some(pl), Some(pr)) = (SmallTrivar::from_term(lhs), SmallTrivar::from_term(rhs)) else {
        return false;
    };
    let Some(d) = pl.sub(&pr) else {
        return false;
    };
    let is_strict = |p: &SmallTrivar| {
        p.is_strictly_pos_on_nat() || p.neg().is_some_and(|n| n.is_strictly_pos_on_nat())
    };
    if is_strict(&d) {
        return true;
    }

    let biv_zero_ok = |u: u8, v: u8, zvar: u8| -> bool {
        let fixed = [(zvar, 0i128)];
        SmallBivar::from_2var_term(lhs, u, v, &fixed)
            .and_then(|l| Some((l, SmallBivar::from_2var_term(rhs, u, v, &fixed)?)))
            .and_then(|(l, r)| l.sub(&r))
            .is_some_and(|bd| biv_never_zero(&bd, 3))
    };

    if let Some(d011) = d.shift(0, 1, 1) {
        if is_strict(&d011) && biv_zero_ok(0, 2, 1) && biv_zero_ok(0, 1, 2) {
            return true;
        }
    }

    if let Some(d111) = d.shift(1, 1, 1) {
        if is_strict(&d111)
            && biv_zero_ok(1, 2, 0)
            && biv_zero_ok(0, 2, 1)
            && biv_zero_ok(0, 1, 2)
        {
            return true;
        }
    }

    false
}

/// Checks if `∃y2..yk. lhs = rhs` is provably TRUE for all `(x, y1) ∈ N^2`
/// by eliminating some `yj` (`j >= 2`) linearly with coefficient `±1`.
fn inner_exists_always_solvable(lhs: &Term, rhs: &Term, max_var: u8) -> bool {
    let inner_vars: Vec<u8> = (2..=max_var).collect();
    if inner_vars.is_empty() || inner_vars.len() > 3 {
        return false;
    }

    // Try eliminating each `yj` while setting the other inner vars to `0` or `1`
    for &target in &inner_vars {
        let others: Vec<u8> = inner_vars.iter().copied().filter(|&v| v != target).collect();
        let num_assigns = 1usize << others.len();
        for mask in 0..num_assigns {
            let mut fixed: Vec<(u8, i128)> = others
                .iter()
                .enumerate()
                .map(|(idx, &v)| (v, ((mask >> idx) & 1) as i128))
                .collect();

            // Evaluate F = lhs - rhs at target = 0, 1, 2
            fixed.push((target, 0));
            let Some(l0) = SmallBivar::from_term(lhs, &fixed) else {
                continue;
            };
            let Some(r0) = SmallBivar::from_term(rhs, &fixed) else {
                continue;
            };
            let Some(f0) = l0.sub(&r0) else {
                continue;
            };

            fixed.last_mut().unwrap().1 = 1;
            let Some(l1) = SmallBivar::from_term(lhs, &fixed) else {
                continue;
            };
            let Some(r1) = SmallBivar::from_term(rhs, &fixed) else {
                continue;
            };
            let Some(f1) = l1.sub(&r1) else {
                continue;
            };

            fixed.last_mut().unwrap().1 = 2;
            let Some(l2) = SmallBivar::from_term(lhs, &fixed) else {
                continue;
            };
            let Some(r2) = SmallBivar::from_term(rhs, &fixed) else {
                continue;
            };
            let Some(f2) = l2.sub(&r2) else {
                continue;
            };

            // Check linearity in target: f2 - 2*f1 + f0 == 0 and f1 - f0 == ±1
            let Some(slope) = f1.sub(&f0) else {
                continue;
            };
            let Some(slope2) = f2.sub(&f1) else {
                continue;
            };
            if slope.c != slope2.c {
                continue;
            }
            // Check slope is constant ±1
            let is_const = (0..5)
                .all(|i| (0..5).all(|j| (i == 0 && j == 0) || slope.c[i][j] == 0));
            if !is_const {
                continue;
            }
            let s = slope.c[0][0];
            if s == 1 {
                if let Some(sol) = f0.neg() {
                    if sol.is_nonneg_on_nat() {
                        return true;
                    }
                }
            } else if s == -1 && f0.is_nonneg_on_nat() {
                return true;
            }
        }
    }
    false
}

/// Evaluate a ground `Term` (no variables) to `u128`, returning `None` if it
/// contains any variable or overflows.
fn eval_const_term(t: &Term) -> Option<u128> {
    match t {
        Term::Zero => Some(0),
        Term::Var(_) => None,
        Term::Succ(inner) => eval_const_term(inner)?.checked_add(1),
        Term::Add(a, b) => eval_const_term(a)?.checked_add(eval_const_term(b)?),
        Term::Mul(a, b) => eval_const_term(a)?.checked_mul(eval_const_term(b)?),
    }
}

/// If `t` is of the form `c * Var(target) + rest` where `c` is a non-negative
/// integer constant and `rest` does not mention `target`, return `Some(c)`.
fn extract_linear_const_coeff(t: &Term, target: u8) -> Option<u128> {
    match t {
        Term::Zero => Some(0),
        Term::Var(v) => Some(if *v == target { 1 } else { 0 }),
        Term::Succ(inner) => extract_linear_const_coeff(inner, target),
        Term::Add(a, b) => {
            extract_linear_const_coeff(a, target)?
                .checked_add(extract_linear_const_coeff(b, target)?)
        }
        Term::Mul(a, b) => {
            let a_has = term_has_var(a, target);
            let b_has = term_has_var(b, target);
            if !a_has && !b_has {
                Some(0)
            } else if !a_has {
                eval_const_term(a)?.checked_mul(extract_linear_const_coeff(b, target)?)
            } else if !b_has {
                eval_const_term(b)?.checked_mul(extract_linear_const_coeff(a, target)?)
            } else {
                None
            }
        }
    }
}

/// Check if `∃y2..yk. lhs = rhs` is identically solvable via two distinct inner
/// variables `y_a, y_b ∈ 2..=max_var` appearing as `c * y_a + A = y_b + B`
/// (with `c >= 1`, `A` independent of `y_a, y_b`, and `B` independent of `y_a, y_b`).
/// Witness: `y_a = B`, `y_b = (c - 1) * B + A` (and any other inner vars `= 0`).
fn inner_exists_linear_difference_solvable(lhs: &Term, rhs: &Term, max_var: u8) -> bool {
    if max_var < 3 {
        return false;
    }
    for v_a in 2..=max_var {
        for v_b in 2..=max_var {
            if v_a == v_b {
                continue;
            }
            if !term_has_var(lhs, v_b) && !term_has_var(rhs, v_a) {
                if let (Some(c_a), Some(c_b)) = (
                    extract_linear_const_coeff(lhs, v_a),
                    extract_linear_const_coeff(rhs, v_b),
                ) {
                    if (c_a >= 1 && c_b == 1) || (c_a == 1 && c_b >= 1) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Pure-Rust deciders for alternating-quantifier patterns (Rules 1, 2, 3):
/// - `(¬)∃y1. ¬(∃y2..yk. P = Q)`
/// - `(¬)∃y1. ¬(∃y2. ¬(∃y3. P = Q))`
fn decide_alternating_patterns(f: &Formula) -> Option<Decision> {
    let (outer_neg, cur) = match f {
        Formula::Not(inner) => (true, inner.as_ref()),
        other => (false, other),
    };
    let Formula::Exists(after_y1) = cur else {
        return None;
    };
    let Formula::Not(after_not) = after_y1.as_ref() else {
        return None;
    };

    // Case A: `(¬)∃y1. ¬(∃y2..yk. P = Q)` (Rules 1 & 2)
    let mut inner_cur = after_not.as_ref();
    let mut max_var = 1u8;
    while let Formula::Exists(body) = inner_cur {
        max_var += 1;
        inner_cur = body.as_ref();
    }
    if max_var >= 2 {
        if let Formula::Eq(lhs, rhs) = inner_cur {
            // Rule 1: Inner `∃y2..yk. P = Q` is always solvable for all (x, y1) ∈ N^2
            if inner_exists_linear_difference_solvable(lhs, rhs, max_var)
                || inner_exists_always_solvable(lhs, rhs, max_var)
            {
                return Some(if outer_neg {
                    Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
                } else {
                    Decision::NotUnique(NotUniqueReason::Unsatisfiable)
                });
            }

            // Rule 2: Overshoot witness for y1: one side depends only on x,
            // the other side is >= y1 for all x, y2..yk >= 0.
            let lhs_only_x = (1..=max_var).all(|v| !term_has_var(lhs, v));
            let rhs_only_x = (1..=max_var).all(|v| !term_has_var(rhs, v));
            if (lhs_only_x && term_ge_var(rhs, 1)) || (rhs_only_x && term_ge_var(lhs, 1)) {
                return Some(if outer_neg {
                    Decision::NotUnique(NotUniqueReason::Unsatisfiable)
                } else {
                    Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
                });
            }

            // Rule 2b: `∀y1. ∃y2. lhs = rhs` (i.e. `outer_neg == true && max_var == 2`)
            if outer_neg && max_var == 2 {
                if let Some(dec) = decide_forall_y1_exists_y2(lhs, rhs) {
                    return Some(dec);
                }
            }

            // Rule 2c: `∃y1. ¬(∃y2. ∃y3. lhs = rhs)` small-x witness search via grid + shifted positivity
            if !outer_neg && max_var == 3 {
                let mut first_w: Option<u128> = None;
                for x in 0..=4i128 {
                    let has_y1 = (0..=4i128).any(|y1| {
                        let fixed = [(0u8, x), (1u8, y1)];
                        SmallBivar::from_2var_term(lhs, 2, 3, &fixed)
                            .and_then(|l| Some((l, SmallBivar::from_2var_term(rhs, 2, 3, &fixed)?)))
                            .and_then(|(l, r)| l.sub(&r))
                            .is_some_and(|d| biv_never_zero(&d, 3))
                    });
                    if has_y1 {
                        if let Some(k1) = first_w {
                            return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                                k1,
                                x as u128,
                                false,
                            )));
                        }
                        first_w = Some(x as u128);
                    }
                }
            }
        }
    }

    // Case B: `(¬)∃y1. ¬(∃y2. ¬(body))`
    if let Formula::Exists(after_y2) = after_not.as_ref() {
        if let Formula::Not(after_not2) = after_y2.as_ref() {
            // Subcase B1: `∃y1. ∀y2. lhs = rhs` — check necessary conjunction `y2 ∈ {0, 1, 2}`
            if !outer_neg {
                if let Formula::Eq(lhs, rhs) = after_not2.as_ref() {
                    let eq0 = Formula::eq(
                        replace_var_in_term(lhs, 2, &Term::zero()),
                        replace_var_in_term(rhs, 2, &Term::zero()),
                    );
                    let eq1 = Formula::eq(
                        replace_var_in_term(lhs, 2, &Term::numeral(1)),
                        replace_var_in_term(rhs, 2, &Term::numeral(1)),
                    );
                    let eq2 = Formula::eq(
                        replace_var_in_term(lhs, 2, &Term::numeral(2)),
                        replace_var_in_term(rhs, 2, &Term::numeral(2)),
                    );
                    let nec = simplify(
                        &Formula::exists(Formula::and(eq0, Formula::and(eq1, eq2))),
                        0,
                    );
                    if is_contradiction(&nec) {
                        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                    }
                }
            }

            // Subcase B2: `(¬)∃y1. ¬(∃y2. ¬(∃y3. P = Q))` (Rule 3: counterexample y2 = LHS + 1)
            if let Formula::Exists(after_y3) = after_not2.as_ref() {
                if let Formula::Eq(lhs, rhs) = after_y3.as_ref() {
                    let lhs_no_y23 = !term_has_var(lhs, 2) && !term_has_var(lhs, 3);
                    let rhs_no_y23 = !term_has_var(rhs, 2) && !term_has_var(rhs, 3);
                    if (lhs_no_y23 && term_ge_var(rhs, 2)) || (rhs_no_y23 && term_ge_var(lhs, 2)) {
                        return Some(if outer_neg {
                            Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                                MayoEvidence::Eliminated,
                            ))
                        } else {
                            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
                        });
                    }
                }
            }
        }
    }

    None
}

/// Sound check that a univariate polynomial `p(y) >= 0` for all `y ∈ N`.
fn poly_is_nonneg_on_nat(p: &Poly) -> bool {
    let mut c = p.coeffs.clone();
    if c.len() >= 3 && c[1] < 0 && c[2] >= -c[1] {
        c[2] += c[1];
        c[1] = 0;
    }
    c.iter().all(|&v| v >= 0)
}

/// Prove `∀y1 ∈ N. ∃y2 ∈ N. lhs(x0, y1, y2) = rhs(x0, y1, y2)` at a concrete `x0`.
fn forall_y1_exists_y2_holds_at(lhs: &Term, rhs: &Term, x0: i128) -> bool {
    let fixed = [(0u8, x0)];
    let (Some(pl), Some(pr)) = (
        SmallBivar::from_2var_term(lhs, 1, 2, &fixed),
        SmallBivar::from_2var_term(rhs, 1, 2, &fixed),
    ) else {
        return false;
    };
    let Some(d) = pl.sub(&pr) else {
        return false;
    };

    // 1. Check linear in y2: `d(y1, y2) = c0(y1) + c1(y1) * y2` with constant `c1 != 0`.
    let linear_in_y2 = (0..5).all(|i| (2..5).all(|j| d.c[i][j] == 0));
    let const_y2_coeff = (1..5).all(|i| d.c[i][1] == 0);
    if linear_in_y2 && const_y2_coeff && d.c[0][1] != 0 {
        let a = d.c[0][1];
        let (den, sign) = if a > 0 { (a, -1i128) } else { (-a, 1i128) };
        let mut num_coeffs = Vec::with_capacity(5);
        for i in 0..5 {
            let Some(v) = d.c[i][0].checked_mul(sign) else {
                return false;
            };
            num_coeffs.push(v);
        }
        let mut num = Poly { coeffs: num_coeffs };
        num.trim();
        if poly_is_nonneg_on_nat(&num) {
            if den == 1 {
                return true;
            }
            if den <= 16 && (0..den).all(|r| num.eval(r as u128).is_some_and(|v| v % den == 0)) {
                return true;
            }
        }
    }

    // 2. Parametric witness `y2 = a * y1 + b` for small `a, b ∈ 0..=3`.
    let deg = term_degree(lhs).max(term_degree(rhs));
    if deg <= 6 {
        for a in 0..=3i128 {
            for b in 0..=3i128 {
                let mut ok = true;
                for y1 in 0..=(deg as i128) {
                    let env = [x0, y1, a * y1 + b, 0, 0];
                    match (eval_term_i128(lhs, &env), eval_term_i128(rhs, &env)) {
                        (Some(lv), Some(rv)) if lv == rv => {}
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    return true;
                }
            }
        }
    }

    false
}

/// Prove `¬(∀y1 ∈ N. ∃y2 ∈ N. lhs(x0, y1, y2) = rhs(x0, y1, y2))` at concrete `x0`
/// by finding a small `y1 ∈ 0..=8` where the univariate equation in `y2` has no root in `N`.
fn forall_y1_exists_y2_fails_at(lhs: &Term, rhs: &Term, x0: i128) -> bool {
    let fixed = [(0u8, x0)];
    let (Some(pl), Some(pr)) = (
        SmallBivar::from_2var_term(lhs, 1, 2, &fixed),
        SmallBivar::from_2var_term(rhs, 1, 2, &fixed),
    ) else {
        return false;
    };
    let Some(d) = pl.sub(&pr) else {
        return false;
    };
    (0..=8i128).any(|y1| {
        d.eval_at_u(y1)
            .and_then(|p| p.roots_in_nat())
            .is_some_and(|s| s.is_empty())
    })
}

/// Decider for `∀y1. ∃y2. lhs(x, y1, y2) = rhs(x, y1, y2)`:
/// 1. Refutation via parametric `y1 := r(x)` + `y1 = 0, 1, 2, 3` candidate intersection.
/// 2. Concrete small-`x` witness proving (`forall_y1_exists_y2_holds_at`).
fn decide_forall_y1_exists_y2(lhs: &Term, rhs: &Term) -> Option<Decision> {
    let samples = [
        Term::zero(),
        Term::numeral(1),
        Term::numeral(2),
        Term::numeral(3),
        Term::var(0),
        Term::succ(Term::var(0)),
    ];
    let mut candidate_set = SolutionSet::all();

    for r in &samples {
        let sl = lhs.substitute_and_eliminate(1, r);
        let sr = rhs.substitute_and_eliminate(1, r);
        let eq_s = simplify(&Formula::exists(Formula::eq(sl.clone(), sr.clone())), 0);
        if is_contradiction(&eq_s) {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
        if eq_s.is_quantifier_free() {
            if let Some(s) = solve_qf(&eq_s, 0, &[]) {
                candidate_set = candidate_set.intersect(s);
                if candidate_set.is_empty() {
                    return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                }
            }
        } else if let Formula::Exists(eb) = &eq_s {
            if let Formula::Eq(el, er) = eb.as_ref() {
                if let Some(s) = solve_exists_linear_in_y_set(el, er) {
                    candidate_set = candidate_set.intersect(s);
                    if candidate_set.is_empty() {
                        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                    }
                } else if has_modular_obstruction_2var(el, er) {
                    return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                } else if let Some(d) = SmallBivar::from_2var_term(el, 0, 1, &[])
                    .and_then(|l| Some((l, SmallBivar::from_2var_term(er, 0, 1, &[])?)))
                    .and_then(|(l, r)| l.sub(&r))
                {
                    if biv_never_zero(&d, 3) {
                        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                    }
                }
            }
        }
    }

    if let SolutionSet::Finite(cands) = candidate_set {
        let mut trues = Vec::new();
        let mut has_unknown = false;
        for k in cands {
            let Ok(ki) = i128::try_from(k) else {
                has_unknown = true;
                continue;
            };
            if forall_y1_exists_y2_holds_at(lhs, rhs, ki) {
                trues.push(k);
                if trues.len() >= 2 {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        trues[0],
                        trues[1],
                        !has_unknown,
                    )));
                }
            } else if !forall_y1_exists_y2_fails_at(lhs, rhs, ki) {
                has_unknown = true;
            }
        }
        if !has_unknown {
            return Some(match trues.len() {
                0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                1 => Decision::Unique(BigUint::from(trues[0])),
                _ => unreachable!(),
            });
        }
    }

    let mut first_w: Option<u128> = None;
    let mut all_below_false = true;
    for x in 0..=16i128 {
        if forall_y1_exists_y2_holds_at(lhs, rhs, x) {
            if let Some(k1) = first_w {
                return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                    k1,
                    x as u128,
                    all_below_false,
                )));
            }
            first_w = Some(x as u128);
        } else if first_w.is_none() && !forall_y1_exists_y2_fails_at(lhs, rhs, x) {
            all_below_false = false;
        }
    }

    None
}

/// General existential instantiation decider:
/// For `∃y1. φ(x, y1)` or `¬(∃y1. φ(x, y1))`, instantiate `y1` with simple terms
/// `t ∈ {0, 1, x, S(x)}` via `substitute_and_eliminate`, simplify, and run the
/// fast pure-Rust decider on the resulting (strictly simpler) formula.
fn decide_by_instantiation(f: &Formula, config: &DeciderConfig) -> Option<Decision> {
    use std::cell::Cell;
    thread_local! {
        static IN_INSTANTIATE: Cell<bool> = const { Cell::new(false) };
    }
    if IN_INSTANTIATE.with(|c| c.get()) {
        return None;
    }

    let (negated, body) = match f {
        Formula::Exists(body) => (false, body.as_ref()),
        Formula::Not(inner) => match inner.as_ref() {
            Formula::Exists(body) => (true, body.as_ref()),
            _ => return None,
        },
        _ => return None,
    };

    let mut fast_cfg = config.clone();
    fast_cfg.use_z3 = false;
    fast_cfg.use_vampire = false;
    fast_cfg.use_sage = false;
    fast_cfg.profile = false;
    fast_cfg.witness_limit = fast_cfg.witness_limit.min(16);

    let witnesses = [
        Term::zero(),
        Term::numeral(1),
        Term::var(0),
        Term::succ(Term::var(0)),
    ];

    IN_INSTANTIATE.with(|c| c.set(true));
    let mut result = None;
    let mut first_unique: Option<u128> = None;

    for w in &witnesses {
        let inst = body.substitute_and_eliminate(1, w);
        if !negated {
            // Every x satisfying `inst` also satisfies `∃y1. body`.
            match decide(&inst, &fast_cfg) {
                Decision::NotUnique(NotUniqueReason::InfinitelyMany(ev)) => {
                    let propagated = match ev {
                        MayoEvidence::Eliminated => MayoEvidence::Eliminated,
                        MayoEvidence::ExactMin(k) | MayoEvidence::UpperBound(k) => {
                            MayoEvidence::UpperBound(k)
                        }
                        MayoEvidence::Unknown => MayoEvidence::Unknown,
                    };
                    result = Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                        propagated,
                    )));
                    break;
                }
                Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, _)) => {
                    result = Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        k1, k2, false,
                    )));
                    break;
                }
                Decision::Unique(k) => {
                    if let Ok(ku) = u128::try_from(&k) {
                        match first_unique {
                            Some(k1) if k1 != ku => {
                                result = Some(Decision::NotUnique(
                                    NotUniqueReason::MultipleSolutions(k1, ku, false),
                                ));
                                break;
                            }
                            None => first_unique = Some(ku),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        } else {
            // If `¬inst` is Unsatisfiable, then `inst` holds for ALL x ∈ N,
            // so `¬(∃y1. body)` is Unsatisfiable.
            let neg_inst = Formula::not(inst);
            if matches!(
                decide(&neg_inst, &fast_cfg),
                Decision::NotUnique(NotUniqueReason::Unsatisfiable)
            ) {
                result = Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                break;
            }
        }
    }

    IN_INSTANTIATE.with(|c| c.set(false));
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enumerate::{collect_formulas, EnumConfig};

    #[test]
    fn qf_polynomial_equations() {
        let cfg = DeciderConfig::default();

        // x + x = S(S(0)) -> Unique(1)
        let f1 = Formula::eq(Term::add(Term::var(0), Term::var(0)), Term::numeral(2));
        assert_eq!(decide(&f1, &cfg), Decision::Unique(BigUint::from(1u32)));

        // x * x = x -> MultipleSolutions(0, 1, true)
        let f2 = Formula::eq(Term::mul(Term::var(0), Term::var(0)), Term::var(0));
        assert_eq!(
            decide(&f2, &cfg),
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(0, 1, true))
        );

        // x * x = S^4(0) -> Unique(2)
        let f3 = Formula::eq(Term::mul(Term::var(0), Term::var(0)), Term::numeral(4));
        assert_eq!(decide(&f3, &cfg), Decision::Unique(BigUint::from(2u32)));

        // S(x) = 0 -> Unsatisfiable
        let f4 = Formula::eq(Term::succ(Term::var(0)), Term::zero());
        assert_eq!(
            decide(&f4, &cfg),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );

        // x + x = S(0) -> Unsatisfiable
        let f5 = Formula::eq(Term::add(Term::var(0), Term::var(0)), Term::numeral(1));
        assert_eq!(
            decide(&f5, &cfg),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );

        // x + 0 = x -> InfinitelyMany(Eliminated)
        let f6 = Formula::eq(Term::add(Term::var(0), Term::zero()), Term::var(0));
        assert_eq!(
            decide(&f6, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
        );
    }

    #[test]
    fn quantified_formulas() {
        let cfg = DeciderConfig::default();

        // ∃y1. (y1 = S(S(0)) ∧ x = y1 * y1) -> Unique(4)
        let f1 = Formula::exists(Formula::and(
            Formula::eq(Term::var(1), Term::numeral(2)),
            Formula::eq(Term::var(0), Term::mul(Term::var(1), Term::var(1))),
        ));
        assert_eq!(decide(&f1, &cfg), Decision::Unique(BigUint::from(4u32)));

        // ∃y1. (x = y1 + y1) -> InfinitelyMany (all even numbers, min = 0)
        let f2 = Formula::exists(Formula::eq(
            Term::var(0),
            Term::add(Term::var(1), Term::var(1)),
        ));
        assert!(matches!(
            decide(&f2, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(_))
        ));

        // ∃y1. (S(y1) = 0 ∧ x = y1) -> Unsatisfiable
        let f3 = Formula::exists(Formula::and(
            Formula::eq(Term::succ(Term::var(1)), Term::zero()),
            Formula::eq(Term::var(0), Term::var(1)),
        ));
        assert_eq!(
            decide(&f3, &cfg),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );

        // x * x = x ∧ ∃y1. (x = S(y1)) -> Unique(1)
        let f4 = Formula::and(
            Formula::eq(Term::mul(Term::var(0), Term::var(0)), Term::var(0)),
            Formula::exists(Formula::eq(Term::var(0), Term::succ(Term::var(1)))),
        );
        assert_eq!(decide(&f4, &cfg), Decision::Unique(BigUint::from(1u32)));

        // ∃y1. (y1 * y1 = S^4(0) ∧ x = S(y1)) -> Unique(3)
        let f5 = Formula::exists(Formula::and(
            Formula::eq(Term::mul(Term::var(1), Term::var(1)), Term::numeral(4)),
            Formula::eq(Term::var(0), Term::succ(Term::var(1))),
        ));
        assert_eq!(decide(&f5, &cfg), Decision::Unique(BigUint::from(3u32)));

        // Let's also test the two former size-9 Z3 holdouts directly:
        // 1. ¬(∃y1. x + y1 = x * x) -> Unsatisfiable
        let h1 = Formula::not(Formula::exists(Formula::eq(
            Term::add(Term::var(0), Term::var(1)),
            Term::mul(Term::var(0), Term::var(0)),
        )));
        assert_eq!(
            decide(&h1, &cfg),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );

        // 2. ¬(∃y1. ¬(∃y2. y1 = x * y2)) -> Unique(1)
        let h2 = Formula::not(Formula::exists(Formula::not(Formula::exists(Formula::eq(
            Term::var(1),
            Term::mul(Term::var(0), Term::var(2)),
        )))));
        assert_eq!(decide(&h2, &cfg), Decision::Unique(BigUint::from(1u32)));
    }

    #[test]
    fn linear_in_x_diophantine_champions() {
        let cfg = DeciderConfig::default();
        let x = Term::var(0);
        let y = Term::var(1);

        // Size 13: ∃y1. x * SSy1 = S(y1 * (y1 * y1)) -> Unique(18)
        let f13 = Formula::exists(Formula::eq(
            Term::mul(x.clone(), Term::succ(Term::succ(y.clone()))),
            Term::succ(Term::mul(y.clone(), Term::mul(y.clone(), y.clone()))),
        ));
        assert_eq!(f13.size(), 13);
        assert_eq!(decide(&f13, &cfg), Decision::Unique(BigUint::from(18u32)));

        // Size 14: ∃y1. S(x * SSy1) = y1 * S(y1 * y1) -> Unique(67)
        let f14 = Formula::exists(Formula::eq(
            Term::succ(Term::mul(x.clone(), Term::succ(Term::succ(y.clone())))),
            Term::mul(y.clone(), Term::succ(Term::mul(y.clone(), y.clone()))),
        ));
        assert_eq!(f14.size(), 14);
        assert_eq!(decide(&f14, &cfg), Decision::Unique(BigUint::from(67u32)));

        // Size 15: ∃y1. y1 * S(y1 * y1) = S(x * SSSy1) -> Unique(709)
        let f15 = Formula::exists(Formula::eq(
            Term::mul(y.clone(), Term::succ(Term::mul(y.clone(), y.clone()))),
            Term::succ(Term::mul(
                x.clone(),
                Term::succ(Term::succ(Term::succ(y.clone()))),
            )),
        ));
        assert_eq!(f15.size(), 15);
        assert_eq!(decide(&f15, &cfg), Decision::Unique(BigUint::from(709u32)));

        // Size 17 Mersenne p=5: ∃y1. x * SSy1 = S(y1^5) -> Unique(661650)
        let y5 = Term::mul(
            y.clone(),
            Term::mul(
                y.clone(),
                Term::mul(y.clone(), Term::mul(y.clone(), y.clone())),
            ),
        );
        let f17 = Formula::exists(Formula::eq(
            Term::mul(x.clone(), Term::succ(Term::succ(y.clone()))),
            Term::succ(y5),
        ));
        assert_eq!(f17.size(), 17);
        assert_eq!(
            decide(&f17, &cfg),
            Decision::Unique(BigUint::from(661_650u32))
        );

        // Nonlinear denominator: ∃y1. x * S(y1 * y1) = S(y1 * (y1 * y1)) -> Unique(1)
        let f_quad_den = Formula::exists(Formula::eq(
            Term::mul(x.clone(), Term::succ(Term::mul(y.clone(), y.clone()))),
            Term::succ(Term::mul(y.clone(), Term::mul(y.clone(), y.clone()))),
        ));
        assert_eq!(
            decide(&f_quad_den, &cfg),
            Decision::Unique(BigUint::from(1u32))
        );
    }

    #[test]
    fn soundness_crosscheck_small_sizes() {
        let mut cfg = DeciderConfig::default();
        cfg.prune_dominated = false;
        for s in 3..=6 {
            for f in collect_formulas(s, EnumConfig::default()) {
                match decide(&f, &cfg) {
                    Decision::Pruned => panic!("unexpected Pruned with prune_dominated=false for {}", f),
                    Decision::Unique(k_big) => {
                        let k = u128::try_from(k_big).unwrap();
                        let mut env = vec![k];
                        assert_eq!(
                            eval_formula(&f, &mut env, 16),
                            TriBool::True,
                            "Unique({}) failed eval for {}",
                            k,
                            f
                        );
                        for other in 0..=10u128 {
                            if other == k {
                                continue;
                            }
                            env[0] = other;
                            assert_ne!(
                                eval_formula(&f, &mut env, 16),
                                TriBool::True,
                                "Unique({}) also true at {} for {}",
                                k,
                                other,
                                f
                            );
                        }
                    }
                    Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, exact_min)) => {
                        assert_ne!(k1, k2);
                        let mut env = vec![k1];
                        assert_eq!(eval_formula(&f, &mut env, 16), TriBool::True);
                        env[0] = k2;
                        assert_eq!(eval_formula(&f, &mut env, 16), TriBool::True);
                        if exact_min {
                            let m = k1.min(k2);
                            for smaller in 0..m {
                                env[0] = smaller;
                                assert_ne!(
                                    eval_formula(&f, &mut env, 16),
                                    TriBool::True,
                                    "exact_min={} but {} also satisfies {}",
                                    m,
                                    smaller,
                                    f
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    #[test]
    fn mayo_evidence_cases() {
        let cfg = DeciderConfig::default();

        // Cofinite: ¬(x = 0) ∧ ¬(x = 1) -> InfinitelyMany(ExactMin(2))
        let f_cofinite = Formula::and(
            Formula::not(Formula::eq(Term::var(0), Term::zero())),
            Formula::not(Formula::eq(Term::var(0), Term::numeral(1))),
        );
        assert_eq!(
            decide(&f_cofinite, &cfg).mayo_evidence(),
            MayoEvidence::ExactMin(BigUint::from(2u32))
        );

        // Existential linear in x: ∃y1. x = y1 + 3 -> ExactMin(3)
        let f_ge3 = Formula::exists(Formula::eq(
            Term::var(0),
            Term::add(Term::var(1), Term::numeral(3)),
        ));
        assert_eq!(
            decide(&f_ge3, &cfg).mayo_evidence(),
            MayoEvidence::ExactMin(BigUint::from(3u32))
        );

        // Existential linear in x: ∃y1. SSx = y1 * y1 * y1 * y1 -> ExactMin(14)
        let y = Term::var(1);
        let y4 = Term::mul(y.clone(), Term::mul(y.clone(), Term::mul(y.clone(), y)));
        let f_y4_minus_2 = Formula::exists(Formula::eq(
            Term::succ(Term::succ(Term::var(0))),
            y4,
        ));
        assert_eq!(
            decide(&f_y4_minus_2, &cfg).mayo_evidence(),
            MayoEvidence::ExactMin(BigUint::from(14u32))
        );

        // Tautology: x = x -> Eliminated
        let f_taut = Formula::eq(Term::var(0), Term::var(0));
        assert_eq!(
            decide(&f_taut, &cfg).mayo_evidence(),
            MayoEvidence::Eliminated
        );

        // Exact finite multiple solutions: x * x = x -> ExactMin(0)
        let f_mult = Formula::eq(Term::mul(Term::var(0), Term::var(0)), Term::var(0));
        assert_eq!(
            decide(&f_mult, &cfg).mayo_evidence(),
            MayoEvidence::ExactMin(BigUint::from(0u32))
        );

        // Unsatisfiable: S(x) = 0 -> Eliminated
        let f_unsat = Formula::eq(Term::succ(Term::var(0)), Term::zero());
        assert_eq!(
            decide(&f_unsat, &cfg).mayo_evidence(),
            MayoEvidence::Eliminated
        );
    }
}

#[cfg(test)]
mod forced_tests {
    use super::*;

    fn x() -> Term {
        Term::var(0)
    }
    fn y(i: u8) -> Term {
        Term::var(i)
    }
    fn ex(n: usize, mut f: Formula) -> Formula {
        for _ in 0..n {
            f = Formula::exists(f);
        }
        f
    }
    fn s(t: Term) -> Term {
        Term::succ(t)
    }

    #[test]
    fn pruned_positive_x_numeral() {
        let cfg = DeciderConfig::default();
        let mut exact_cfg = DeciderConfig::default();
        exact_cfg.prune_dominated = false;

        // 0 = x ∧ ∃y1 ∃y2. 0 = Sy1 * Sy2
        let f = Formula::and(
            Formula::eq(Term::zero(), x()),
            ex(2, Formula::eq(Term::zero(), Term::mul(s(y(1)), s(y(2))))),
        );
        assert_eq!(decide(&f, &cfg), Decision::Pruned);
        assert_eq!(
            decide(&f, &exact_cfg),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );

        // ∃y1. ¬∃y2. ¬(y1 = y2 ∧ x = S0)
        let f = ex(
            1,
            Formula::not(Formula::exists(Formula::not(Formula::and(
                Formula::eq(y(1), y(2)),
                Formula::eq(x(), s(Term::zero())),
            )))),
        );
        assert_eq!(decide(&f, &cfg), Decision::Pruned);

        // `∃y1. (x = S0 ∧ y1 = y1)` is pruned when prune_dominated=true, but Unique(1) when false.
        let f_uniq = ex(
            1,
            Formula::and(Formula::eq(x(), s(Term::zero())), Formula::eq(y(1), y(1))),
        );
        assert_eq!(decide(&f_uniq, &cfg), Decision::Pruned);
        assert_eq!(decide(&f_uniq, &exact_cfg), Decision::Unique(BigUint::from(1u32)));

        // Negative occurrence is not pruned; whole-formula atom decided exactly.
        assert!(!has_positive_x_numeral(&Formula::not(Formula::eq(
            x(),
            Term::zero()
        ))));
        assert_eq!(
            decide(&Formula::eq(x(), Term::numeral(3)), &cfg),
            Decision::Unique(BigUint::from(3u32))
        );
    }

    #[test]
    fn forced_zero_one_and_small_const() {
        let cfg = DeciderConfig::default();
        let unsat = Decision::NotUnique(NotUniqueReason::Unsatisfiable);

        // ∃y1. (0 = x + y1 ∧ ¬(x = x * y1)) -> Unsat (via simplify_eq 0 = a + b)
        let f = ex(
            1,
            Formula::and(
                Formula::eq(Term::zero(), Term::add(x(), y(1))),
                Formula::not(Formula::eq(x(), Term::mul(x(), y(1)))),
            ),
        );
        assert_eq!(decide(&f, &cfg), unsat);

        // ∃y1. (0 = x * y1 ∧ Sx = y1 + y1) -> Unsat (via Stage 3.6 branch split)
        let f = ex(
            1,
            Formula::and(
                Formula::eq(Term::zero(), Term::mul(x(), y(1))),
                Formula::eq(s(x()), Term::add(y(1), y(1))),
            ),
        );
        assert_eq!(decide(&f, &cfg), unsat);

        // ∃y1 ∃y2. S0 = x * Sy1 * SSy2 -> Unsat (via simplify_eq S0 = prod)
        let f = ex(
            2,
            Formula::eq(
                s(Term::zero()),
                Term::mul(x(), Term::mul(s(y(1)), s(s(y(2))))),
            ),
        );
        assert_eq!(decide(&f, &cfg), unsat);

        // ¬(∃y1 ∃y2 ∃y3. 0 = y1 + Sy2 * (x + y3)) -> ¬(0 = x) -> InfinitelyMany(ExactMin(1))
        let f = Formula::not(ex(
            3,
            Formula::eq(
                Term::zero(),
                Term::add(y(1), Term::mul(s(y(2)), Term::add(x(), y(3)))),
            ),
        ));
        assert_eq!(
            decide(&f, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::ExactMin(
                BigUint::from(1u32)
            )))
        );

        // ¬(∃y1 ∃y2 ∃y3. S0 = (x + y1) * (y2 + y3)) -> ¬(x = 0 ∨ x = 1) -> InfinitelyMany(ExactMin(2))
        let f = Formula::not(ex(
            3,
            Formula::eq(
                s(Term::zero()),
                Term::mul(Term::add(x(), y(1)), Term::add(y(2), y(3))),
            ),
        ));
        assert_eq!(
            decide(&f, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::ExactMin(
                BigUint::from(2u32)
            )))
        );

        // ¬(∃y1 ∃y2. SSS0 = y1 * S(x + y2)) -> ¬(x ∈ {0, 1, 2}) -> InfinitelyMany(ExactMin(3))
        let f = Formula::not(ex(
            2,
            Formula::eq(
                Term::numeral(3),
                Term::mul(y(1), s(Term::add(x(), y(2)))),
            ),
        ));
        assert_eq!(
            decide(&f, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::ExactMin(
                BigUint::from(3u32)
            )))
        );

        // Multi-branch union: ∃y1. (0 = x * y1 ∧ (x = y1 + y1)) -> x = 0 (both branches agree!)
        let f = ex(
            1,
            Formula::and(
                Formula::eq(Term::zero(), Term::mul(x(), y(1))),
                Formula::eq(x(), Term::add(y(1), y(1))),
            ),
        );
        assert_eq!(decide(&f, &cfg), Decision::Unique(BigUint::zero()));

        // Multi-branch union with 2 distinct solutions: ∃y1. (0 = x * y1 ∧ x + y1 = S0) -> {0, 1}
        let f = ex(
            1,
            Formula::and(
                Formula::eq(Term::zero(), Term::mul(x(), y(1))),
                Formula::eq(Term::add(x(), y(1)), s(Term::zero())),
            ),
        );
        assert_eq!(
            decide(&f, &cfg),
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(0, 1, true))
        );
    }

    #[test]
    fn strict_monotonicity_contradictions() {
        let cfg = DeciderConfig::default();
        let unsat = Decision::NotUnique(NotUniqueReason::Unsatisfiable);

        // ∃y1. ∃y2. x = y1 + y1 + Sx * Sy2 -> Unsat (rhs > x)
        let f1 = ex(
            2,
            Formula::eq(
                x(),
                Term::add(y(1), Term::add(y(1), Term::mul(s(x()), s(y(2))))),
            ),
        );
        assert_eq!(decide(&f1, &cfg), unsat);

        // ∃y1. ∃y2. y1 = S(y2 + Sy1 * SSx) -> Unsat (rhs > y1)
        let f2 = ex(
            2,
            Formula::eq(
                y(1),
                s(Term::add(y(2), Term::mul(s(y(1)), s(s(x()))))),
            ),
        );
        assert_eq!(decide(&f2, &cfg), unsat);

        // ∃y1. x = S((x + y1) * (x + y1)) -> Unsat (rhs >= x^2 + 1 > x)
        let f3 = ex(
            1,
            Formula::eq(
                x(),
                s(Term::mul(Term::add(x(), y(1)), Term::add(x(), y(1)))),
            ),
        );
        assert_eq!(decide(&f3, &cfg), unsat);

        // Negated version: ¬(∃y1. ∃y2. x = y1 + Sx * Sy2) -> tautology (InfinitelyMany(Eliminated))
        let f4 = Formula::not(f1);
        assert_eq!(
            decide(&f4, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
        );

        // Negative control: ∃y1. y1 = S(y1 * x) is satisfiable at x = 0, y1 = 1!
        let f_sat = ex(1, Formula::eq(y(1), s(Term::mul(y(1), x()))));
        assert_ne!(decide(&f_sat, &cfg), unsat);
    }

    #[test]
    fn ported_lean_deciders() {
        let cfg = DeciderConfig::default();

        // ∀y1 ∃y2. x * y2 = y1 + y2 + y2 -> (x - 2) * y2 = y1 -> Unique(3)
        let f_uniq3 = Formula::not(Formula::exists(Formula::not(Formula::exists(
            Formula::eq(
                Term::mul(x(), y(2)),
                Term::add(y(1), Term::add(y(2), y(2))),
            ),
        ))));
        assert_eq!(decide(&f_uniq3, &cfg), Decision::Unique(BigUint::from(3u32)));

        // ∀y1 ∃y2. x * Sy1 = SSSSSy2 -> sat = {5, 6, ...} -> MultipleSolutions(5, 6, true)
        let f_ge5 = Formula::not(Formula::exists(Formula::not(Formula::exists(
            Formula::eq(
                Term::mul(x(), s(y(1))),
                s(s(s(s(s(y(2)))))),
            ),
        ))));
        assert_eq!(
            decide(&f_ge5, &cfg),
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(5, 6, true))
        );

        // ∀y1 ∃y2. y2 + y2 = y1 * Sx -> holds for all odd x -> MultipleSolutions(1, 3, true)
        let f_odd = Formula::not(Formula::exists(Formula::not(Formula::exists(
            Formula::eq(
                Term::add(y(2), y(2)),
                Term::mul(y(1), s(x())),
            ),
        ))));
        assert_eq!(
            decide(&f_odd, &cfg),
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(1, 3, true))
        );

        // ∃y1. (¬(0 = y1) ∧ x = y1 * Sx) -> y1 := Sy1 => x = Sy1 * Sx (rhs > x) -> Unsat
        let f_nz = ex(
            1,
            Formula::and(
                Formula::not(Formula::eq(Term::zero(), y(1))),
                Formula::eq(x(), Term::mul(y(1), s(x()))),
            ),
        );
        assert_eq!(
            decide(&f_nz, &cfg),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );
    }
}
