//! Optional Vampire first-order theorem prover backend for deciding holdout formulas.
//!
//! Invokes the `vampire` CLI over stdin/stdout using SMT-LIB2 with non-negativity
//! guards over `Int` to model N = {0, 1, 2, ...}. Because Vampire is a refutation
//! prover (not a model generator), it is best used after witness search / Z3 to:
//! - prove `Unsatisfiable` (refute `∃x ≥ 0. φ(x)`),
//! - prove `Unique(k)` when a witness `k` is already known (refute `∃x ≥ 0. x ≠ k ∧ φ(x)`),
//! - prove `NotUnique` (refute uniqueness `∀x1 x2 ≥ 0. φ(x1) ∧ φ(x2) → x1 = x2`).

use std::io::Write;
use std::process::{Command, Stdio};

use num_bigint::BigUint;

use crate::decider::{Decision, NotUniqueReason};
use crate::formula::Formula;
use crate::smt::{formula_to_smt, formula_to_smt_with_x};

/// Convert milliseconds to Vampire's decisecond timeout format (e.g. `500ms` -> `"5d"`).
fn format_vampire_timeout(timeout_ms: u64) -> String {
    let ds = timeout_ms.max(100).div_ceil(100);
    format!("{ds}d")
}

/// Run Vampire on an SMT-LIB2 script and return `true` iff it proves `Unsatisfiable`.
fn run_vampire_unsat(vampire_path: &str, timeout_ms: u64, script: &str) -> bool {
    let timeout_arg = format_vampire_timeout(timeout_ms);
    let mut child = match Command::new(vampire_path)
        .args([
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
        .stderr(Stdio::null())
        .spawn()
    {
        Ok(c) => c,
        Err(_) => return false,
    };

    if let Some(mut stdin) = child.stdin.take() {
        if stdin.write_all(script.as_bytes()).is_err() {
            let _ = child.kill();
            let _ = child.wait();
            return false;
        }
    }

    let output = match child.wait_with_output() {
        Ok(o) => o,
        Err(_) => return false,
    };

    let stdout = String::from_utf8_lossy(&output.stdout);
    stdout
        .lines()
        .any(|line| line.trim().starts_with("% SZS status Unsatisfiable"))
}

/// Attempt to decide whether `formula` has a unique solution in `N` using Vampire.
pub fn decide_with_vampire(
    formula: &Formula,
    known_witness: Option<&BigUint>,
    vampire_path: &str,
    timeout_ms: u64,
) -> Decision {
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
        if run_vampire_unsat(vampire_path, timeout_ms, &unique_script) {
            return Decision::Unique(k.clone());
        }

        // Step 2: Try to prove another solution exists (refute ∀x >= 0. φ(x) => x = k).
        let not_unique_script = format!(
            "(assert (forall ((x Int)) (=> (and (>= x 0) {smt_formula}) (= x {k}))))\n\
             (check-sat)\n"
        );
        if run_vampire_unsat(vampire_path, timeout_ms, &not_unique_script) {
            return Decision::NotUnique(NotUniqueReason::SmtNotUnique);
        }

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
    if run_vampire_unsat(vampire_path, timeout_ms, &unsat_script) {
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
    if run_vampire_unsat(vampire_path, timeout_ms, &not_unique_script) {
        return Decision::NotUnique(NotUniqueReason::SmtNotUnique);
    }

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
            Decision::NotUnique(NotUniqueReason::SmtNotUnique)
        );
    }
}
