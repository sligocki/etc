//! Optional Z3 SMT-LIB2 backend for deciding holdout formulas.
//!
//! Invokes the `z3` CLI over stdin/stdout using SMT-LIB2 with non-negativity
//! guards over `Int` to model N = {0, 1, 2, ...}.

use std::io::Write;
use std::process::{Command, Stdio};

use num_bigint::BigUint;

use crate::decider::{Decision, NotUniqueReason};
use crate::formula::{Formula, Term};

/// Render a `Term` into SMT-LIB2 syntax.
fn term_to_smt(t: &Term, out: &mut String) {
    match t {
        Term::Zero => out.push('0'),
        Term::Var(0) => out.push('x'),
        Term::Var(v) => {
            out.push('y');
            out.push_str(&v.to_string());
        }
        Term::Succ(inner) => {
            out.push_str("(+ 1 ");
            term_to_smt(inner, out);
            out.push(')');
        }
        Term::Add(a, b) => {
            out.push_str("(+ ");
            term_to_smt(a, out);
            out.push(' ');
            term_to_smt(b, out);
            out.push(')');
        }
        Term::Mul(a, b) => {
            out.push_str("(* ");
            term_to_smt(a, out);
            out.push(' ');
            term_to_smt(b, out);
            out.push(')');
        }
    }
}

/// Render a `Formula` at binder `depth` into SMT-LIB2 syntax.
fn formula_to_smt(f: &Formula, depth: u8, out: &mut String) {
    match f {
        Formula::Eq(a, b) => {
            out.push_str("(= ");
            term_to_smt(a, out);
            out.push(' ');
            term_to_smt(b, out);
            out.push(')');
        }
        Formula::Not(inner) => {
            out.push_str("(not ");
            formula_to_smt(inner, depth, out);
            out.push(')');
        }
        Formula::And(a, b) => {
            out.push_str("(and ");
            formula_to_smt(a, depth, out);
            out.push(' ');
            formula_to_smt(b, depth, out);
            out.push(')');
        }
        Formula::Exists(body) => {
            let next_var = depth + 1;
            out.push_str(&format!(
                "(exists ((y{v} Int)) (and (>= y{v} 0) ",
                v = next_var
            ));
            formula_to_smt(body, next_var, out);
            out.push_str("))");
        }
    }
}

enum SmtResult {
    Unsat,
    Sat(Option<BigUint>),
    Unknown,
}

fn run_z3_query(z3_path: &str, script: &str) -> SmtResult {
    let mut child = match Command::new(z3_path)
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    {
        Ok(c) => c,
        Err(_) => return SmtResult::Unknown,
    };

    if let Some(mut stdin) = child.stdin.take() {
        if stdin.write_all(script.as_bytes()).is_err() {
            let _ = child.kill();
            let _ = child.wait();
            return SmtResult::Unknown;
        }
    }

    let output = match child.wait_with_output() {
        Ok(o) => o,
        Err(_) => return SmtResult::Unknown,
    };

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut lines = stdout.lines().map(str::trim).filter(|l| !l.is_empty());
    let Some(status) = lines.next() else {
        return SmtResult::Unknown;
    };

    match status {
        "unsat" => SmtResult::Unsat,
        "sat" => {
            let rest: String = lines.collect::<Vec<_>>().join(" ");
            let val = parse_x_value(&rest);
            SmtResult::Sat(val)
        }
        _ => SmtResult::Unknown,
    }
}

/// Parse `((x 42))` from Z3's `(get-value (x))` output.
fn parse_x_value(s: &str) -> Option<BigUint> {
    let cleaned = s.replace(['(', ')'], " ");
    let mut tokens = cleaned.split_whitespace();
    while let Some(tok) = tokens.next() {
        if tok == "x" {
            let val_tok = tokens.next()?;
            return val_tok.parse::<BigUint>().ok();
        }
    }
    None
}

/// Attempt to decide whether `formula` has a unique solution in `N` using Z3.
pub fn decide_with_z3(formula: &Formula, z3_path: &str, timeout_ms: u64) -> Decision {
    let mut smt_formula = String::new();
    formula_to_smt(formula, 0, &mut smt_formula);

    // Step 1: Check satisfiability and get first model k1
    let script1 = format!(
        "(set-option :timeout {timeout_ms})\n\
         (declare-const x Int)\n\
         (assert (>= x 0))\n\
         (assert {smt_formula})\n\
         (check-sat)\n\
         (get-value (x))\n"
    );

    let k1 = match run_z3_query(z3_path, &script1) {
        SmtResult::Unsat => return Decision::NotUnique(NotUniqueReason::Unsatisfiable),
        SmtResult::Sat(Some(k)) => k,
        SmtResult::Sat(None) | SmtResult::Unknown => return Decision::Holdout,
    };

    // Step 2: Check whether any solution x != k1 exists
    let script2 = format!(
        "(set-option :timeout {timeout_ms})\n\
         (declare-const x Int)\n\
         (assert (>= x 0))\n\
         (assert {smt_formula})\n\
         (assert (not (= x {k1})))\n\
         (check-sat)\n\
         (get-value (x))\n"
    );

    match run_z3_query(z3_path, &script2) {
        SmtResult::Unsat => Decision::Unique(k1),
        SmtResult::Sat(Some(k2)) if k2 != k1 => {
            let u1 = u128::try_from(&k1).unwrap_or(u128::MAX);
            let u2 = u128::try_from(&k2).unwrap_or(u128::MAX);
            if u1 != u2 {
                Decision::NotUnique(NotUniqueReason::MultipleSolutions(u1, u2))
            } else {
                Decision::NotUnique(NotUniqueReason::SmtNotUnique)
            }
        }
        SmtResult::Sat(_) => Decision::NotUnique(NotUniqueReason::SmtNotUnique),
        SmtResult::Unknown => Decision::HoldoutWithWitness(k1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn z3_available() -> bool {
        Command::new("z3")
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok()
    }

    #[test]
    fn z3_decides_unique_unsat_and_multiple() {
        if !z3_available() {
            return;
        }

        // ∃y1. (y1 = S(S(0)) ∧ x = y1 * y1) -> Unique(4)
        let f_unique = Formula::exists(Formula::and(
            Formula::eq(Term::var(1), Term::numeral(2)),
            Formula::eq(Term::var(0), Term::mul(Term::var(1), Term::var(1))),
        ));
        assert_eq!(
            decide_with_z3(&f_unique, "z3", 1000),
            Decision::Unique(BigUint::from(4u32))
        );

        // ∃y1. (x = y1 + y1) -> MultipleSolutions
        let f_even = Formula::exists(Formula::eq(
            Term::var(0),
            Term::add(Term::var(1), Term::var(1)),
        ));
        assert!(matches!(
            decide_with_z3(&f_even, "z3", 1000),
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(_, _))
        ));

        // S(x) = 0 -> Unsatisfiable
        let f_unsat = Formula::eq(Term::succ(Term::var(0)), Term::zero());
        assert_eq!(
            decide_with_z3(&f_unsat, "z3", 1000),
            Decision::NotUnique(NotUniqueReason::Unsatisfiable)
        );
    }
}
