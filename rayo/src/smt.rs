//! Shared SMT-LIB2 rendering for first-order Peano arithmetic formulas over `N`.

use crate::formula::{Formula, Term};

/// Render a `Term` into SMT-LIB2 syntax, using `x_name` for free variable `Var(0)`.
pub fn term_to_smt_with_x(t: &Term, x_name: &str, out: &mut String) {
    match t {
        Term::Zero => out.push('0'),
        Term::Var(0) => out.push_str(x_name),
        Term::Var(v) => {
            out.push('y');
            out.push_str(&v.to_string());
        }
        Term::Succ(inner) => {
            out.push_str("(+ 1 ");
            term_to_smt_with_x(inner, x_name, out);
            out.push(')');
        }
        Term::Add(a, b) => {
            out.push_str("(+ ");
            term_to_smt_with_x(a, x_name, out);
            out.push(' ');
            term_to_smt_with_x(b, x_name, out);
            out.push(')');
        }
        Term::Mul(a, b) => {
            out.push_str("(* ");
            term_to_smt_with_x(a, x_name, out);
            out.push(' ');
            term_to_smt_with_x(b, x_name, out);
            out.push(')');
        }
    }
}

/// Render a `Formula` at binder `depth` into SMT-LIB2 syntax, using `x_name`
/// for free variable `Var(0)`.
pub fn formula_to_smt_with_x(f: &Formula, depth: u8, x_name: &str, out: &mut String) {
    match f {
        Formula::Eq(a, b) => {
            out.push_str("(= ");
            term_to_smt_with_x(a, x_name, out);
            out.push(' ');
            term_to_smt_with_x(b, x_name, out);
            out.push(')');
        }
        Formula::Not(inner) => {
            out.push_str("(not ");
            formula_to_smt_with_x(inner, depth, x_name, out);
            out.push(')');
        }
        Formula::And(a, b) => {
            out.push_str("(and ");
            formula_to_smt_with_x(a, depth, x_name, out);
            out.push(' ');
            formula_to_smt_with_x(b, depth, x_name, out);
            out.push(')');
        }
        Formula::Exists(body) => {
            let next_var = depth + 1;
            out.push_str(&format!(
                "(exists ((y{v} Int)) (and (>= y{v} 0) ",
                v = next_var
            ));
            formula_to_smt_with_x(body, next_var, x_name, out);
            out.push_str("))");
        }
    }
}

/// Render a `Formula` at binder `depth` into SMT-LIB2 syntax with `Var(0)` as `x`.
pub fn formula_to_smt(f: &Formula, depth: u8, out: &mut String) {
    formula_to_smt_with_x(f, depth, "x", out);
}
