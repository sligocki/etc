//! Optional SageMath backend for deciding elliptic-curve holdout formulas.
//!
//! Recognizes `∃y1. P(x, y1) = Q(x, y1)` formulas that reduce to a Weierstrass
//! elliptic curve `a * y^2 + (b1*x + b0)*y + (c3*x^3 + c2*x^2 + c1*x + c0) = 0`
//! (or the `x <-> y1` dual), transforms them integrally into a monic
//! Weierstrass model `Z^2 = X^3 + d2*X^2 + d1*d3*X + d0*d3^2`, and invokes
//! SageMath's `EllipticCurve.integral_points(both_signs=True)` in a single
//! batched subprocess call.

use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

use num_bigint::BigUint;

use crate::decider::{Decision, NotUniqueReason};
use crate::formula::{Formula, Term};

/// Bivariate polynomial `sum_{i,j} coeffs[i][j] * x^i * y^j` with degrees <= 4.
#[derive(Clone, Debug)]
struct BivarPoly {
    coeffs: [[i128; 5]; 5],
}

impl BivarPoly {
    fn zero() -> Self {
        Self {
            coeffs: [[0; 5]; 5],
        }
    }

    fn constant(c: i128) -> Self {
        let mut p = Self::zero();
        p.coeffs[0][0] = c;
        p
    }

    fn var_x() -> Self {
        let mut p = Self::zero();
        p.coeffs[1][0] = 1;
        p
    }

    fn var_y() -> Self {
        let mut p = Self::zero();
        p.coeffs[0][1] = 1;
        p
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let mut out = Self::zero();
        for i in 0..5 {
            for j in 0..5 {
                out.coeffs[i][j] = self.coeffs[i][j].checked_add(other.coeffs[i][j])?;
            }
        }
        Some(out)
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        let mut out = Self::zero();
        for i in 0..5 {
            for j in 0..5 {
                out.coeffs[i][j] = self.coeffs[i][j].checked_sub(other.coeffs[i][j])?;
            }
        }
        Some(out)
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        let mut out = Self::zero();
        for i1 in 0..5 {
            for j1 in 0..5 {
                let c1 = self.coeffs[i1][j1];
                if c1 == 0 {
                    continue;
                }
                for i2 in 0..5 {
                    for j2 in 0..5 {
                        let c2 = other.coeffs[i2][j2];
                        if c2 == 0 {
                            continue;
                        }
                        if i1 + i2 >= 5 || j1 + j2 >= 5 {
                            return None;
                        }
                        let prod = c1.checked_mul(c2)?;
                        out.coeffs[i1 + i2][j1 + j2] =
                            out.coeffs[i1 + i2][j1 + j2].checked_add(prod)?;
                    }
                }
            }
        }
        Some(out)
    }

    fn swap_xy(&self) -> Self {
        let mut out = Self::zero();
        for i in 0..5 {
            for j in 0..5 {
                out.coeffs[i][j] = self.coeffs[j][i];
            }
        }
        out
    }

    fn deg_x(&self) -> usize {
        for i in (0..5).rev() {
            if (0..5).any(|j| self.coeffs[i][j] != 0) {
                return i;
            }
        }
        0
    }

    fn deg_y(&self) -> usize {
        for j in (0..5).rev() {
            if (0..5).any(|i| self.coeffs[i][j] != 0) {
                return j;
            }
        }
        0
    }
}

fn term_to_poly(t: &Term) -> Option<BivarPoly> {
    match t {
        Term::Zero => Some(BivarPoly::constant(0)),
        Term::Var(0) => Some(BivarPoly::var_x()),
        Term::Var(1) => Some(BivarPoly::var_y()),
        Term::Var(_) => None,
        Term::Succ(inner) => term_to_poly(inner)?.add(&BivarPoly::constant(1)),
        Term::Add(a, b) => term_to_poly(a)?.add(&term_to_poly(b)?),
        Term::Mul(a, b) => term_to_poly(a)?.mul(&term_to_poly(b)?),
    }
}

/// Extracted Weierstrass-reducible equation:
/// `a * v^2 + (b1 * u + b0) * v + (c3 * u^3 + c2 * u^2 + c1 * u + c0) = 0`
/// where `(u, v) = (x, y1)` if `!swapped`, or `(u, v) = (y1, x)` if `swapped`.
#[derive(Clone, Debug)]
pub struct EllipticCandidate {
    a: i128,
    b1: i128,
    b0: i128,
    c3: i128,
    c2: i128,
    c1: i128,
    c0: i128,
    swapped: bool,
}

fn try_extract_oriented(p: &BivarPoly, swapped: bool) -> Option<EllipticCandidate> {
    if p.deg_x() != 3 || p.deg_y() != 2 {
        return None;
    }
    // Check that y^2 has only a constant coefficient (no x*y^2, x^2*y^2, etc.)
    for i in 1..5 {
        if p.coeffs[i][2] != 0 {
            return None;
        }
    }
    // Check that y^1 has degree <= 1 in x (so discriminant is cubic, not quartic)
    for i in 2..5 {
        if p.coeffs[i][1] != 0 {
            return None;
        }
    }
    let a = p.coeffs[0][2];
    let c3 = p.coeffs[3][0];
    if a == 0 || c3 == 0 {
        return None;
    }
    Some(EllipticCandidate {
        a,
        b1: p.coeffs[1][1],
        b0: p.coeffs[0][1],
        c3,
        c2: p.coeffs[2][0],
        c1: p.coeffs[1][0],
        c0: p.coeffs[0][0],
        swapped,
    })
}

/// Returns `Some(EllipticCandidate)` if `f` is `∃y1. P(x, y1) = Q(x, y1)` and
/// reduces integrally to a Weierstrass elliptic curve.
pub fn extract_elliptic_candidate(f: &Formula) -> Option<EllipticCandidate> {
    let Formula::Exists(body) = f else {
        return None;
    };
    let Formula::Eq(lhs, rhs) = body.as_ref() else {
        return None;
    };
    let p = term_to_poly(lhs)?.sub(&term_to_poly(rhs)?)?;
    if let Some(c) = try_extract_oriented(&p, false) {
        return Some(c);
    }
    try_extract_oriented(&p.swap_xy(), true)
}

/// Solve a batch of elliptic curve candidates in a single SageMath subprocess.
///
/// Returns a `Vec<Option<Decision>>` aligned with `candidates`.
pub fn decide_batch_with_sage(
    candidates: &[EllipticCandidate],
    sage_path: &str,
) -> Vec<Option<Decision>> {
    if candidates.is_empty() {
        return Vec::new();
    }

    // Build a single Python/Sage script that processes all candidates.
    let mut script = String::from(
        r#"from sage.all import EllipticCurve
def solve_one(a, b1, b0, c3, c2, c1, c0, swapped):
    d3 = -4 * a * c3
    d2 = b1 * b1 - 4 * a * c2
    d1 = 2 * b1 * b0 - 4 * a * c1
    d0 = b0 * b0 - 4 * a * c0
    try:
        E = EllipticCurve([0, d2, 0, d1 * d3, d0 * d3 * d3])
        pts = E.integral_points(both_signs=True)
    except Exception:
        return 'UNKNOWN'
    xs = set()
    for P in pts:
        X = int(P[0])
        Z = int(P[1])
        if X % d3 != 0 or Z % d3 != 0:
            continue
        u = X // d3
        Y = Z // d3
        num = Y - (b1 * u + b0)
        den = 2 * a
        if num % den != 0:
            continue
        v = num // den
        if u >= 0 and v >= 0:
            if a * v * v + (b1 * u + b0) * v + c3 * u**3 + c2 * u**2 + c1 * u + c0 == 0:
                xs.add(v if swapped else u)
    return 'SOLS ' + ','.join(str(k) for k in sorted(xs))

cases = [
"#,
    );

    for c in candidates {
        script.push_str(&format!(
            "    ({}, {}, {}, {}, {}, {}, {}, {}),\n",
            c.a,
            c.b1,
            c.b0,
            c.c3,
            c.c2,
            c.c1,
            c.c0,
            if c.swapped { "True" } else { "False" }
        ));
    }

    script.push_str(
        r#"]
for idx, args in enumerate(cases):
    print(f'{idx}:{solve_one(*args)}')
"#,
    );

    let mut child = match Command::new(sage_path)
        .args(["-python", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    {
        Ok(c) => c,
        Err(_) => return vec![None; candidates.len()],
    };

    if let Some(mut stdin) = child.stdin.take() {
        if stdin.write_all(script.as_bytes()).is_err() {
            let _ = child.kill();
            let _ = child.wait();
            return vec![None; candidates.len()];
        }
    }

    let output = match child.wait_with_output() {
        Ok(o) => o,
        Err(_) => return vec![None; candidates.len()],
    };

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut results = vec![None; candidates.len()];

    for line in stdout.lines() {
        let Some((idx_str, rest)) = line.trim().split_once(':') else {
            continue;
        };
        let Ok(idx) = idx_str.parse::<usize>() else {
            continue;
        };
        if idx >= results.len() {
            continue;
        }
        if let Some(sols_str) = rest.strip_prefix("SOLS") {
            let sols_str = sols_str.trim();
            if sols_str.is_empty() {
                results[idx] = Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
            } else {
                let mut xs = BTreeSet::new();
                let mut ok = true;
                for part in sols_str.split(',') {
                    if let Ok(val) = part.trim().parse::<BigUint>() {
                        xs.insert(val);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    results[idx] = match xs.len() {
                        0 => Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable)),
                        1 => Some(Decision::Unique(xs.into_iter().next().unwrap())),
                        _ => {
                            let mut it = xs.into_iter();
                            let k1 = it.next().unwrap();
                            let k2 = it.next().unwrap();
                            match (u128::try_from(&k1), u128::try_from(&k2)) {
                                (Ok(a), Ok(b)) => Some(Decision::NotUnique(
                                    NotUniqueReason::MultipleSolutions(a, b),
                                )),
                                _ => Some(Decision::NotUnique(NotUniqueReason::SmtNotUnique)),
                            }
                        }
                    };
                }
            }
        }
    }

    results
}
