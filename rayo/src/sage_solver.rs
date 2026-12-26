//! Optional SageMath backend for deciding elliptic-curve holdout formulas.
//!
//! Recognizes `∃y1. P(x, y1) = Q(x, y1)` formulas that reduce to a Weierstrass
//! elliptic curve `a * y^2 + (b1*x + b0)*y + (c3*x^3 + c2*x^2 + c1*x + c0) = 0`
//! (or the `x <-> y1` dual), transforms them integrally into a monic
//! Weierstrass model `Z^2 = X^3 + d2*X^2 + d1*d3*X + d0*d3^2`, and invokes
//! SageMath's `EllipticCurve.integral_points(both_signs=True)` in a single
//! batched subprocess call.

use std::collections::{BTreeSet, HashMap};
use std::io::Write;
use std::process::{Command, Stdio};

use num_bigint::BigUint;

use crate::decider::{Decision, MayoEvidence, NotUniqueReason};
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

/// Extracted Sage-solvable Diophantine candidate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SageCandidate {
    kind: SageKind,
    negated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SageKind {
    /// Weierstrass-reducible elliptic curve:
    /// `a * v^2 + (b1 * u + b0) * v + (c3 * u^3 + c2 * u^2 + c1 * u + c0) = 0`
    Elliptic {
        a: i128,
        b1: i128,
        b0: i128,
        c3: i128,
        c2: i128,
        c1: i128,
        c0: i128,
        swapped: bool,
    },
    /// General binary quadratic (conic / Pell / ellipse / hyperbola):
    /// `c20 * x^2 + c11 * x * y + c02 * y^2 + c10 * x + c01 * y + c00 = 0`
    Conic {
        c20: i128,
        c11: i128,
        c02: i128,
        c10: i128,
        c01: i128,
        c00: i128,
    },
    /// Quadratic in `v`: `A(u) * v^2 + B(u) * v + C(u) = 0` with `deg(A), deg(B), deg(C) <= 4`,
    /// solved via Runge's method (polynomial square-root sandwiching) or negative-leading
    /// discriminant bounding.
    QuadInVar {
        a: [i128; 5],
        b: [i128; 5],
        c: [i128; 5],
        swapped: bool,
    },
    /// 3+ variable polynomial equation `∃y1..yk. P(x, y1..yk) = Q(x, y1..yk)`
    /// (optionally negated: `¬(∃y1..yk. P = Q)`).
    MultiVar {
        expr: String,
        num_y: u8,
    },
}

fn try_extract_oriented(p: &BivarPoly, swapped: bool) -> Option<SageKind> {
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
    Some(SageKind::Elliptic {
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

fn try_extract_conic(p: &BivarPoly) -> Option<SageKind> {
    // Total degree must be exactly 2
    for i in 0..5 {
        for j in 0..5 {
            if i + j > 2 && p.coeffs[i][j] != 0 {
                return None;
            }
        }
    }
    let c20 = p.coeffs[2][0];
    let c11 = p.coeffs[1][1];
    let c02 = p.coeffs[0][2];
    if c20 == 0 && c11 == 0 && c02 == 0 {
        return None;
    }
    Some(SageKind::Conic {
        c20,
        c11,
        c02,
        c10: p.coeffs[1][0],
        c01: p.coeffs[0][1],
        c00: p.coeffs[0][0],
    })
}

fn try_extract_quad_in_var(p: &BivarPoly, swapped: bool) -> Option<SageKind> {
    if p.deg_y() != 2 {
        return None;
    }
    let mut a = [0i128; 5];
    let mut b = [0i128; 5];
    let mut c = [0i128; 5];
    for i in 0..5 {
        a[i] = p.coeffs[i][2];
        b[i] = p.coeffs[i][1];
        c[i] = p.coeffs[i][0];
    }
    if a.iter().all(|&v| v == 0) {
        return None;
    }
    Some(SageKind::QuadInVar { a, b, c, swapped })
}

fn term_to_py(t: &Term, out: &mut String) {
    match t {
        Term::Zero => out.push('0'),
        Term::Var(0) => out.push('x'),
        Term::Var(v) => {
            out.push('y');
            out.push_str(&v.to_string());
        }
        Term::Succ(inner) => {
            out.push('(');
            term_to_py(inner, out);
            out.push_str("+1)");
        }
        Term::Add(a, b) => {
            out.push('(');
            term_to_py(a, out);
            out.push('+');
            term_to_py(b, out);
            out.push(')');
        }
        Term::Mul(a, b) => {
            out.push('(');
            term_to_py(a, out);
            out.push('*');
            term_to_py(b, out);
            out.push(')');
        }
    }
}

fn try_extract_multivar(f: &Formula) -> Option<SageCandidate> {
    let (negated, mut cur) = match f {
        Formula::Not(inner) => (true, inner.as_ref()),
        other => (false, other),
    };
    let mut num_y = 0u8;
    while let Formula::Exists(body) = cur {
        num_y += 1;
        cur = body.as_ref();
    }
    if num_y < 2 || num_y > 4 {
        return None;
    }
    let Formula::Eq(lhs, rhs) = cur else {
        return None;
    };
    let mut expr = String::new();
    expr.push('(');
    term_to_py(lhs, &mut expr);
    expr.push_str(")-(");
    term_to_py(rhs, &mut expr);
    expr.push(')');
    Some(SageCandidate {
        kind: SageKind::MultiVar { expr, num_y },
        negated,
    })
}

/// Returns `Some(SageCandidate)` if `f` is `(¬)∃y1. P(x, y1) = Q(x, y1)` and
/// is an elliptic curve, conic, or quadratic in one variable, OR if `f` is
/// a 3+ variable `(¬)∃y1..yk. P = Q` equation.
pub fn extract_sage_candidate(f: &Formula) -> Option<SageCandidate> {
    if let Some(mv) = try_extract_multivar(f) {
        return Some(mv);
    }
    let (negated, inner) = match f {
        Formula::Not(inner) => (true, inner.as_ref()),
        other => (false, other),
    };
    let Formula::Exists(body) = inner else {
        return None;
    };
    let Formula::Eq(lhs, rhs) = body.as_ref() else {
        return None;
    };
    let p = term_to_poly(lhs)?.sub(&term_to_poly(rhs)?)?;
    let kind = if let Some(c) = try_extract_oriented(&p, false) {
        Some(c)
    } else if let Some(c) = try_extract_oriented(&p.swap_xy(), true) {
        Some(c)
    } else if let Some(c) = try_extract_conic(&p) {
        Some(c)
    } else {
        let q1 = try_extract_quad_in_var(&p, false);
        let q2 = try_extract_quad_in_var(&p.swap_xy(), true);
        match (q1, q2) {
            (
                Some(c1 @ SageKind::QuadInVar { a: a1, .. }),
                Some(c2 @ SageKind::QuadInVar { a: a2, .. }),
            ) => {
                let const_a1 = a1[1..].iter().all(|&v| v == 0);
                let const_a2 = a2[1..].iter().all(|&v| v == 0);
                if const_a2 && !const_a1 {
                    Some(c2)
                } else {
                    Some(c1)
                }
            }
            (Some(c1), _) => Some(c1),
            (None, q2) => q2,
        }
    }?;
    Some(SageCandidate { kind, negated })
}

/// Solve a batch of Sage candidates, deduplicating and chunking into small
/// SageMath subprocesses (50 candidates each) so Sage's internal Python/PARI
/// caches stay bounded in memory.
///
/// Returns a `Vec<Option<Decision>>` aligned with `candidates`.
pub fn decide_batch_with_sage(
    candidates: &[SageCandidate],
    sage_path: &str,
) -> Vec<Option<Decision>> {
    if candidates.is_empty() {
        return Vec::new();
    }

    // Deduplicate identical candidates
    let mut unique_cands: Vec<SageCandidate> = Vec::new();
    let mut cand_to_uid: HashMap<SageCandidate, usize> = HashMap::new();
    let mut orig_to_uid: Vec<usize> = Vec::with_capacity(candidates.len());

    for c in candidates {
        let uid = if let Some(&id) = cand_to_uid.get(c) {
            id
        } else {
            let id = unique_cands.len();
            unique_cands.push(c.clone());
            cand_to_uid.insert(c.clone(), id);
            id
        };
        orig_to_uid.push(uid);
    }

    const CHUNK_SIZE: usize = 250;
    let mut unique_results: Vec<Option<Decision>> = Vec::with_capacity(unique_cands.len());
    for chunk in unique_cands.chunks(CHUNK_SIZE) {
        unique_results.extend(decide_chunk_with_sage(chunk, sage_path));
    }

    orig_to_uid
        .into_iter()
        .map(|uid| unique_results[uid].clone())
        .collect()
}

fn decide_chunk_with_sage(
    candidates: &[SageCandidate],
    sage_path: &str,
) -> Vec<Option<Decision>> {
    if candidates.is_empty() {
        return Vec::new();
    }

    // Build a single Python/Sage script that processes this chunk,
    // reusing PolynomialRing instances to avoid Sage cache bloat.
    let mut script = String::from(
        r#"from sage.all import EllipticCurve, Integer, divisors, is_square, isqrt, QuadraticField, pari, PolynomialRing, ZZ, QQ, RR, lcm
from itertools import product
R_u = PolynomialRing(QQ, 'u')
u_gen = R_u.gen()
R_x = PolynomialRing(ZZ, 'x')
R_t = PolynomialRing(QQ, 't')
t_gen = R_t.gen()
MV_RINGS = {}
def get_mv_ring(num_y):
    if num_y not in MV_RINGS:
        names = ['x'] + [f'y{i}' for i in range(1, num_y + 1)]
        MV_RINGS[num_y] = (names, PolynomialRing(ZZ, names))
    return MV_RINGS[num_y]
def solve_elliptic(a, b1, b0, c3, c2, c1, c0, swapped):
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

def solve_conic(c20, c11, c02, c10, c01, c00):
    res = solve_conic_oriented(c20, c11, c02, c10, c01, c00, False)
    if res != 'UNKNOWN':
        return res
    return solve_conic_oriented(c02, c11, c20, c01, c10, c00, True)

def solve_conic_oriented(c20, c11, c02, c10, c01, c00, swapped):
    # Handle c02 == 0
    if c02 == 0 and c20 != 0:
        c20, c02, c10, c01 = c02, c20, c01, c10
        swapped = not swapped
    if c02 == 0:
        # c11 * x * y + c10 * x + c01 * y + c00 = 0
        # (c11*x + c01)*(c11*y + c10) = c10*c01 - c11*c00
        N = c10 * c01 - c11 * c00
        if N == 0:
            return 'UNKNOWN'
        xs = set()
        for d in divisors(abs(N)):
            for sgn in (1, -1):
                d1 = sgn * d
                d2 = N // d1
                if (d1 - c01) % c11 == 0 and (d2 - c10) % c11 == 0:
                    x = (d1 - c01) // c11
                    y = (d2 - c10) // c11
                    if x >= 0 and y >= 0:
                        xs.add(y if swapped else x)
        return 'SOLS ' + ','.join(str(k) for k in sorted(xs))

    # Y = 2*c02*y + c11*x + c01 => Y^2 = A*x^2 + B*x + C
    A = c11 * c11 - 4 * c02 * c20
    B = 2 * c11 * c01 - 4 * c02 * c10
    C = c01 * c01 - 4 * c02 * c00

    def check_xy(x, Y):
        if x < 0:
            return None
        num = Y - (c11 * x + c01)
        den = 2 * c02
        if num % den != 0:
            return None
        y = num // den
        if y >= 0 and c20*x*x + c11*x*y + c02*y*y + c10*x + c01*y + c00 == 0:
            return y if swapped else x
        return None

    if A < 0:
        # Ellipse: A*x^2 + B*x + C >= 0
        disc = B * B - 4 * A * C
        if disc < 0:
            return 'SOLS '
        r = isqrt(disc)
        # Since A < 0, roots are (-B + r)/(2A) <= x <= (-B - r)/(2A)
        lo = max(0, (-B + r) // (2 * A) - 1)
        hi = (-B - r) // (2 * A) + 1
        if hi - lo > 100000:
            return 'UNKNOWN'
        xs = set()
        for x in range(lo, hi + 1):
            val = A * x * x + B * x + C
            if val >= 0 and is_square(val):
                s = isqrt(val)
                for Y in (s, -s):
                    res = check_xy(x, Y)
                    if res is not None:
                        xs.add(res)
        return 'SOLS ' + ','.join(str(k) for k in sorted(xs))

    if A == 0:
        return 'UNKNOWN'

    N = B * B - 4 * A * C
    if is_square(A):
        r = isqrt(A)
        if N == 0:
            return 'UNKNOWN'
        xs = set()
        for d in divisors(abs(N)):
            for sgn in (1, -1):
                d1 = sgn * d
                d2 = N // d1
                if (d1 + d2) % 2 != 0:
                    continue
                U = (d1 + d2) // 2
                V = (d1 - d2) // 2
                if (U - B) % (2 * A) != 0 or V % (2 * r) != 0:
                    continue
                x = (U - B) // (2 * A)
                Y = V // (2 * r)
                for Ys in (Y, -Y):
                    res = check_xy(x, Ys)
                    if res is not None:
                        xs.add(res)
        return 'SOLS ' + ','.join(str(k) for k in sorted(xs))

    # Non-square A > 0: U^2 - 4*A*Y^2 = N (generalized Pell)
    if N == 0:
        # Only U = Y = 0
        xs = set()
        if (-B) % (2 * A) == 0:
            res = check_xy((-B) // (2 * A), 0)
            if res is not None:
                xs.add(res)
        return 'SOLS ' + ','.join(str(k) for k in sorted(xs))
    try:
        # U^2 - 4*A*Y^2 = N => norm(U + 2*s_A*Y*sqrt(d)) = N in O_K where A = d * s_A^2
        d_sf = Integer(A).squarefree_part()
        s_A = isqrt(Integer(A) // d_sf)
        K = QuadraticField(d_sf, 'w')
        bnf = pari.bnfinit(K.defining_polynomial())
        raw_sols = pari.bnfisintnorm(bnf, N)
        if len(raw_sols) == 0:
            return 'SOLS '
        # Check complete mod-(2*M) orbits in the integral basis {1, omega} of O_K
        # (no division by 2, so multiplication mod 2*M is an exact ring homomorphism!).
        eps = K.units()[0]
        u_pos = eps if eps.norm() == 1 else eps * eps
        sqrt_d_rr = RR(d_sf).sqrt()
        def real_emb(z):
            return RR(z[0]) + RR(z[1]) * sqrt_d_rr
        if real_emb(u_pos) < 0:
            u_pos = -u_pos
        if real_emb(u_pos) < 1:
            u_pos = u_pos**(-1)
        u_pos_rr = real_emb(u_pos)
        M = 4 * abs(int(A)) * abs(int(c02))
        M2 = 2 * M
        if M2 <= 100000 and u_pos_rr > 1:
            d_int = int(d_sf)
            d_mod4_1 = (d_int % 4 == 1)
            t_quad = (d_int - 1) // 4 if d_mod4_1 else d_int
            def to_ok_coords(z):
                a, b = z[0], z[1]
                if d_mod4_1:
                    c1 = int(2 * b)
                    c0 = int(a - b)
                else:
                    c0 = int(a)
                    c1 = int(b)
                return c0, c1
            e0, e1 = to_ok_coords(u_pos)
            e0_m, e1_m = e0 % M2, e1 % M2
            seeds = []
            for rs in raw_sols:
                z = K(rs)
                for zc in (z, z.galois_conjugate()):
                    seeds.append(zc)
                    seeds.append(-zc)
            two_sA = 2 * int(s_A)
            two_A = 2 * int(A)
            two_c02 = 2 * int(c02)
            all_seeds_resolved = True
            found_nat_xs = set()
            for z0 in seeds:
                z0_rr = real_emb(z0)
                z0_conj_abs = abs(real_emb(z0.galois_conjugate()))
                # Since we include `z0.galois_conjugate()` in `seeds` and check both `±Y` in `check_xy`,
                # checking `k >= 0` for all seeds covers all `k ∈ Z`!
                if z0_rr < 0:
                    # `2 * U_k = z0_rr * u_pos^k + z0_conj * u_pos^(-k) -> -inf` as k -> +inf!
                    # Only finitely many `k >= 0` can have `U_k >= B` (needed for `x >= 0`).
                    z_cur = z0
                    upow = RR(1)
                    bounded_ok = False
                    for step in range(200):
                        if z0_rr * upow + z0_conj_abs < RR(2 * int(B)) - RR(1):
                            bounded_ok = True
                            break
                        if z_cur[0].denominator() == 1 and z_cur[1].denominator() == 1:
                            U_val = int(z_cur[0])
                            b_val = int(z_cur[1])
                            if b_val % two_sA == 0 and (U_val - int(B)) % two_A == 0:
                                xv = (U_val - int(B)) // two_A
                                Yv = b_val // two_sA
                                for Ys in (Yv, -Yv):
                                    res = check_xy(xv, Ys)
                                    if res is not None:
                                        found_nat_xs.add(res)
                        z_cur = z_cur * u_pos
                        upow *= u_pos_rr
                    if not bounded_ok:
                        all_seeds_resolved = False
                else:
                    # `z0_rr >= 0`: check full mod-M2 cycle for congruence hits
                    c0_0, c1_0 = to_ok_coords(z0)
                    c0, c1 = c0_0 % M2, c1_0 % M2
                    start_state = (c0, c1)
                    z_cur = z0
                    completed = False
                    hit_cong = False
                    for step in range(4000):
                        if d_mod4_1:
                            int_ok = (c1 % 2 == 0)
                            U_mod = (c0 + c1 // 2) % M if int_ok else 0
                            b_mod = (c1 // 2) % M if int_ok else 0
                        else:
                            int_ok = True
                            U_mod = c0 % M
                            b_mod = c1 % M
                        if int_ok and b_mod % two_sA == 0 and (U_mod - int(B)) % two_A == 0:
                            x_mod = ((U_mod - int(B)) // two_A) % abs(two_c02)
                            Y_mod = (b_mod // two_sA) % abs(two_c02)
                            if (Y_mod - int(c11) * x_mod - int(c01)) % two_c02 == 0 or (-Y_mod - int(c11) * x_mod - int(c01)) % two_c02 == 0:
                                hit_cong = True
                                if step <= 30:
                                    U_val = int(z_cur[0])
                                    Y_val = int(z_cur[1]) // two_sA
                                    if (U_val - int(B)) % two_A == 0:
                                        xv = (U_val - int(B)) // two_A
                                        for Ys in (Y_val, -Y_val):
                                            res = check_xy(xv, Ys)
                                            if res is not None:
                                                found_nat_xs.add(res)
                                                if len(found_nat_xs) >= 2:
                                                    xs_s = sorted(found_nat_xs)
                                                    return f'MULT {xs_s[0]},{xs_s[1]}'
                        if d_mod4_1:
                            nc0 = (c0 * e0_m + t_quad * c1 * e1_m) % M2
                            nc1 = (c0 * e1_m + c1 * e0_m + c1 * e1_m) % M2
                        else:
                            nc0 = (c0 * e0_m + d_int * c1 * e1_m) % M2
                            nc1 = (c0 * e1_m + c1 * e0_m) % M2
                        c0, c1 = nc0, nc1
                        if step < 30:
                            z_cur = z_cur * u_pos
                        if (c0, c1) == start_state:
                            completed = True
                            break
                    if not completed or hit_cong:
                        all_seeds_resolved = False
            if len(found_nat_xs) >= 2:
                xs_s = sorted(found_nat_xs)
                return f'MULT {xs_s[0]},{xs_s[1]}'
            if all_seeds_resolved:
                return 'SOLS ' + ','.join(str(k) for k in sorted(found_nat_xs))
    except Exception:
        pass
    return 'UNKNOWN'

def solve_quad_in_var(a_c, b_c, c_c, swapped):
    u = u_gen
    A = sum(QQ(a_c[i]) * u**i for i in range(5))
    B = sum(QQ(b_c[i]) * u**i for i in range(5))
    C = sum(QQ(c_c[i]) * u**i for i in range(5))
    D = B*B - 4*A*C

    def check_u_range(hi):
        xs = set()
        for uv in range(0, hi + 1):
            av = sum(a_c[i] * (uv**i) for i in range(5))
            bv = sum(b_c[i] * (uv**i) for i in range(5))
            cv = sum(c_c[i] * (uv**i) for i in range(5))
            if av == 0:
                if bv != 0 and (-cv) % bv == 0:
                    vv = (-cv) // bv
                    if vv >= 0:
                        xs.add(vv if swapped else uv)
                continue
            dv = bv*bv - 4*av*cv
            if dv >= 0 and is_square(dv):
                s = isqrt(dv)
                for num in (-bv + s, -bv - s):
                    if num % (2 * av) == 0:
                        vv = num // (2 * av)
                        if vv >= 0:
                            xs.add(vv if swapped else uv)
        return 'SOLS ' + ','.join(str(k) for k in sorted(xs))

    # Case 1: Leading coefficient of D(u) is negative => D(u) < 0 for large u
    if D != 0 and D.leading_coefficient() < 0:
        roots = [r for r, _ in D.roots(RR)]
        hi = max([0] + [int(r) + 2 for r in roots if r >= 0])
        if hi <= 100000:
            return check_u_range(hi)
        return 'UNKNOWN'

    # Case 2: Runge's method for even degree D(u) with square leading coeff
    deg = D.degree()
    if deg >= 2 and deg % 2 == 0:
        lc = Integer(D.leading_coefficient())
        if lc > 0 and is_square(lc):
            # Compute Q(u) in QQ[u] of degree deg/2 such that deg(D - Q^2) < deg/2
            m = deg // 2
            q_coeffs = [QQ(0)] * (m + 1)
            q_coeffs[m] = QQ(isqrt(lc))
            for k in range(m - 1, -1, -1):
                # coeff of u^(m+k) in Q^2 is 2*q_m*q_k + sum_{i+j=m+k, i,j>k} q_i*q_j
                s = QQ(0)
                for i in range(k + 1, m + 1):
                    j = m + k - i
                    if k < j <= m:
                        s += q_coeffs[i] * q_coeffs[j]
                q_coeffs[k] = (D[m + k] - s) / (2 * q_coeffs[m])
            Q = sum(q_coeffs[i] * u**i for i in range(m + 1))
            # Clear denominators
            L = lcm([c.denominator() for c in q_coeffs])
            P = L * Q
            Rem = (L * L) * D - P * P
            if Rem == 0 and not swapped and A.is_constant():
                # D(u) = Q(u)^2 is a perfect square! Check if (-B +/- Q) / (2*A) is in ZZ[u] with coeffs >= 0
                a0 = QQ(a_c[0])
                for sgn in (1, -1):
                    sol_poly = (-B + sgn * Q) / (2 * a0)
                    if all(c.denominator() == 1 and c >= 0 for c in sol_poly.coefficients()):
                        return 'ALL_X'
            if Rem != 0:
                # For large u, (P - 1)^2 < P^2 + Rem < (P + 1)^2 iff |Rem| < 2*P - 1 and P > 0
                # Find max real root of P, 2*P - 1 - Rem, 2*P - 1 + Rem, and Rem
                polys = [P, 2*P - 1 - Rem, 2*P - 1 + Rem, Rem]
                hi = 0
                for poly in polys:
                    if poly != 0:
                        for r, _ in poly.roots(RR):
                            if r >= 0 and int(r) + 2 > hi:
                                hi = int(r) + 2
                if hi <= 100000:
                    return check_u_range(hi)

    # Case 3: Pure divisibility A(u) * v^2 = -C(u) when B == 0 and deg(A) >= 1
    if B == 0 and A.degree() >= 1:
        # C(u) mod A(u): if A(u) divides C(u) + 0 => A(u) | rem(u)
        # Specifically if A(u) = c * u, then u | c_c[0]
        if a_c[0] == 0 and a_c[1] != 0 and all(a_c[i] == 0 for i in range(2, 5)) and c_c[0] != 0:
            hi = abs(c_c[0])
            if hi <= 100000:
                return check_u_range(hi)

    return 'UNKNOWN'

def solve_multivar(expr_str, num_y, negated):
    var_names, R = get_mv_ring(num_y)
    gens = R.gens()
    env = {name: g for name, g in zip(var_names, gens)}
    try:
        F = eval(expr_str, {'__builtins__': {}}, env)
    except Exception:
        return 'UNKNOWN'
    x = gens[0]
    ys = gens[1:]

    def is_nonneg_in_x(poly):
        # poly is in ZZ[x] (no y_i remaining)
        if poly == 0:
            return True
        Rx = PolynomialRing(ZZ, 'x')
        try:
            px = Rx(poly)
        except Exception:
            return False
        return all(c >= 0 for c in px.coefficients())

    def is_pos_in_x(poly):
        if poly == 0:
            return False
        return is_nonneg_in_x(poly)

    def check_always_solvable():
        # Try eliminating each y_i that appears linearly
        for idx, yi in enumerate(ys):
            if F.degree(yi) != 1:
                continue
            L = F.coefficient({yi: 1})
            M = F.subs({yi: 0})
            others = [yj for j, yj in enumerate(ys) if j != idx]

            # Generate small constant assignments for others
            from itertools import product
            small_vals = list(product([0, 1, 2], repeat=len(others)))

            # Case A/B: Try small assignments where L becomes +/- 1
            for vals in small_vals:
                sub = dict(zip(others, vals))
                Lv = L.subs(sub)
                if Lv == 1 or Lv == -1:
                    rhs = (-M.subs(sub)) if Lv == 1 else M.subs(sub)
                    if is_nonneg_in_x(rhs):
                        return True

            # Case A2: L is constant +/- 1, check if some y_j makes rhs -> +inf for all x >= 0
            if L == 1 or L == -1:
                rhs = -M if L == 1 else M
                for j, yj in enumerate(others):
                    rest = [yk for k, yk in enumerate(others) if k != j]
                    for vals in product([0, 1], repeat=len(rest)):
                        sub = dict(zip(rest, vals))
                        r_sub = rhs.subs(sub)
                        d = r_sub.degree(yj)
                        if d >= 1:
                            lc = r_sub.coefficient({yj: d})
                            if is_pos_in_x(lc):
                                return True

            # Case C: L is small constant c with |c| in {2, 3, 4}
            if L.is_constant() and abs(int(L)) in (2, 3, 4):
                c = abs(int(L))
                rhs = -M if int(L) > 0 else M
                Rt = PolynomialRing(QQ, 't')
                t = Rt.gen()
                all_res_ok = True
                for r in range(c):
                    res_ok = False
                    for vals in small_vals:
                        sub = dict(zip(others, vals))
                        r_sub = rhs.subs(sub)
                        # Substitute x = c*t + r
                        Rx = PolynomialRing(ZZ, 'x')
                        try:
                            px = Rx(r_sub)
                        except Exception:
                            continue
                        pt = px(c * t + r) / c
                        if all(coeff.denominator() == 1 and coeff >= 0 for coeff in pt.coefficients()):
                            res_ok = True
                            break
                    if not res_ok:
                        all_res_ok = False
                        break
                if all_res_ok:
                    return True
        return False

    if check_always_solvable():
        return 'SOLS ' if negated else 'INF'

    # Fixed-`x` elliptic-curve & conic refutation for `¬(∃y1 ∃y2. F(x, y1, y2) = 0)`:
    # If two distinct `x0 ∈ 0..=10` have NO `(y1, y2) ∈ N^2` solution, return `MULT x1,x2`.
    if negated and num_y == 2:
        y1, y2 = ys[0], ys[1]
        wit_xs = []
        for x0 in range(0, 11):
            F0 = F.subs({x: x0})
            if F0 == 0:
                continue
            d1 = F0.degree(y1)
            d2 = F0.degree(y2)
            unsat_here = False
            # Try Weierstrass elliptic curve in (y1, y2) or (y2, y1)
            for (u_v, v_v, du, dv) in ((y1, y2, d1, d2), (y2, y1, d2, d1)):
                if dv == 2 and du == 3:
                    a_p = F0.coefficient({v_v: 2})
                    b_p = F0.coefficient({v_v: 1})
                    c_p = F0.subs({v_v: 0})
                    if a_p.is_constant() and b_p.degree(u_v) <= 1 and c_p.degree(u_v) == 3:
                        a_i = int(a_p)
                        b1_i = int(b_p.coefficient({u_v: 1})) if b_p.degree(u_v) >= 1 else 0
                        b0_i = int(b_p.subs({u_v: 0}))
                        c3_i = int(c_p.coefficient({u_v: 3}))
                        c2_i = int(c_p.coefficient({u_v: 2}))
                        c1_i = int(c_p.coefficient({u_v: 1}))
                        c0_i = int(c_p.subs({u_v: 0}))
                        if solve_elliptic(a_i, b1_i, b0_i, c3_i, c2_i, c1_i, c0_i, False) == 'SOLS ':
                            unsat_here = True
                            break
            # Try conic in (y1, y2) if total degree <= 2
            if not unsat_here and F0.total_degree() == 2:
                c20 = int(F0.coefficient({y1: 2}))
                c11 = int(F0.coefficient({y1: 1, y2: 1}))
                c02 = int(F0.coefficient({y2: 2}))
                c10 = int(F0.subs({y2: 0}).coefficient({y1: 1}))
                c01 = int(F0.subs({y1: 0}).coefficient({y2: 1}))
                c00 = int(F0.subs({y1: 0, y2: 0}))
                if solve_conic(c20, c11, c02, c10, c01, c00) == 'SOLS ':
                    unsat_here = True
            if unsat_here:
                wit_xs.append(x0)
                if len(wit_xs) >= 2:
                    return f'MULT {wit_xs[0]},{wit_xs[1]}'

    return 'UNKNOWN'

cases = [
"#,
    );

    for c in candidates {
        match &c.kind {
            SageKind::Elliptic {
                a,
                b1,
                b0,
                c3,
                c2,
                c1,
                c0,
                swapped,
            } => {
                script.push_str(&format!(
                    "    ('E', ({}, {}, {}, {}, {}, {}, {}, {})),\n",
                    a,
                    b1,
                    b0,
                    c3,
                    c2,
                    c1,
                    c0,
                    if *swapped { "True" } else { "False" }
                ));
            }
            SageKind::Conic {
                c20,
                c11,
                c02,
                c10,
                c01,
                c00,
            } => {
                script.push_str(&format!(
                    "    ('C', ({}, {}, {}, {}, {}, {})),\n",
                    c20, c11, c02, c10, c01, c00
                ));
            }
            SageKind::QuadInVar { a, b, c, swapped } => {
                script.push_str(&format!(
                    "    ('Q', ({:?}, {:?}, {:?}, {})),\n",
                    a,
                    b,
                    c,
                    if *swapped { "True" } else { "False" }
                ));
            }
            SageKind::MultiVar { expr, num_y } => {
                script.push_str(&format!(
                    "    ('M', ({:?}, {}, {})),\n",
                    expr,
                    num_y,
                    if c.negated { "True" } else { "False" }
                ));
            }
        }
    }

    script.push_str(
        r#"]
for idx, (kind, args) in enumerate(cases):
    if kind == 'E':
        res = solve_elliptic(*args)
    elif kind == 'C':
        res = solve_conic(*args)
    elif kind == 'Q':
        res = solve_quad_in_var(*args)
    else:
        res = solve_multivar(*args)
    print(f'{idx}:{res}')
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
        let is_2var_negated =
            candidates[idx].negated && !matches!(candidates[idx].kind, SageKind::MultiVar { .. });
        if rest == "ALL_X" {
            results[idx] = Some(if is_2var_negated {
                Decision::NotUnique(NotUniqueReason::Unsatisfiable)
            } else {
                Decision::NotUnique(NotUniqueReason::InfinitelyMany(MayoEvidence::Eliminated))
            });
        } else if rest == "INF" {
            results[idx] = Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                MayoEvidence::Unknown,
            )));
        } else if let Some(mult_str) = rest.strip_prefix("MULT") {
            let parts: Vec<&str> = mult_str.trim().split(',').collect();
            if parts.len() == 2 {
                if let (Ok(a), Ok(b)) = (
                    parts[0].trim().parse::<u128>(),
                    parts[1].trim().parse::<u128>(),
                ) {
                    if a != b && !is_2var_negated {
                        results[idx] = Some(Decision::NotUnique(
                            NotUniqueReason::MultipleSolutions(a.min(b), a.max(b), false),
                        ));
                    }
                }
            }
        } else if let Some(sols_str) = rest.strip_prefix("SOLS") {
            let sols_str = sols_str.trim();
            let mut xs = BTreeSet::new();
            let mut ok = true;
            if !sols_str.is_empty() {
                for part in sols_str.split(',') {
                    if let Ok(val) = part.trim().parse::<BigUint>() {
                        xs.insert(val);
                    } else {
                        ok = false;
                        break;
                    }
                }
            }
            if is_2var_negated {
                // `∃y1. P = Q` has a finite set of solutions `xs` => `¬(∃y1. P = Q)` holds for
                // co-finitely many `x ∈ N`, with exact minimum = smallest `k ∉ xs`.
                let mayo_ev = if ok {
                    let min_k = (0u64..)
                        .map(BigUint::from)
                        .find(|k| !xs.contains(k))
                        .unwrap();
                    MayoEvidence::ExactMin(min_k)
                } else {
                    MayoEvidence::Unknown
                };
                results[idx] = Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany(
                    mayo_ev,
                )));
                continue;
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
                                NotUniqueReason::MultipleSolutions(a, b, true),
                            )),
                            _ => Some(Decision::NotUnique(NotUniqueReason::SmtNotUnique(Some(k1)))),
                        }
                    }
                };
            }
        }
    }

    results
}
