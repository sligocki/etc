//! Port of Lean kernel-verified deciders (Rounds 11–30) plus exact quadratic
//! and simple-formula solvers for Rust.
//!
//! All polynomial arithmetic uses checked `i128` operations; any overflow
//! conservatively returns `None` (no unsoundness).

use std::collections::{BTreeMap, BTreeSet};

use crate::decider::{Decision, NotUniqueReason};
use crate::formula::{Formula, Term};

/// Sparse multivariate polynomial over up to 5 de Bruijn level variables:
/// `0 = x`, `1 = y1`, `2 = y2`, `3 = y3`, `4 = y4`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MPoly {
    /// Map from exponent vector `[e0, e1, e2, e3, e4]` to nonzero `i128` coeff.
    pub terms: BTreeMap<[u8; 5], i128>,
}

impl MPoly {
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    pub fn constant(c: i128) -> Self {
        let mut terms = BTreeMap::new();
        if c != 0 {
            terms.insert([0; 5], c);
        }
        Self { terms }
    }

    pub fn var(v: usize) -> Option<Self> {
        if v >= 5 {
            return None;
        }
        let mut exp = [0u8; 5];
        exp[v] = 1;
        let mut terms = BTreeMap::new();
        terms.insert(exp, 1);
        Some(Self { terms })
    }

    pub fn from_term(t: &Term) -> Option<Self> {
        match t {
            Term::Zero => Some(Self::zero()),
            Term::Var(v) => Self::var(*v as usize),
            Term::Succ(u) => Self::from_term(u)?.add(&Self::constant(1)),
            Term::Add(a, b) => Self::from_term(a)?.add(&Self::from_term(b)?),
            Term::Mul(a, b) => Self::from_term(a)?.mul(&Self::from_term(b)?),
        }
    }

    pub fn diff_terms(a: &Term, b: &Term) -> Option<Self> {
        Self::from_term(a)?.sub(&Self::from_term(b)?)
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn as_const(&self) -> Option<i128> {
        if self.terms.is_empty() {
            Some(0)
        } else if self.terms.len() == 1 {
            self.terms.get(&[0; 5]).copied()
        } else {
            None
        }
    }

    pub fn neg(&self) -> Option<Self> {
        let mut terms = BTreeMap::new();
        for (&e, &c) in &self.terms {
            terms.insert(e, c.checked_neg()?);
        }
        Some(Self { terms })
    }

    pub fn add(&self, other: &Self) -> Option<Self> {
        let mut terms = self.terms.clone();
        for (&e, &c) in &other.terms {
            let cur = terms.get(&e).copied().unwrap_or(0);
            let sum = cur.checked_add(c)?;
            if sum == 0 {
                terms.remove(&e);
            } else {
                terms.insert(e, sum);
            }
        }
        Some(Self { terms })
    }

    pub fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg()?)
    }

    pub fn scale(&self, s: i128) -> Option<Self> {
        if s == 0 {
            return Some(Self::zero());
        }
        let mut terms = BTreeMap::new();
        for (&e, &c) in &self.terms {
            terms.insert(e, c.checked_mul(s)?);
        }
        Some(Self { terms })
    }

    pub fn mul(&self, other: &Self) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::zero());
        }
        let mut terms: BTreeMap<[u8; 5], i128> = BTreeMap::new();
        for (&e1, &c1) in &self.terms {
            for (&e2, &c2) in &other.terms {
                let mut e = [0u8; 5];
                for i in 0..5 {
                    e[i] = e1[i].checked_add(e2[i])?;
                }
                let prod = c1.checked_mul(c2)?;
                let cur = terms.get(&e).copied().unwrap_or(0);
                let sum = cur.checked_add(prod)?;
                if sum == 0 {
                    terms.remove(&e);
                } else {
                    terms.insert(e, sum);
                }
            }
        }
        if terms.len() > 256 {
            return None;
        }
        Some(Self { terms })
    }

    pub fn pow(&self, exp: u8) -> Option<Self> {
        let mut acc = Self::constant(1);
        for _ in 0..exp {
            acc = acc.mul(self)?;
        }
        Some(acc)
    }

    pub fn deg(&self, var: usize) -> u8 {
        self.terms.keys().map(|e| e[var]).max().unwrap_or(0)
    }

    pub fn coeff_of(&self, var: usize, d: u8) -> Self {
        let mut terms = BTreeMap::new();
        for (&e, &c) in &self.terms {
            if e[var] == d {
                let mut e2 = e;
                e2[var] = 0;
                terms.insert(e2, c);
            }
        }
        Self { terms }
    }

    pub fn eval(&self, vals: &[i128; 5]) -> Option<i128> {
        let mut sum = 0i128;
        for (&e, &c) in &self.terms {
            let mut term = c;
            for i in 0..5 {
                for _ in 0..e[i] {
                    term = term.checked_mul(vals[i])?;
                }
            }
            sum = sum.checked_add(term)?;
        }
        Some(sum)
    }

    pub fn subst_const(&self, var: usize, val: i128) -> Option<Self> {
        let mut terms: BTreeMap<[u8; 5], i128> = BTreeMap::new();
        for (&e, &c) in &self.terms {
            let mut coeff = c;
            for _ in 0..e[var] {
                coeff = coeff.checked_mul(val)?;
            }
            if coeff == 0 {
                continue;
            }
            let mut e2 = e;
            e2[var] = 0;
            let cur = terms.get(&e2).copied().unwrap_or(0);
            let sum = cur.checked_add(coeff)?;
            if sum == 0 {
                terms.remove(&e2);
            } else {
                terms.insert(e2, sum);
            }
        }
        Some(Self { terms })
    }

    pub fn subst_var(&self, var: usize, repl: &Self) -> Option<Self> {
        let d = self.deg(var);
        if d == 0 {
            return Some(self.clone());
        }
        let mut powers = Vec::with_capacity(d as usize + 1);
        powers.push(Self::constant(1));
        for _ in 0..d {
            let next = powers.last().unwrap().mul(repl)?;
            powers.push(next);
        }
        let mut acc = Self::zero();
        for k in 0..=d {
            let ck = self.coeff_of(var, k);
            if !ck.is_zero() {
                acc = acc.add(&ck.mul(&powers[k as usize])?)?;
            }
        }
        Some(acc)
    }

    /// Replace `var` with `var + k`.
    pub fn shift_var(&self, var: usize, k: i128) -> Option<Self> {
        let repl = Self::var(var)?.add(&Self::constant(k))?;
        self.subst_var(var, &repl)
    }

    /// Strictly positive for all `N^5`: constant term > 0 and all coeffs >= 0.
    pub fn is_all_pos_nat(&self) -> bool {
        let c0 = self.terms.get(&[0; 5]).copied().unwrap_or(0);
        c0 > 0 && self.terms.values().all(|&c| c >= 0)
    }

    /// Strictly negative for all `N^5`: constant term < 0 and all coeffs <= 0.
    pub fn is_all_neg_nat(&self) -> bool {
        let c0 = self.terms.get(&[0; 5]).copied().unwrap_or(0);
        c0 < 0 && self.terms.values().all(|&c| c <= 0)
    }

    pub fn is_all_nonneg_nat(&self) -> bool {
        self.terms.values().all(|&c| c >= 0)
    }

    pub fn no_nat_root_sign(&self) -> bool {
        self.is_all_pos_nat() || self.is_all_neg_nat()
    }

    /// If `self = c0 + (±1) * var`, returns `q` such that `self = 0 ↔ var = q`.
    pub fn linear_unit_sol(&self, var: usize) -> Option<Self> {
        if self.deg(var) != 1 {
            return None;
        }
        let c1 = self.coeff_of(var, 1).as_const()?;
        let c0 = self.coeff_of(var, 0);
        match c1 {
            1 => c0.neg(),
            -1 => Some(c0),
            _ => None,
        }
    }

    /// Checks whether `self = c0 + c1 * var` has a non-negative `Nat` root `var`
    /// for EVERY assignment to the remaining variables in `N`, via exact monomial division.
    pub fn monom_lin_sol_exists(&self, var: usize) -> bool {
        if self.deg(var) != 1 {
            return false;
        }
        let c1 = self.coeff_of(var, 1);
        if c1.terms.len() != 1 {
            return false;
        }
        let (&e1, &a1) = c1.terms.iter().next().unwrap();
        let c0 = self.coeff_of(var, 0);
        // We need `var = -c0 / c1 >= 0` for all Nat values of other vars.
        // If `e1 == [0; 5]`: constant divisor `a1`!
        for (&e0, &a0) in &c0.terms {
            // Every exponent in `e0` must be >= `e1`, and `a1 | (-a0)` with `(-a0) / a1 >= 0`.
            for i in 0..5 {
                if e0[i] < e1[i] {
                    return false;
                }
            }
            let neg_a0 = match a0.checked_neg() {
                Some(v) => v,
                None => return false,
            };
            if neg_a0 % a1 != 0 || neg_a0 / a1 < 0 {
                return false;
            }
        }
        true
    }

    /// Convert univariate polynomial in `var` to dense `Vec<i128>` (trimmed).
    pub fn to_univar(&self, var: usize) -> Option<Vec<i128>> {
        let mut max_d = 0usize;
        for &e in self.terms.keys() {
            for i in 0..5 {
                if i != var && e[i] != 0 {
                    return None;
                }
            }
            max_d = max_d.max(e[var] as usize);
        }
        let mut coeffs = vec![0i128; max_d + 1];
        for (&e, &c) in &self.terms {
            coeffs[e[var] as usize] = c;
        }
        while coeffs.last() == Some(&0) {
            coeffs.pop();
        }
        Some(coeffs)
    }

    /// Modular obstruction over `active_vars` (at most 3 vars) for moduli `mods`.
    pub fn mod_unsat(&self, active_vars: &[usize], mods: &[i128]) -> bool {
        if active_vars.len() > 3 {
            return false;
        }
        for &m in mods {
            if m <= 1 {
                continue;
            }
            let mut has_root = false;
            let mut vals = [0i128; 5];
            match active_vars.len() {
                0 => {
                    if let Some(v) = self.eval(&vals) {
                        if v.rem_euclid(m) == 0 {
                            has_root = true;
                        }
                    } else {
                        has_root = true;
                    }
                }
                1 => {
                    let v0 = active_vars[0];
                    for a in 0..m {
                        vals[v0] = a;
                        match self.eval(&vals) {
                            Some(v) if v.rem_euclid(m) != 0 => {}
                            _ => {
                                has_root = true;
                                break;
                            }
                        }
                    }
                }
                2 => {
                    let (v0, v1) = (active_vars[0], active_vars[1]);
                    'outer2: for a in 0..m {
                        vals[v0] = a;
                        for b in 0..m {
                            vals[v1] = b;
                            match self.eval(&vals) {
                                Some(v) if v.rem_euclid(m) != 0 => {}
                                _ => {
                                    has_root = true;
                                    break 'outer2;
                                }
                            }
                        }
                    }
                }
                3 => {
                    if m > 9 {
                        continue;
                    }
                    let (v0, v1, v2) = (active_vars[0], active_vars[1], active_vars[2]);
                    'outer3: for a in 0..m {
                        vals[v0] = a;
                        for b in 0..m {
                            vals[v1] = b;
                            for c in 0..m {
                                vals[v2] = c;
                                match self.eval(&vals) {
                                    Some(v) if v.rem_euclid(m) != 0 => {}
                                    _ => {
                                        has_root = true;
                                        break 'outer3;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => return false,
            }
            if !has_root {
                return true;
            }
        }
        false
    }
}

// ---------------------------------------------------------------------------
// Univariate helpers (exact Nat roots, exact polynomial square root, sign)
// ---------------------------------------------------------------------------

pub fn ueval(p: &[i128], x: i128) -> Option<i128> {
    let mut acc = 0i128;
    for &c in p.iter().rev() {
        acc = acc.checked_mul(x)?.checked_add(c)?;
    }
    Some(acc)
}

fn uadd(a: &[i128], b: &[i128]) -> Option<Vec<i128>> {
    let n = a.len().max(b.len());
    let mut out = vec![0i128; n];
    for i in 0..n {
        let ca = a.get(i).copied().unwrap_or(0);
        let cb = b.get(i).copied().unwrap_or(0);
        out[i] = ca.checked_add(cb)?;
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    Some(out)
}

fn usub(a: &[i128], b: &[i128]) -> Option<Vec<i128>> {
    let nb: Option<Vec<i128>> = b.iter().map(|&c| c.checked_neg()).collect();
    uadd(a, &nb?)
}

fn umul(a: &[i128], b: &[i128]) -> Option<Vec<i128>> {
    if a.is_empty() || b.is_empty() {
        return Some(vec![]);
    }
    let mut out = vec![0i128; a.len() + b.len() - 1];
    for (i, &ca) in a.iter().enumerate() {
        for (j, &cb) in b.iter().enumerate() {
            out[i + j] = out[i + j].checked_add(ca.checked_mul(cb)?)?;
        }
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    Some(out)
}

/// Integer square root if exact, else `None`.
fn isqrt_exact(n: i128) -> Option<i128> {
    if n < 0 {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    let mut r = (n as f64).sqrt() as i128;
    while r.checked_mul(r).map_or(false, |sq| sq < n) {
        r += 1;
    }
    while r > 0 && r.checked_mul(r).map_or(true, |sq| sq > n) {
        r -= 1;
    }
    if r.checked_mul(r) == Some(n) {
        Some(r)
    } else {
        None
    }
}

/// Exact polynomial square root `q` with `q * q == p` (and leading coeff > 0).
fn upoly_exact_sqrt(p: &[i128]) -> Option<Vec<i128>> {
    if p.is_empty() {
        return Some(vec![]);
    }
    let deg = p.len() - 1;
    if deg % 2 != 0 {
        return None;
    }
    let half = deg / 2;
    let lead = isqrt_exact(p[deg])?;
    if lead == 0 {
        return None;
    }
    let mut q = vec![0i128; half + 1];
    q[half] = lead;
    for k in (0..half).rev() {
        // Coeff of x^(half + k) in q^2 is 2 * q[half] * q[k] + sum_{i+j=half+k, i,j > k} q[i]*q[j]
        let mut s = 0i128;
        for i in (k + 1)..half {
            let j = half + k - i;
            if j > k && j < half {
                s = s.checked_add(q[i].checked_mul(q[j])?)?;
            }
        }
        let rem = p[half + k].checked_sub(s)?;
        let denom = 2i128.checked_mul(lead)?;
        if rem % denom != 0 {
            return None;
        }
        q[k] = rem / denom;
    }
    // Verify q * q == p!
    if umul(&q, &q)? == p {
        Some(q)
    } else {
        None
    }
}

/// Exact `Nat` roots of a nonzero univariate polynomial `p(x) = 0` via Cauchy bound.
pub fn upoly_exact_nat_roots(p: &[i128]) -> Option<BTreeSet<u128>> {
    if p.is_empty() {
        return None; // identically zero -> infinite roots
    }
    let lead = *p.last()?;
    let lead_abs = lead.checked_abs()?;
    let max_other = p[..p.len() - 1]
        .iter()
        .map(|c| c.checked_abs())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max()
        .unwrap_or(0);
    // Cauchy bound: all roots satisfy |x| <= floor(max_other / lead_abs) + 1
    let bound = (max_other / lead_abs).checked_add(1)?;
    if bound > 100_000 {
        return None;
    }
    let mut roots = BTreeSet::new();
    for x in 0..=bound {
        if ueval(p, x)? == 0 {
            roots.insert(x as u128);
        }
    }
    Some(roots)
}

/// Exact set of `x ∈ N` where `p(x) >= 0`: returns `(is_cofinite, set)`.
/// If `is_cofinite == false`, returns `Finite(set)`; if `true`, returns `Cofinite(excluded)`.
pub fn upoly_nonneg_set(p: &[i128]) -> Option<(bool, BTreeSet<u128>)> {
    if p.is_empty() {
        return Some((true, BTreeSet::new())); // 0 >= 0 everywhere
    }
    let lead = *p.last()?;
    let lead_abs = lead.checked_abs()?;
    let max_other = p[..p.len() - 1]
        .iter()
        .map(|c| c.checked_abs())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .max()
        .unwrap_or(0);
    let bound = (max_other / lead_abs).checked_add(1)?;
    if bound > 100_000 {
        return None;
    }
    if lead > 0 {
        // For all x > bound, p(x) > 0, so cofinite!
        let mut excl = BTreeSet::new();
        for x in 0..=bound {
            if ueval(p, x)? < 0 {
                excl.insert(x as u128);
            }
        }
        Some((true, excl))
    } else {
        // For all x > bound, p(x) < 0, so finite!
        let mut sols = BTreeSet::new();
        for x in 0..=bound {
            if ueval(p, x)? >= 0 {
                sols.insert(x as u128);
            }
        }
        Some((false, sols))
    }
}

/// Enumerate all positive divisors of `n > 0` (for `n <= 10^9`).
fn positive_divisors(n: u64) -> Option<Vec<u64>> {
    if n == 0 || n > 1_000_000_000 {
        return None;
    }
    let mut small = Vec::new();
    let mut large = Vec::new();
    let mut d = 1u64;
    while d * d <= n {
        if n % d == 0 {
            small.push(d);
            if d * d != n {
                large.push(n / d);
            }
        }
        d += 1;
    }
    large.reverse();
    small.extend(large);
    Some(small)
}

// ---------------------------------------------------------------------------
// Part A: Exact Bivariate Quadratic & Linear-Neq SolutionSet Solvers
// ---------------------------------------------------------------------------

/// Exact `SolutionSet` representation `(is_cofinite, set)` for `∃y1. lhs = rhs`.
/// - `Some((false, sols))` means exact `Finite(sols)`
/// - `Some((true, excl))` means exact `Cofinite(excl)` (`N \ excl`)
pub fn solve_exists_quad_bivar_exact(lhs: &Term, rhs: &Term) -> Option<(bool, BTreeSet<u128>)> {
    let diff = MPoly::diff_terms(lhs, rhs)?;
    solve_exists_quad_bivar_exact_mpoly(&diff)
}

fn solve_exists_quad_bivar_exact_mpoly(diff: &MPoly) -> Option<(bool, BTreeSet<u128>)> {
    // Must only involve x (0) and y1 (1)
    for &e in diff.terms.keys() {
        if e[2] != 0 || e[3] != 0 || e[4] != 0 {
            return None;
        }
    }
    if diff.deg(1) != 2 {
        return None;
    }
    let a = diff.coeff_of(1, 2).as_const()?;
    if a == 0 {
        return None;
    }
    let b = diff.coeff_of(1, 1).to_univar(0)?;
    let c = diff.coeff_of(1, 0).to_univar(0)?;
    // Δ(x) = b(x)^2 - 4 * a * c(x)
    let b2 = umul(&b, &b)?;
    let ac4: Option<Vec<i128>> = c.iter().map(|&v| v.checked_mul(4)?.checked_mul(a)).collect();
    let delta = usub(&b2, &ac4?)?;

    // Helper: check if a concrete `x` has a Nat root `y1`.
    let has_y_at = |x: i128| -> Option<bool> {
        let dv = ueval(&delta, x)?;
        let s = match isqrt_exact(dv) {
            Some(v) => v,
            None => return Some(false),
        };
        let bv = ueval(&b, x)?;
        let denom = 2i128.checked_mul(a)?;
        for sign in [-1i128, 1i128] {
            let num = bv.checked_neg()?.checked_add(sign.checked_mul(s)?)?;
            if num % denom == 0 && num / denom >= 0 {
                return Some(true);
            }
        }
        Some(false)
    };

    // Case 1: Δ(x) < 0 for all x > bound (i.e. `upoly_nonneg_set(&delta)` is Finite!)
    if let Some((false, cand_xs)) = upoly_nonneg_set(&delta) {
        let mut sols = BTreeSet::new();
        for x in cand_xs {
            if has_y_at(x as i128)? {
                sols.insert(x);
            }
        }
        return Some((false, sols));
    }

    // Case 2: Δ(x) = q(x)^2 is a perfect square polynomial!
    if let Some(q) = upoly_exact_sqrt(&delta) {
        // Two candidate rational roots: y(x) = (-b(x) ± q(x)) / (2a).
        let denom = 2i128.checked_mul(a)?;
        let (denom_pos, sign_flip) = if denom > 0 { (denom, 1i128) } else { (denom.checked_neg()?, -1i128) };
        let neg_b: Vec<i128> = b.iter().map(|&v| v.checked_neg()).collect::<Option<_>>()?;
        let num1: Vec<i128> = uadd(&neg_b, &q)?
            .into_iter()
            .map(|v| v.checked_mul(sign_flip))
            .collect::<Option<_>>()?;
        let num2: Vec<i128> = usub(&neg_b, &q)?
            .into_iter()
            .map(|v| v.checked_mul(sign_flip))
            .collect::<Option<_>>()?;

        // Check if either root is always divisible by `denom_pos` and >= 0 for all large x!
        let mut root_sets: Vec<(bool, BTreeSet<u128>)> = Vec::new();
        for num in [&num1, &num2] {
            let always_div = (0..denom_pos).all(|r| {
                ueval(num, r).map_or(false, |v| v.rem_euclid(denom_pos) == 0)
            });
            if !always_div {
                // Only handle if `num` has finitely many nonneg x
                if let Some((false, xs)) = upoly_nonneg_set(num) {
                    let mut sols = BTreeSet::new();
                    for x in xs {
                        let v = ueval(num, x as i128)?;
                        if v >= 0 && v % denom_pos == 0 {
                            sols.insert(x);
                        }
                    }
                    root_sets.push((false, sols));
                } else {
                    return None;
                }
            } else {
                root_sets.push(upoly_nonneg_set(num)?);
            }
        }
        // Union of the two root sets
        let res = match (&root_sets[0], &root_sets[1]) {
            ((false, s1), (false, s2)) => (false, s1.union(s2).copied().collect()),
            ((true, e1), (true, e2)) => (true, e1.intersection(e2).copied().collect()),
            ((true, e), (false, s)) | ((false, s), (true, e)) => {
                (true, e.difference(s).copied().collect())
            }
        };
        return Some(res);
    }

    // Case 3: Δ(x) = A*x^2 + B*x + C with A = u^2 > 0 and K = B^2 - 4*A*C != 0!
    // Then 4*A*Δ(x) = (2*A*x + B)^2 - K = (2*u*z)^2, so (2*A*x + B - 2*u*z)(2*A*x + B + 2*u*z) = K!
    if delta.len() == 3 {
        let cap_c = delta[0];
        let cap_b = delta[1];
        let cap_a = delta[2];
        if let Some(u) = isqrt_exact(cap_a) {
            if u > 0 {
                let k = cap_b
                    .checked_mul(cap_b)?
                    .checked_sub(4i128.checked_mul(cap_a)?.checked_mul(cap_c)?)?;
                if k != 0 {
                    let k_abs = k.checked_abs()?;
                    if let Ok(k_u64) = u64::try_from(k_abs) {
                        if let Some(divs) = positive_divisors(k_u64) {
                            let mut sols = BTreeSet::new();
                            let two_a = 2i128.checked_mul(cap_a)?;
                            for d_u64 in divs {
                                for sgn in [-1i128, 1i128] {
                                    let d1 = sgn * (d_u64 as i128);
                                    let d2 = k / d1;
                                    let sum = d1.checked_add(d2)?;
                                    if sum % 2 != 0 {
                                        continue;
                                    }
                                    let lhs_2ax_b = sum / 2;
                                    let num_x = lhs_2ax_b.checked_sub(cap_b)?;
                                    if num_x % two_a == 0 {
                                        let x = num_x / two_a;
                                        if x >= 0 && has_y_at(x)? {
                                            sols.insert(x as u128);
                                        }
                                    }
                                }
                            }
                            return Some((false, sols));
                        }
                    }
                }
            }
        }
    }

    None
}

/// Exact `SolutionSet` for `∃y1. (¬(a1 = b1) ∧ a2 = b2)` (or swapped) when `a2 = b2`
/// is linear in `y1` with coeff `±1` (`y1 = q(x)`).
pub fn solve_exists_neq_and_eq_lin_y_exact(
    a1: &Term,
    b1: &Term,
    a2: &Term,
    b2: &Term,
) -> Option<(bool, BTreeSet<u128>)> {
    let d1 = MPoly::diff_terms(a1, b1)?;
    let d2 = MPoly::diff_terms(a2, b2)?;
    for p in [&d1, &d2] {
        for &e in p.terms.keys() {
            if e[2] != 0 || e[3] != 0 || e[4] != 0 {
                return None;
            }
        }
    }
    let q = d2.linear_unit_sol(1)?;
    let q_uni = q.to_univar(0)?;
    let (q_cof, q_set) = upoly_nonneg_set(&q_uni)?;
    let p1 = d1.subst_var(1, &q)?;
    let p1_uni = p1.to_univar(0)?;
    if p1_uni.is_empty() {
        // a1(x, q(x)) == b1(x, q(x)) identically -> neq is NEVER satisfied!
        return Some((false, BTreeSet::new()));
    }
    let p1_roots = upoly_exact_nat_roots(&p1_uni)?;
    // We want `{x | q(x) >= 0} ∩ (N \ p1_roots)`
    if q_cof {
        Some((true, q_set.union(&p1_roots).copied().collect()))
    } else {
        Some((false, q_set.difference(&p1_roots).copied().collect()))
    }
}

/// Exact congruence constraint from `¬(∃y1. c * y1 + r = x)` (with `c >= 2, r >= 0`):
/// returns `Some((c, r))` meaning `¬(∃y1...)` holds IFF `x < r || x % c != r % c`.
pub fn extract_neg_congruence_x(f: &Formula) -> Option<(u128, u128)> {
    let Formula::Not(inner) = f else {
        return None;
    };
    let Formula::Exists(body) = inner.as_ref() else {
        return None;
    };
    let Formula::Eq(a, b) = body.as_ref() else {
        return None;
    };
    let d = MPoly::diff_terms(a, b)?;
    for &e in d.terms.keys() {
        if e[2] != 0 || e[3] != 0 || e[4] != 0 {
            return None;
        }
    }
    let q = d.linear_unit_sol(0)?; // x = q(y1)
    let q_uni = q.to_univar(1)?;
    if q_uni.len() != 2 {
        return None;
    }
    let r = q_uni[0];
    let c = q_uni[1];
    if c >= 2 && r >= 0 {
        Some((c as u128, r as u128))
    } else {
        None
    }
}

/// Check if `∃y1. a(x, y1) = b(x, y1)` is impossible for ALL `x` with `x % c != r % c`.
pub fn exists_eq_forces_congruence_x(a: &Term, b: &Term, c: u128, r: u128) -> bool {
    if c < 2 || c > 32 {
        return false;
    }
    let Some(d) = MPoly::diff_terms(a, b) else {
        return false;
    };
    for &e in d.terms.keys() {
        if e[2] != 0 || e[3] != 0 || e[4] != 0 {
            return false;
        }
    }
    let m = c as i128;
    let r_mod = (r % c) as i128;
    for xm in 0..m {
        if xm == r_mod {
            continue;
        }
        for ym in 0..m {
            let vals = [xm, ym, 0, 0, 0];
            match d.eval(&vals) {
                Some(v) if v.rem_euclid(m) != 0 => {}
                _ => return false,
            }
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Part B: Post-simplify prenexing + Lean Rounds 11–30 Deciders
// ---------------------------------------------------------------------------

/// Shift all variable levels >= `from` up by 1.
fn shift_term_levels(t: &Term, from: u8) -> Term {
    match t {
        Term::Zero => Term::Zero,
        Term::Var(v) => Term::Var(if *v >= from { *v + 1 } else { *v }),
        Term::Succ(u) => Term::succ(shift_term_levels(u, from)),
        Term::Add(a, b) => Term::add(shift_term_levels(a, from), shift_term_levels(b, from)),
        Term::Mul(a, b) => Term::mul(shift_term_levels(a, from), shift_term_levels(b, from)),
    }
}

fn shift_formula_levels(f: &Formula, from: u8) -> Formula {
    match f {
        Formula::Eq(a, b) => Formula::eq(shift_term_levels(a, from), shift_term_levels(b, from)),
        Formula::Not(g) => Formula::not(shift_formula_levels(g, from)),
        Formula::And(a, b) => Formula::and(
            shift_formula_levels(a, from),
            shift_formula_levels(b, from),
        ),
        Formula::Exists(g) => Formula::exists(shift_formula_levels(g, from)),
    }
}

/// Pull `∃` out of `∧` (preserving de Bruijn levels cleanly!).
fn prenex_and(f: &Formula, depth: u8, fuel: u8) -> Formula {
    if fuel == 0 {
        return f.clone();
    }
    match f {
        Formula::Eq(_, _) => f.clone(),
        Formula::Not(g) => Formula::not(prenex_and(g, depth, fuel - 1)),
        Formula::Exists(g) => Formula::exists(prenex_and(g, depth + 1, fuel - 1)),
        Formula::And(a, b) => {
            let a1 = prenex_and(a, depth, fuel - 1);
            let b1 = prenex_and(b, depth, fuel - 1);
            match (a1, b1) {
                (Formula::Exists(a_body), b1) => {
                    // `a_body` uses level `depth+1` for its bound var; shift `b1`'s levels >= `depth+1` up by 1!
                    let b_shifted = shift_formula_levels(&b1, depth + 1);
                    Formula::exists(prenex_and(
                        &Formula::and(*a_body, b_shifted),
                        depth + 1,
                        fuel - 1,
                    ))
                }
                (a1, Formula::Exists(b_body)) => {
                    let a_shifted = shift_formula_levels(&a1, depth + 1);
                    Formula::exists(prenex_and(
                        &Formula::and(a_shifted, *b_body),
                        depth + 1,
                        fuel - 1,
                    ))
                }
                (a1, b1) => Formula::and(a1, b1),
            }
        }
    }
}

/// Check if an `MPoly` in `(u, v)` has no Nat root via sign, mod, or `0/1/≥2` split.
fn biv_unsat_split012(p: &MPoly, u: usize, v: usize) -> bool {
    if p.no_nat_root_sign() || p.mod_unsat(&[u, v], &[2, 3, 4, 5, 7, 8, 9]) {
        return true;
    }
    // Split u ∈ {0, 1, ≥2}
    if let (Some(p0), Some(p1), Some(p2)) = (p.subst_const(u, 0), p.subst_const(u, 1), p.shift_var(u, 2)) {
        let ok0 = p0.no_nat_root_sign() || p0.mod_unsat(&[v], &[2, 3, 4, 5, 7, 8]);
        let ok1 = p1.no_nat_root_sign() || p1.mod_unsat(&[v], &[2, 3, 4, 5, 7, 8]);
        if ok0 && ok1 && p2.no_nat_root_sign() {
            return true;
        }
    }
    // Split v ∈ {0, 1, ≥2}
    if let (Some(p0), Some(p1), Some(p2)) = (p.subst_const(v, 0), p.subst_const(v, 1), p.shift_var(v, 2)) {
        let ok0 = p0.no_nat_root_sign() || p0.mod_unsat(&[u], &[2, 3, 4, 5, 7, 8]);
        let ok1 = p1.no_nat_root_sign() || p1.mod_unsat(&[u], &[2, 3, 4, 5, 7, 8]);
        if ok0 && ok1 && p2.no_nat_root_sign() {
            return true;
        }
    }
    false
}

/// Check if a `TriPoly` (in `v0, v1, v2`) has no Nat root via sign, mod, `0/1/≥2`, 2×2, or cmp split.
fn tri_unsat_split(p: &MPoly, v0: usize, v1: usize, v2: usize) -> bool {
    if p.no_nat_root_sign() || p.mod_unsat(&[v0, v1, v2], &[2, 3, 4, 5, 7, 8, 9]) {
        return true;
    }
    for (a, b, c) in [(v0, v1, v2), (v1, v0, v2), (v2, v0, v1)] {
        if let (Some(p0), Some(p1), Some(p2)) = (p.subst_const(a, 0), p.subst_const(a, 1), p.shift_var(a, 2)) {
            if biv_unsat_split012(&p0, b, c) && biv_unsat_split012(&p1, b, c) && p2.no_nat_root_sign() {
                return true;
            }
        }
    }
    // 2x2 split on (a, b) ∈ {0, ≥1}²
    for (a, b, c) in [(v0, v1, v2), (v0, v2, v1), (v1, v2, v0)] {
        if let (Some(p00), Some(p01), Some(p10), Some(p11)) = (
            p.subst_const(a, 0).and_then(|q| q.subst_const(b, 0)),
            p.subst_const(a, 0).and_then(|q| q.shift_var(b, 1)),
            p.shift_var(a, 1).and_then(|q| q.subst_const(b, 0)),
            p.shift_var(a, 1).and_then(|q| q.shift_var(b, 1)),
        ) {
            if (p00.no_nat_root_sign() || p00.mod_unsat(&[c], &[2, 3, 4, 5]))
                && biv_unsat_split012(&p01, b, c)
                && biv_unsat_split012(&p10, a, c)
                && p11.no_nat_root_sign()
            {
                return true;
            }
        }
    }
    // Comparison split on (v1, v0): `v1 <= v0` (`v0 = v1 + d`), `v1 = v0 + 1`, `v1 >= v0 + 2` (`v1 = v0 + d + 2`)
    // (kills `(y1+y2)(y1 - x - 1) = x + 1`, `(y1*y2)(y1 - x - 1) = x + 1`, etc.!)
    for (a, b, c) in [(v0, v1, v2), (v1, v0, v2), (v0, v2, v1)] {
        if let (Some(pa), Some(pb)) = (MPoly::var(a), MPoly::var(b)) {
            if let (Some(ab), Some(a1), Some(ab2)) = (
                pa.add(&pb),
                pa.add(&MPoly::constant(1)),
                pa.add(&pb).and_then(|s| s.add(&MPoly::constant(2))),
            ) {
                if let (Some(b_le), Some(b_eq1), Some(b_ge2)) = (
                    p.subst_var(a, &ab),
                    p.subst_var(b, &a1),
                    p.subst_var(b, &ab2),
                ) {
                    let ok_le = b_le.no_nat_root_sign();
                    let ok_eq1 = b_eq1.no_nat_root_sign() || biv_unsat_split012(&b_eq1, a, c);
                    let ok_ge2 = b_ge2.no_nat_root_sign()
                        || (b_ge2.subst_const(c, 0).map_or(false, |q| q.no_nat_root_sign())
                            && b_ge2.shift_var(c, 1).map_or(false, |q| q.no_nat_root_sign()));
                    if ok_le && ok_eq1 && ok_ge2 {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Check if `∀ u ∈ N, ∃ v ∈ N, p(u, v) == 0` (exact port of `bivAllUExV`).
fn biv_all_u_ex_v_core(p: &MPoly, u: usize, v: usize) -> bool {
    if p.is_zero() {
        return true;
    }
    if p.monom_lin_sol_exists(v) {
        return true;
    }
    // Linear in v with coeff ±2 and even nonneg RHS
    if p.deg(v) == 1 {
        if let Some(c1) = p.coeff_of(v, 1).as_const() {
            if c1 == 2 || c1 == -2 {
                let rhs = if c1 == 2 {
                    p.coeff_of(v, 0).neg()
                } else {
                    Some(p.coeff_of(v, 0))
                };
                if let Some(rhs) = rhs {
                    if let Some(uni) = rhs.to_univar(u) {
                        let nonneg = rhs.is_all_nonneg_nat()
                            || upoly_nonneg_set(&uni).map_or(false, |(cof, excl)| cof && excl.is_empty());
                        let even = ueval(&uni, 0).map_or(false, |v| v % 2 == 0)
                            && ueval(&uni, 1).map_or(false, |v| v % 2 == 0);
                        if nonneg && even {
                            return true;
                        }
                    }
                }
            }
        }
    }
    // Constant v ∈ 0..=4 or v = u + k (k ∈ 0..=3) or v = 2*u + k
    for c in 0..=4i128 {
        if p.subst_const(v, c).map_or(false, |q| q.is_zero()) {
            return true;
        }
    }
    if let Some(pu) = MPoly::var(u) {
        for k in 0..=3i128 {
            if let Some(repl) = pu.add(&MPoly::constant(k)) {
                if p.subst_var(v, &repl).map_or(false, |q| q.is_zero()) {
                    return true;
                }
            }
        }
        if let Some(u2) = pu.scale(2) {
            for k in 0..=2i128 {
                if let Some(repl) = u2.add(&MPoly::constant(k)) {
                    if p.subst_var(v, &repl).map_or(false, |q| q.is_zero()) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn biv_all_u_ex_v(p: &MPoly, u: usize, v: usize) -> bool {
    if biv_all_u_ex_v_core(p, u, v) {
        return true;
    }
    let has_v_at = |u0: i128| -> bool {
        (0..=8i128).any(|v0| {
            let mut vals = [0i128; 5];
            vals[u] = u0;
            vals[v] = v0;
            p.eval(&vals) == Some(0)
        })
    };
    if has_v_at(0) && p.shift_var(u, 1).map_or(false, |q| biv_all_u_ex_v_core(&q, u, v)) {
        return true;
    }
    if has_v_at(0)
        && has_v_at(1)
        && p.shift_var(u, 2).map_or(false, |q| biv_all_u_ex_v_core(&q, u, v))
    {
        return true;
    }
    false
}

/// Check if `∃(v2, v3) ∈ N²` solves `p(u, v1, v2, v3) == 0` for ALL `(u, v1) ∈ N²`.
/// Used for `∃y1 ¬∃y2 ∃y3. a = b` (`Unsat`) and `∃y1 ∃y2 ¬∃y3 ∃y4. a = b` (`Unsat`).
fn always_solvable_pair(p: &MPoly, free_vars: &[usize], w1: usize, w2: usize) -> bool {
    if p.is_zero() || p.monom_lin_sol_exists(w1) || p.monom_lin_sol_exists(w2) {
        return true;
    }
    // Build small candidate polynomials in `free_vars`
    let mut cands: Vec<MPoly> = vec![MPoly::constant(0), MPoly::constant(1), MPoly::constant(2)];
    for &fv in free_vars {
        if let Some(pv) = MPoly::var(fv) {
            cands.push(pv.clone());
            if let Some(p1) = pv.add(&MPoly::constant(1)) {
                cands.push(p1);
            }
            if let Some(p2) = pv.add(&MPoly::constant(2)) {
                cands.push(p2);
            }
        }
    }
    if free_vars.len() == 2 {
        if let (Some(va), Some(vb)) = (MPoly::var(free_vars[0]), MPoly::var(free_vars[1])) {
            if let Some(s) = va.add(&vb) {
                cands.push(s.clone());
                if let Some(s1) = s.add(&MPoly::constant(1)) {
                    cands.push(s1);
                }
            }
        }
    }
    // Substitute one of (w1, w2) with a candidate and check `monom_lin_sol_exists` on the other,
    // or check pair identity `p(w1 := c1, w2 := c2) == 0`!
    for c in &cands {
        if let Some(q) = p.subst_var(w1, c) {
            if q.is_zero() || q.monom_lin_sol_exists(w2) {
                return true;
            }
            for c2 in &cands {
                if q.subst_var(w2, c2).map_or(false, |r| r.is_zero()) {
                    return true;
                }
            }
        }
        if let Some(q) = p.subst_var(w2, c) {
            if q.is_zero() || q.monom_lin_sol_exists(w1) {
                return true;
            }
        }
    }
    // Sign-split: find two candidates cA, cB for w1 (or w2) giving linear unit sols `qA`, `qB`
    // such that `qA + qB` is all-nonneg on N (so max(qA, qB) >= 0 everywhere)!
    for (sub_v, sol_v) in [(w1, w2), (w2, w1)] {
        let mut unit_sols: Vec<MPoly> = Vec::new();
        for c in &cands {
            if let Some(q) = p.subst_var(sub_v, c).and_then(|r| r.linear_unit_sol(sol_v)) {
                if q.is_all_nonneg_nat() {
                    return true;
                }
                unit_sols.push(q);
            }
        }
        for i in 0..unit_sols.len() {
            for j in (i + 1)..unit_sols.len() {
                if let Some(sum) = unit_sols[i].add(&unit_sols[j]) {
                    if sum.is_all_nonneg_nat() {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Check `∃y1 ¬∃y2 ∃y3. a = b` → `Unsatisfiable` (with cmp-split `x ≤ y1` vs `y1 < x`).
fn decide_ex_not_ex_ex_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    // Direct always-solvable in (y2=2, y3=3) over (x=0, y1=1)
    if always_solvable_pair(&d, &[0, 1], 2, 3) {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    // Cmp-split 1: `y1 = x + d` (x <= y1) vs `x = y1 + d + 1` (y1 < x)
    let vx = MPoly::var(0)?;
    let vy1 = MPoly::var(1)?;
    let x_plus_y1 = vx.add(&vy1)?;
    let x_plus_y1_p1 = x_plus_y1.add(&MPoly::constant(1))?;

    if let (Some(b1), Some(b2)) = (d.subst_var(1, &x_plus_y1), d.subst_var(0, &x_plus_y1_p1)) {
        if always_solvable_pair(&b1, &[0, 1], 2, 3) && always_solvable_pair(&b2, &[0, 1], 2, 3) {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    // Cmp-split 2: `x = y1 + d` (y1 <= x) vs `y1 = x + d + 1` (x < y1)
    if let (Some(b1), Some(b2)) = (d.subst_var(0, &x_plus_y1), d.subst_var(1, &x_plus_y1_p1)) {
        if always_solvable_pair(&b1, &[0, 1], 2, 3) && always_solvable_pair(&b2, &[0, 1], 2, 3) {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    // 3-way cmp-split: `y1 = x`, `y1 = x + d + 1` (y1 > x), `x = y1 + d + 1` (x > y1)
    if let (Some(b_eq), Some(b_gt), Some(b_lt)) = (
        d.subst_var(1, &vx),
        d.subst_var(1, &x_plus_y1_p1),
        d.subst_var(0, &x_plus_y1_p1),
    ) {
        if always_solvable_pair(&b_eq, &[0], 2, 3)
            && always_solvable_pair(&b_gt, &[0, 1], 2, 3)
            && always_solvable_pair(&b_lt, &[0, 1], 2, 3)
        {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    // MultipleSolutions: find 2 distinct `x ∈ 0..=8` with some `y1 ∈ 0..=6` making `d(x, y1, y2, y3)` unsat!
    let mut wits = Vec::new();
    for x in 0..=8u128 {
        if let Some(dx) = d.subst_const(0, x as i128) {
            let ok = (0..=6i128).any(|y1| {
                dx.subst_const(1, y1)
                    .map_or(false, |dxy| biv_unsat_split012(&dxy, 2, 3))
            });
            if ok {
                wits.push(x);
                if wits.len() >= 2 {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        wits[0],
                        wits[1],
                        wits[0] == 0,
                    )));
                }
            }
        }
    }
    None
}

/// Check if `∃y2` makes `p(u, v, y2, y3) = 0` have NO `y3 ∈ N` root (overshoot in `y2`).
fn ex_y2_overshoot_unsat(p: &MPoly, u: usize, v: usize, y2: usize, y3: usize) -> bool {
    let mut cands: Vec<MPoly> = vec![MPoly::constant(0), MPoly::constant(1), MPoly::constant(2)];
    if let (Some(pu), Some(pv)) = (MPoly::var(u), MPoly::var(v)) {
        let su = pu.add(&MPoly::constant(1));
        let sv = pv.add(&MPoly::constant(1));
        cands.push(pu.clone());
        cands.push(pv.clone());
        if let Some(ref s) = su {
            cands.push(s.clone());
            if let Some(s3) = pu.add(&MPoly::constant(3)) {
                cands.push(s3);
            }
        }
        if let Some(ref s) = sv {
            cands.push(s.clone());
            if let Some(s3) = pv.add(&MPoly::constant(3)) {
                cands.push(s3);
            }
        }
        if let Some(uv) = pu.add(&pv) {
            cands.push(uv.clone());
            if let Some(uv1) = uv.add(&MPoly::constant(1)) {
                cands.push(uv1);
            }
        }
        if let (Some(s1), Some(s2)) = (&su, &sv) {
            if let Some(prod) = s1.mul(s2) {
                cands.push(prod);
            }
        }
    }
    for c in &cands {
        if let Some(q) = p.subst_var(y2, c) {
            if q.no_nat_root_sign() || q.mod_unsat(&[u, v, y3], &[2, 3, 4, 5, 7, 8]) {
                return true;
            }
            // Also check `y3 = 0` unsat and `y3 >= 1` unsat
            if let (Some(q0), Some(q1)) = (q.subst_const(y3, 0), q.shift_var(y3, 1)) {
                if biv_unsat_split012(&q0, u, v) && q1.no_nat_root_sign() {
                    return true;
                }
            }
        }
    }
    false
}

/// Check `∃y1 ¬∃y2 ¬∃y3. a = b` → `Unsatisfiable` (overshoot + cmp split + 2-ratio `2a^2 = b^2`).
fn decide_ex_not_ex_not_ex_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    if ex_y2_overshoot_unsat(&d, 0, 1, 2, 3) {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    // Cmp-split on (x, y1)
    let vx = MPoly::var(0)?;
    let vy1 = MPoly::var(1)?;
    let x_plus_y1 = vx.add(&vy1)?;
    let x_plus_y1_p1 = x_plus_y1.add(&MPoly::constant(1))?;
    if let (Some(b1), Some(b2)) = (d.subst_var(1, &x_plus_y1), d.subst_var(0, &x_plus_y1_p1)) {
        if ex_y2_overshoot_unsat(&b1, 0, 1, 2, 3) && ex_y2_overshoot_unsat(&b2, 0, 1, 2, 3) {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    if let (Some(b1), Some(b2)) = (d.subst_var(0, &x_plus_y1), d.subst_var(1, &x_plus_y1_p1)) {
        if ex_y2_overshoot_unsat(&b1, 0, 1, 2, 3) && ex_y2_overshoot_unsat(&b2, 0, 1, 2, 3) {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    // 2-ratio: `d = A(x, y1) * y2 + B(x, y1) * y3^2` with `A(x, y1) != 0` everywhere -> `2a^2 = b^2` impossible!
    if d.deg(3) == 2 && d.coeff_of(3, 1).is_zero() {
        let c0 = d.coeff_of(3, 0);
        let c2 = d.coeff_of(3, 2);
        if c0.deg(2) == 1 && c0.coeff_of(2, 0).is_zero() && c2.deg(2) == 0 {
            let a_poly = c0.coeff_of(2, 1);
            if biv_unsat_split012(&a_poly, 0, 1) {
                return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
            }
        }
    }
    // Also check `y2 = 1` vs `y2 = 2` for pure `P(y3) = c0(x, y1) + y2 * c1(x, y1)` gap argument!
    if check_gap_tri_mpoly(&d, 2, 3) || d.neg().map_or(false, |dn| check_gap_tri_mpoly(&dn, 2, 3)) {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    // 2x2 split on (x, y1) ∈ {0, ≥1}²: in each quadrant, check if some `y2 ∈ 0..=2` has no `y3`!
    let quad_unsat = |q: &MPoly, vars: &[usize]| -> bool {
        (0..=2i128).any(|y2| {
            q.subst_const(2, y2).map_or(false, |r| {
                r.no_nat_root_sign() || r.mod_unsat(vars, &[2, 3, 4, 5])
            })
        })
    };
    if let (Some(q00), Some(q01), Some(q10), Some(q11)) = (
        d.subst_const(0, 0).and_then(|q| q.subst_const(1, 0)),
        d.subst_const(0, 0).and_then(|q| q.shift_var(1, 1)),
        d.shift_var(0, 1).and_then(|q| q.subst_const(1, 0)),
        d.shift_var(0, 1).and_then(|q| q.shift_var(1, 1)),
    ) {
        if quad_unsat(&q00, &[3])
            && quad_unsat(&q01, &[1, 3])
            && quad_unsat(&q10, &[0, 3])
            && quad_unsat(&q11, &[0, 1, 3])
        {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    None
}

/// Gap argument for `∀ u_var ∃ v_var, d == 0`:
/// `d = P(other, v_var) - (c0(other) + u_var * c1(other))` where `P(..., 0) = 0`,
/// `P(other, n+1) - P(other, n) >= 2n + 1`, and `c1(other) > 0` for all Nat values of other vars!
fn check_gap_tri_mpoly(d: &MPoly, u_var: usize, v_var: usize) -> bool {
    let dv = d.deg(v_var);
    if dv < 2 {
        return false;
    }
    // Positive powers of `v_var` must be independent of `u_var` and have nonneg coeffs!
    let mut p_mp = MPoly::zero();
    let v_poly = match MPoly::var(v_var) {
        Some(v) => v,
        None => return false,
    };
    for k in 1..=dv {
        let ck = d.coeff_of(v_var, k);
        if ck.deg(u_var) != 0 || !ck.is_all_nonneg_nat() {
            return false;
        }
        let term = match v_poly.pow(k).and_then(|pw| ck.mul(&pw)) {
            Some(t) => t,
            None => return false,
        };
        p_mp = match p_mp.add(&term) {
            Some(s) => s,
            None => return false,
        };
    }
    // Check `P(other, v+1) - P(other, v) >= 2*v + 1` for all Nat values!
    let diff = match p_mp
        .shift_var(v_var, 1)
        .and_then(|ps| ps.sub(&p_mp))
        .and_then(|df| {
            let lin = v_poly.scale(2)?.add(&MPoly::constant(1))?;
            df.sub(&lin)
        }) {
        Some(r) => r,
        None => return false,
    };
    if !diff.is_all_nonneg_nat() {
        return false;
    }
    // Now check `c0_v = d.coeff_of(v_var, 0)` is linear in `u_var` with `-coeff(u_var, 1) > 0` everywhere!
    let c0_v = d.coeff_of(v_var, 0);
    if c0_v.deg(u_var) != 1 {
        return false;
    }
    let a1 = c0_v.coeff_of(u_var, 1);
    a1.is_all_neg_nat()
}

/// `¬∃y1 ¬∃y2. a = b` (`∃x ∀y1 ∃y2. a = b`): gap argument + linear `x`-elimination + overshoot + multi-witness.
fn decide_not_ex_not_ex_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    // 1. Gap argument (direct, or `x = 0` unsat + `x >= 1` gap)!
    if check_gap_tri_mpoly(&d, 1, 2) || d.neg().map_or(false, |dn| check_gap_tri_mpoly(&dn, 1, 2)) {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    if let (Some(dx0), Some(dx1)) = (d.subst_const(0, 0), d.shift_var(0, 1)) {
        let x0_unsat = (0..=2i128).any(|y1| {
            dx0.subst_const(1, y1)
                .map_or(false, |r| r.no_nat_root_sign() || r.mod_unsat(&[2], &[2, 3, 4, 5]))
        });
        if x0_unsat
            && (check_gap_tri_mpoly(&dx1, 1, 2)
                || dx1.neg().map_or(false, |dn| check_gap_tri_mpoly(&dn, 1, 2)))
        {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    // 2. Linear `x`-elimination between `y1 = c1` and `y1 = c2` (c1, c2 ∈ 0..=2):
    //    If `d(x, c1, y2a) = 0` solves linearly for `x = q(y2a)`, substitute into `d(x, c2, y2b) = 0`
    //    and check `biv_unsat_split012` OR quadratic hyperbola `(2a-b)(2a+b) = k`!
    let pairs = [(0i128, 1i128), (1, 2), (0, 2)];
    for (c1, c2) in pairs {
        if let (Some(d1), Some(d2)) = (d.subst_const(1, c1), d.subst_const(1, c2)) {
            if let Some(qx) = d1.linear_unit_sol(0) {
                if let Some(v3) = MPoly::var(3) {
                    if let Some(d2r) = d2.subst_var(2, &v3) {
                        if let Some(elim) = d2r.subst_var(0, &qx) {
                            if biv_unsat_split012(&elim, 2, 3) {
                                return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                            }
                            // Check exact quadratic hyperbola in (y2a=2, y2b=3):
                            // remap var 2 -> 0, var 3 -> 1 and call `solve_exists_quad_bivar_exact_mpoly`!
                            if let (Some(v0), Some(v1)) = (MPoly::var(0), MPoly::var(1)) {
                                if let Some(remapped) =
                                    elim.subst_var(2, &v0).and_then(|r| r.subst_var(3, &v1))
                                {
                                    if let Some((false, y2a_sols)) =
                                        solve_exists_quad_bivar_exact_mpoly(&remapped)
                                    {
                                        if let Some(qx_uni) = qx.to_univar(2) {
                                            let all_neg = y2a_sols.iter().all(|&y2a| {
                                                ueval(&qx_uni, y2a as i128).map_or(false, |xv| xv < 0)
                                            });
                                            if all_neg {
                                                return Some(Decision::NotUnique(
                                                    NotUniqueReason::Unsatisfiable,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // 2b. Polynomial `y1` overshoot with `y2 <= x` vs `y2 > x` split (kills `y1*(x+1) = y2*(y1+y2+1)`!)
    if let (Some(vx), Some(vy2)) = (MPoly::var(0), MPoly::var(2)) {
        if let Some(y1_cand) = vx
            .mul(&vx.add(&MPoly::constant(1))?)
            .and_then(|p| p.add(&MPoly::constant(1)))
        {
            if let Some(q) = d.subst_var(1, &y1_cand) {
                if let (Some(x_plus_y2), Some(x_plus_y2_p1)) = (
                    vx.add(&vy2),
                    vx.add(&vy2).and_then(|s| s.add(&MPoly::constant(1))),
                ) {
                    if let (Some(b_le), Some(b_gt)) =
                        (q.subst_var(0, &x_plus_y2), q.subst_var(2, &x_plus_y2_p1))
                    {
                        if b_le.no_nat_root_sign() && b_gt.no_nat_root_sign() {
                            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                        }
                    }
                }
            }
        }
    }
    // 3. MultipleSolutions: find 2 distinct `x ∈ 0..=8` where `∀y1 ∃y2, d(x, y1, y2) == 0`!
    let mut wits = Vec::new();
    for x in 0..=8u128 {
        if let Some(dx) = d.subst_const(0, x as i128) {
            if biv_all_u_ex_v(&dx, 1, 2) {
                wits.push(x);
                if wits.len() >= 2 {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        wits[0],
                        wits[1],
                        wits[0] == 0,
                    )));
                }
            }
        }
    }
    None
}

/// `¬∃y1 ∃y2. a = b`: parametric `Unsat` (`x = 0, 1` concrete + `x >= 2` solvable) + multi-witness.
fn decide_not_ex_ex_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    // 1. Unsat if `∀ x, ∃ y1 y2, d(x, y1, y2) == 0`!
    let has_at_x = |x0: i128| -> bool {
        (0..=8i128).any(|y1| {
            (0..=8i128).any(|y2| d.eval(&[x0, y1, y2, 0, 0]) == Some(0))
        })
    };
    if always_solvable_pair(&d, &[0], 1, 2) {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    if has_at_x(0)
        && d.shift_var(0, 1)
            .map_or(false, |d1| always_solvable_pair(&d1, &[0], 1, 2))
    {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    if has_at_x(0)
        && has_at_x(1)
        && d.shift_var(0, 2)
            .map_or(false, |d2| always_solvable_pair(&d2, &[0], 1, 2))
    {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    // 2. MultipleSolutions: 2 distinct `x ∈ 0..=8` where `d(x, y1, y2) = 0` has NO `(y1, y2)` root!
    let mut wits = Vec::new();
    for x in 0..=8u128 {
        if let Some(dx) = d.subst_const(0, x as i128) {
            if biv_unsat_split012(&dx, 1, 2) {
                wits.push(x);
                if wits.len() >= 2 {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        wits[0],
                        wits[1],
                        wits[0] == 0,
                    )));
                }
            }
        }
    }
    None
}

/// `¬∃y1 ¬∃y2 ∃y3. a = b` (`∃x ∀y1 ∃y2 y3. a = b`).
fn decide_not_ex_not_ex_ex_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    // 1. Unsat: `∃y1` makes `d(x, y1, y2, y3)` unsat for all `(x, y2, y3)`!
    let mut cands = vec![MPoly::constant(0), MPoly::constant(1), MPoly::constant(2)];
    if let Some(vx) = MPoly::var(0) {
        cands.push(vx.clone());
        if let Some(s) = vx.add(&MPoly::constant(1)) {
            cands.push(s);
        }
    }
    for c in &cands {
        if let Some(q) = d.subst_var(1, c) {
            if tri_unsat_split(&q, 0, 2, 3) {
                return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
            }
        }
    }
    // 1b. Split `x = 0` vs `x >= 1`: each branch fails at some `y1 ∈ 0..=2`!
    if let (Some(dx0), Some(dx1)) = (d.subst_const(0, 0), d.shift_var(0, 1)) {
        let ok0 = (0..=2i128).any(|y1| {
            dx0.subst_const(1, y1)
                .map_or(false, |q| biv_unsat_split012(&q, 2, 3))
        });
        let ok1 = (0..=2i128).any(|y1| {
            dx1.subst_const(1, y1)
                .map_or(false, |q| tri_unsat_split(&q, 0, 2, 3))
        });
        if ok0 && ok1 {
            return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
        }
    }
    // 2. MultipleSolutions: 2 distinct `x ∈ 0..=8` where `∀y1 ∃y2 y3, d(x, y1, y2, y3) == 0`!
    let mut wits = Vec::new();
    for x in 0..=8u128 {
        if let Some(dx) = d.subst_const(0, x as i128) {
            if always_solvable_pair(&dx, &[1], 2, 3) {
                wits.push(x);
                if wits.len() >= 2 {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        wits[0],
                        wits[1],
                        wits[0] == 0,
                    )));
                }
            }
        }
    }
    None
}

/// `¬∃y1 ∃y2 ∃y3. a = b`: substitute 2 of `{y1, y2, y3}` with small polys in `x` + `biv_all_u_ex_v`.
fn decide_not_ex_ex_ex_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    let vx = MPoly::var(0)?;
    let cands = vec![
        MPoly::constant(0),
        MPoly::constant(1),
        MPoly::constant(2),
        vx.clone(),
        vx.add(&MPoly::constant(1))?,
        vx.add(&MPoly::constant(2))?,
    ];
    for &(keep, s1, s2) in &[(1, 2, 3), (2, 1, 3), (3, 1, 2)] {
        for c1 in &cands {
            let Some(q1) = d.subst_var(s1, c1) else {
                continue;
            };
            for c2 in &cands {
                if let Some(q2) = q1.subst_var(s2, c2) {
                    if biv_all_u_ex_v(&q2, 0, keep) {
                        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
                    }
                }
            }
        }
    }
    None
}

/// `∃y1 ∃y2 ¬∃y3 ¬(a = b)` (`∃x y1 y2 ∀y3. a = b`): 2-point `y3 = 0, 1` diff -> `Unsatisfiable`.
fn decide_ex_ex_not_ex_not_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    let d0 = d.subst_const(3, 0)?;
    let d1 = d.subst_const(3, 1)?;
    let delta = d1.sub(&d0)?;
    if tri_unsat_split(&d0, 0, 1, 2)
        || tri_unsat_split(&delta, 0, 1, 2)
        || d0.sub(&delta).map_or(false, |q| tri_unsat_split(&q, 0, 1, 2))
        || d0.add(&delta).map_or(false, |q| tri_unsat_split(&q, 0, 1, 2))
    {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    None
}

/// `∃y1 ∃y2 ¬∃y3 ∃y4 ¬(a = b)` (`∃x y1 y2 ∀y3 y4. a = b`): `(0, 0)` vs `(1, 1)` diff -> `Unsatisfiable`.
fn decide_ex_ex_not_ex_ex_not_eq(a: &Term, b: &Term) -> Option<Decision> {
    let d = MPoly::diff_terms(a, b)?;
    let d00 = d.subst_const(3, 0)?.subst_const(4, 0)?;
    let d11 = d.subst_const(3, 1)?.subst_const(4, 1)?;
    let diff = d11.sub(&d00)?;
    if tri_unsat_split(&diff, 0, 1, 2)
        || tri_unsat_split(&d00, 0, 1, 2)
        || tri_unsat_split(&d11, 0, 1, 2)
    {
        return Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable));
    }
    None
}

/// `∃y1 ∃y2 ¬∃y3 ∃y4. a = b` / `∃y1 ¬∃y2 ∃y3 ∃y4. a = b` / `∃y1 ¬∃y2 ¬∃y3 ∃y4. a = b` /
/// `∃y1 ∃y2 ¬∃y3 ¬∃y4. a = b`: 4-var & 5-var parametric instantiation.
fn decide_deep_alt_eq(f: &Formula) -> Option<(Decision, &'static str)> {
    match f {
        // `∃y1 ∃y2 ¬∃y3 ∃y4. a = b` -> Unsat if `∀ x y1 y2, ∃ y3 y4, a = b`
        Formula::Exists(f1) => match f1.as_ref() {
            Formula::Exists(f2) => match f2.as_ref() {
                Formula::Not(f3) => match f3.as_ref() {
                    Formula::Exists(f4) => match f4.as_ref() {
                        Formula::Exists(f5) => match f5.as_ref() {
                            Formula::Eq(a, b) => {
                                let d = MPoly::diff_terms(a, b)?;
                                if always_solvable_pair(&d, &[0, 1, 2], 3, 4) {
                                    return Some((
                                        Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                        "lean_ex2_not_ex2",
                                    ));
                                }
                            }
                            Formula::Not(f6) => {
                                if let Formula::Eq(a, b) = f6.as_ref() {
                                    if let Some(dec) = decide_ex_ex_not_ex_ex_not_eq(a, b) {
                                        return Some((dec, "lean_ex2_not_ex2_not"));
                                    }
                                }
                            }
                            _ => {}
                        },
                        Formula::Not(f5) => match f5.as_ref() {
                            Formula::Eq(a, b) => {
                                if let Some(dec) = decide_ex_ex_not_ex_not_eq(a, b) {
                                    return Some((dec, "lean_ex2_not_ex_not"));
                                }
                            }
                            Formula::Exists(f6) => {
                                // `∃y1 ∃y2 ¬∃y3 ¬∃y4. a = b`: `y3` overshoot in `(x, y1, y2, y4)`!
                                if let Formula::Eq(a, b) = f6.as_ref() {
                                    let d = MPoly::diff_terms(a, b)?;
                                    let mut cands =
                                        vec![MPoly::constant(0), MPoly::constant(1), MPoly::constant(2)];
                                    for v in 0..3 {
                                        if let Some(pv) = MPoly::var(v) {
                                            cands.push(pv.clone());
                                            if let Some(s) = pv.add(&MPoly::constant(1)) {
                                                cands.push(s);
                                            }
                                        }
                                    }
                                    if let (Some(v0), Some(v1), Some(v2)) =
                                        (MPoly::var(0), MPoly::var(1), MPoly::var(2))
                                    {
                                        if let Some(s) = v0
                                            .add(&v1)
                                            .and_then(|t| t.add(&v2))
                                            .and_then(|t| t.add(&MPoly::constant(1)))
                                        {
                                            cands.push(s);
                                        }
                                    }
                                    for c in &cands {
                                        if let Some(q) = d.subst_var(3, c) {
                                            if q.no_nat_root_sign() {
                                                return Some((
                                                    Decision::NotUnique(
                                                        NotUniqueReason::Unsatisfiable,
                                                    ),
                                                    "lean_ex2_not_ex_not_ex",
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        },
                        _ => {}
                    },
                    _ => {}
                },
                _ => {}
            },
            Formula::Not(f2) => match f2.as_ref() {
                Formula::Exists(f3) => match f3.as_ref() {
                    Formula::Exists(f4) => match f4.as_ref() {
                        Formula::Exists(f5) => {
                            // `∃y1 ¬∃y2 ∃y3 ∃y4. a = b`: Unsat if `∀ x y1, ∃ y2 y3 y4, a = b`
                            if let Formula::Eq(a, b) = f5.as_ref() {
                                let d = MPoly::diff_terms(a, b)?;
                                for &(fix, w1, w2) in &[(2, 3, 4), (3, 2, 4), (4, 2, 3)] {
                                    for c in [0i128, 1, 2] {
                                        if let Some(q) = d.subst_const(fix, c) {
                                            if always_solvable_pair(&q, &[0, 1], w1, w2) {
                                                return Some((
                                                    Decision::NotUnique(
                                                        NotUniqueReason::Unsatisfiable,
                                                    ),
                                                    "lean_ex_not_ex3",
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    },
                    Formula::Not(f4) => match f4.as_ref() {
                        Formula::Exists(f5) => match f5.as_ref() {
                            Formula::Exists(f6) => {
                                // `∃y1 ¬∃y2 ¬∃y3 ∃y4. a = b`: Unsat if `∃ y2(x, y1)` makes `d` unsat in `(y3, y4)`!
                                if let Formula::Eq(a, b) = f6.as_ref() {
                                    let d = MPoly::diff_terms(a, b)?;
                                    let mut cands = vec![
                                        MPoly::constant(0),
                                        MPoly::constant(1),
                                        MPoly::constant(2),
                                    ];
                                    if let (Some(vx), Some(vy1)) = (MPoly::var(0), MPoly::var(1)) {
                                        if let Some(s) = vx.add(&vy1).and_then(|t| t.add(&MPoly::constant(1))) {
                                            cands.push(s);
                                        }
                                        if let Some(p) = vx
                                            .add(&MPoly::constant(1))
                                            .and_then(|a| vy1.add(&MPoly::constant(1)).and_then(|b| a.mul(&b)))
                                        {
                                            cands.push(p);
                                        }
                                    }
                                    for c in &cands {
                                        if let Some(q) = d.subst_var(2, c) {
                                            if q.no_nat_root_sign() {
                                                return Some((
                                                    Decision::NotUnique(
                                                        NotUniqueReason::Unsatisfiable,
                                                    ),
                                                    "lean_ex_not_ex_not_ex2",
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        },
                        _ => {}
                    },
                    _ => {}
                },
                _ => {}
            },
            _ => {}
        },
        // `¬∃y1 ∃y2 ¬∃y3 ¬(a = b)` (`∃x ∀y1 y2 ∃y3. a != b`): 2 distinct `x ∈ 0..=6` where `d0` or `delta` unsat!
        Formula::Not(f1) => {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Exists(f3) = f2.as_ref() {
                    if let Formula::Not(f4) = f3.as_ref() {
                        if let Formula::Exists(f5) = f4.as_ref() {
                            if let Formula::Not(f6) = f5.as_ref() {
                                if let Formula::Eq(a, b) = f6.as_ref() {
                                    let d = MPoly::diff_terms(a, b)?;
                                    let d0 = d.subst_const(3, 0)?;
                                    let d1 = d.subst_const(3, 1)?;
                                    let delta = d1.sub(&d0)?;
                                    let mut wits = Vec::new();
                                    for x in 0..=6u128 {
                                        if let (Some(b0), Some(bd)) =
                                            (d0.subst_const(0, x as i128), delta.subst_const(0, x as i128))
                                        {
                                            if biv_unsat_split012(&b0, 1, 2)
                                                || biv_unsat_split012(&bd, 1, 2)
                                            {
                                                wits.push(x);
                                                if wits.len() >= 2 {
                                                    return Some((
                                                        Decision::NotUnique(
                                                            NotUniqueReason::MultipleSolutions(
                                                                wits[0],
                                                                wits[1],
                                                                wits[0] == 0,
                                                            ),
                                                        ),
                                                        "lean_not_ex2_not_ex_not",
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
    None
}

/// Conjunction patterns ported from Lean Rounds 28–30 (run after `prenex_and`!).
fn decide_conj_patterns(f: &Formula) -> Option<(Decision, &'static str)> {
    match f {
        // `∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`: 3-var linear elimination + split
        Formula::Exists(f1) => match f1.as_ref() {
            Formula::Exists(f2) => {
                if let Formula::And(c1, c2) = f2.as_ref() {
                    if let (Formula::Eq(a1, b1), Formula::Eq(a2, b2)) = (c1.as_ref(), c2.as_ref()) {
                        let d1 = MPoly::diff_terms(a1, b1)?;
                        let d2 = MPoly::diff_terms(a2, b2)?;
                        for &(elim_v, r1, r2) in &[(0, 1, 2), (1, 0, 2), (2, 0, 1)] {
                            for (src, dst) in [(&d1, &d2), (&d2, &d1)] {
                                if let Some(q) = src.linear_unit_sol(elim_v) {
                                    if let Some(res) = dst.subst_var(elim_v, &q) {
                                        if biv_unsat_split012(&res, r1, r2) {
                                            return Some((
                                                Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                                "lean_ex2_eq_and_eq",
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Formula::And(c1, c2) => {
                // `∃y1. (a1 = b1 ∧ ¬∃y2. a2 = b2)` (or swapped)
                let pair = match (c1.as_ref(), c2.as_ref()) {
                    (Formula::Eq(a1, b1), Formula::Not(n)) => {
                        if let Formula::Exists(eb) = n.as_ref() {
                            if let Formula::Eq(a2, b2) = eb.as_ref() {
                                Some((a1, b1, a2, b2))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    (Formula::Not(n), Formula::Eq(a1, b1)) => {
                        if let Formula::Exists(eb) = n.as_ref() {
                            if let Formula::Eq(a2, b2) = eb.as_ref() {
                                Some((a1, b1, a2, b2))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some((a1, b1, a2, b2)) = pair {
                    let c = MPoly::diff_terms(a1, b1)?;
                    let d = MPoly::diff_terms(a2, b2)?;
                    if let Some(px) = c.linear_unit_sol(0) {
                        if let Some(sub) = d.subst_var(0, &px) {
                            if biv_all_u_ex_v(&sub, 1, 2) {
                                return Some((
                                    Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                    "lean_ex_eq_and_not_ex",
                                ));
                            }
                        }
                    }
                    if let Some(py1) = c.linear_unit_sol(1) {
                        if let Some(sub) = d.subst_var(1, &py1) {
                            if biv_all_u_ex_v(&sub, 0, 2) {
                                return Some((
                                    Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                    "lean_ex_eq_and_not_ex",
                                ));
                            }
                        }
                    }
                }
                // `∃y1. (¬(a1 = b1) ∧ ¬∃y2. a2 = b2)` (or swapped): if `¬∃y2. a2 = b2` is always false -> Unsat!
                for sub_f in [c1.as_ref(), c2.as_ref()] {
                    if let Formula::Not(n) = sub_f {
                        if let Formula::Exists(eb) = n.as_ref() {
                            if let Formula::Eq(a2, b2) = eb.as_ref() {
                                if let Some(d2) = MPoly::diff_terms(a2, b2) {
                                    if d2.deg(0) == 0 && biv_all_u_ex_v(&d2, 1, 2) {
                                        return Some((
                                            Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                            "lean_ex_and_not_ex_false",
                                        ));
                                    }
                                    if d2.deg(1) == 0 && biv_all_u_ex_v(&d2, 0, 2) {
                                        return Some((
                                            Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                            "lean_ex_and_not_ex_false",
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        },
        // `¬∃y1 ¬∃y2. (¬(a1 = b1) ∧ a2 = b2)` & swapped: uniqueness of `y2` -> `Unsatisfiable`!
        Formula::Not(f1) => {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Not(f3) = f2.as_ref() {
                    if let Formula::Exists(f4) = f3.as_ref() {
                        if let Formula::And(c1, c2) = f4.as_ref() {
                            let pair = match (c1.as_ref(), c2.as_ref()) {
                                (Formula::Not(n), Formula::Eq(a2, b2)) => {
                                    if let Formula::Eq(a1, b1) = n.as_ref() {
                                        Some((a1, b1, a2, b2))
                                    } else {
                                        None
                                    }
                                }
                                (Formula::Eq(a2, b2), Formula::Not(n)) => {
                                    if let Formula::Eq(a1, b1) = n.as_ref() {
                                        Some((a1, b1, a2, b2))
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            };
                            if let Some((a1, b1, a2, b2)) = pair {
                                let d1 = MPoly::diff_terms(a1, b1)?;
                                let d2 = MPoly::diff_terms(a2, b2)?;
                                // Uniqueness: d2 independent of y1, strictly monotone in y2, d1 solves linearly for y1 >= 0!
                                if d2.deg(1) == 0 {
                                    if let Some(diff_y2) = d2.shift_var(2, 1).and_then(|s| s.sub(&d2)) {
                                        if diff_y2.no_nat_root_sign() {
                                            if let Some(qy1) = d1.linear_unit_sol(1) {
                                                if qy1.is_all_nonneg_nat() {
                                                    return Some((
                                                        Decision::NotUnique(
                                                            NotUniqueReason::Unsatisfiable,
                                                        ),
                                                        "lean_not_ex_not_ex_uniq",
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
    None
}

/// General Vieta-jumping unsat check for:
/// `m² + c² + alpha*m + beta*c - k*m*c = r` over `m >= 1, c >= 1, k >= k_min` (`k_min >= 3`).
fn vieta_jumping_unsat(alpha: i128, beta: i128, r: i128, k_min: i128) -> bool {
    if k_min < 3 || r <= 0 {
        return false;
    }
    // 1. Diagonal `m = c >= 1`: `c²(k_min - 2) - (alpha + beta)*c + r > 0` for all `c >= 1`
    //    Substitute `c = u + 1`: `(k_min - 2)*u² + (2*(k_min - 2) - alpha - beta)*u + (k_min - 2 - alpha - beta + r)`
    let km2 = k_min - 2;
    let ab = match alpha.checked_add(beta) {
        Some(v) => v,
        None => return false,
    };
    let d0 = match km2.checked_sub(ab).and_then(|v| v.checked_add(r)) {
        Some(v) => v,
        None => return false,
    };
    let d1 = match km2.checked_mul(2).and_then(|v| v.checked_sub(ab)) {
        Some(v) => v,
        None => return false,
    };
    // Sufficient: `d0 > 0 && d1 >= 0` (or discriminant `ab^2 - 4*km2*r < 0`)
    let diag_ok = (d0 > 0 && d1 >= 0)
        || ab
            .checked_mul(ab)
            .and_then(|ab2| km2.checked_mul(4)?.checked_mul(r)?.checked_sub(ab2))
            .map_or(false, |v| v > 0);
    if !diag_ok {
        return false;
    }

    // 2. Upper bounds `m' < m` (when m >= c+1) and `c' < c` (when c >= m+1):
    //    Need `c² + beta*c - r < (c+1)² = c² + 2c + 1` for all c >= 1 <=> `(2 - beta)*c + r + 1 > 0`
    //    and `m² + alpha*m - r < (m+1)²` for all m >= 1 <=> `(2 - alpha)*m + r + 1 > 0`.
    if beta > 2 || alpha > 2 {
        return false;
    }
    if (2 - beta) + r + 1 <= 0 || (2 - alpha) + r + 1 <= 0 {
        return false;
    }

    // 3. Lower-bound base cases for `m > c` (small `c` where `c² + beta*c - r <= 0`)
    //    and `c > m` (small `m` where `m² + alpha*m - r <= 0`).
    let check_side = |lin_self: i128, lin_other: i128| -> bool {
        // Find smallest `t0 ∈ 1..=12` such that for all `t >= t0`, `t² + lin_self*t - r > 0`.
        let mut t0 = None;
        for cand in 1..=12i128 {
            // Substitute `t = u + cand`: `u² + (2*cand + lin_self)*u + (cand² + lin_self*cand - r)`
            let v0 = cand * cand + lin_self * cand - r;
            let v1 = 2 * cand + lin_self;
            if v0 > 0 && v1 >= 0 {
                t0 = Some(cand);
                break;
            }
        }
        let Some(t0) = t0 else {
            return false;
        };
        // For every `t ∈ 1..t0`, check `u*(u + lin_other - k*t) = R_t` has NO solution with `u > t, k >= k_min`
        for t in 1..t0 {
            let big_r = r - t * t - lin_self * t;
            if big_r < 0 {
                continue; // `t² + lin_self*t - r > 0`, so jump already stays >= 1!
            }
            if big_r == 0 {
                return false; // `u = k*t - lin_other` could yield a valid solution
            }
            if big_r > 200 {
                return false;
            }
            // Any solution `u > t` must divide `big_r`!
            for u in (t + 1)..=big_r {
                if big_r % u != 0 {
                    continue;
                }
                let q = big_r / u;
                // Need `k * t = u + lin_other - q` with `k >= k_min`
                let kt = u + lin_other - q;
                if kt % t == 0 && kt / t >= k_min {
                    return false;
                }
            }
        }
        true
    };

    check_side(beta, alpha) && check_side(alpha, beta)
}

/// Check if `∃y1 ∃y2. d(x, y1, y2) = 0` is UNSAT by Vieta jumping!
fn decide_ex2_vieta_jumping(d: &MPoly) -> bool {
    // Try all 6 variable permutations `(a, b, c)` of `(0, 1, 2)` and both signs `±d`.
    let perms = [
        (0usize, 1usize, 2usize),
        (0, 2, 1),
        (1, 0, 2),
        (1, 2, 0),
        (2, 0, 1),
        (2, 1, 0),
    ];
    let Some(d_neg) = d.neg() else {
        return false;
    };
    for poly in [d, &d_neg] {
        for &(a, b, c) in &perms {
            if poly.deg(b) != 1 {
                continue;
            }
            // Substitution 1: `a = m - c` (so `m = a + c >= c >= 1`)!
            // In `MPoly`, substitute `a -> var(a) - var(c)` (where `var(a)` now represents `m`).
            let (Some(vm), Some(vc)) = (MPoly::var(a), MPoly::var(c)) else {
                continue;
            };
            let Some(m_minus_c) = vm.sub(&vc) else {
                continue;
            };
            for (s_c, s_m_extra) in [(0i128, 0i128), (1, 0)] {
                // If `s_c = 1`, we shift `c -> c + 1` (i.e. `c_new = c + 1 >= 1`, `m = a + c + 1 >= c_new >= 1`)
                let sub_p = if s_c == 0 {
                    poly.subst_var(a, &m_minus_c)
                } else {
                    // `a = m - (c_orig + 1)` -> first shift `c` by -1? Simpler: `a = m - c`, `c_orig = c - 1`
                    let Some(c_m1) = vc.sub(&MPoly::constant(1)) else {
                        continue;
                    };
                    poly.subst_var(a, &m_minus_c)
                        .and_then(|q| q.subst_var(c, &c_m1))
                };
                let _ = s_m_extra;
                let Some(q) = sub_p else {
                    continue;
                };
                // Check if `q` has the exact form:
                // `m² + c² + alpha*m + beta*c - (b + s_b)*m*c - r`!
                if q.deg(b) != 1 {
                    continue;
                }
                let q_b1 = q.coeff_of(b, 1);
                // `q_b1` must be `-m * c` (coeff -1 on `m^1 c^1`)
                let mut exp_mc = [0u8; 5];
                exp_mc[a] = 1;
                exp_mc[c] = 1;
                if q_b1.terms.len() != 1 || q_b1.terms.get(&exp_mc) != Some(&-1) {
                    continue;
                }
                let q0 = q.coeff_of(b, 0);
                // Check all terms of `q0` are in `{m², c², m*c, m, c, 1}` with `m² -> 1`, `c² -> 1`!
                let mut exp_m2 = [0u8; 5];
                exp_m2[a] = 2;
                let mut exp_c2 = [0u8; 5];
                exp_c2[c] = 2;
                let mut exp_m1 = [0u8; 5];
                exp_m1[a] = 1;
                let mut exp_c1 = [0u8; 5];
                exp_c1[c] = 1;
                if q0.terms.get(&exp_m2) != Some(&1) || q0.terms.get(&exp_c2) != Some(&1) {
                    continue;
                }
                let mut valid = true;
                for &e in q0.terms.keys() {
                    if e != exp_m2 && e != exp_c2 && e != exp_mc && e != exp_m1 && e != exp_c1 && e != [0; 5] {
                        valid = false;
                        break;
                    }
                }
                if !valid {
                    continue;
                }
                let s_b = -q0.terms.get(&exp_mc).copied().unwrap_or(0);
                let alpha = q0.terms.get(&exp_m1).copied().unwrap_or(0);
                let beta = q0.terms.get(&exp_c1).copied().unwrap_or(0);
                let r = -q0.terms.get(&[0; 5]).copied().unwrap_or(0);

                // Check `s_c = 0`: need `c = 0` unsat on original `poly`
                if s_c == 0 {
                    let c0_ok = poly
                        .subst_const(c, 0)
                        .map_or(false, |p0| biv_unsat_split012(&p0, a, b));
                    if !c0_ok {
                        continue;
                    }
                }
                // If `s_b >= 3`, `k = b + s_b >= 3` for all `b >= 0`!
                // If `s_b == 2`, check `b = 0` unsat on original `poly`, then `b >= 1 => k >= 3`!
                if s_b >= 3 {
                    if vieta_jumping_unsat(alpha, beta, r, s_b) {
                        return true;
                    }
                } else if s_b == 2 {
                    let b0_ok = poly
                        .subst_const(b, 0)
                        .map_or(false, |p0| biv_unsat_split012(&p0, a, c));
                    if b0_ok && vieta_jumping_unsat(alpha, beta, r, 3) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Fast linear-division witness search for `∃y1 ∃y2. d(x, y1, y2) = 0`:
/// when `d` is linear in `y2` (or `y1`), loop `x ∈ 0..=2000`, other var `∈ 0..=80`
/// and check exact division to find 2 distinct `x` witnesses in <0.2ms!
fn find_ex2_linear_witnesses(d: &MPoly) -> Option<Decision> {
    for (lin_v, other_v) in [(2usize, 1usize), (1usize, 2usize)] {
        if d.deg(lin_v) != 1 {
            continue;
        }
        let c0 = d.coeff_of(lin_v, 0);
        let c1 = d.coeff_of(lin_v, 1);
        let mut wits = Vec::new();
        for x in 0..=2000i128 {
            let mut found = false;
            for ov in 0..=80i128 {
                let mut vals = [0i128; 5];
                vals[0] = x;
                vals[other_v] = ov;
                let (Some(v0), Some(v1)) = (c0.eval(&vals), c1.eval(&vals)) else {
                    continue;
                };
                if v1 != 0 {
                    if let Some(neg_v0) = v0.checked_neg() {
                        if neg_v0 % v1 == 0 {
                            let lv = neg_v0 / v1;
                            if lv >= 0 {
                                vals[lin_v] = lv;
                                if d.eval(&vals) == Some(0) {
                                    found = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if found {
                wits.push(x as u128);
                if wits.len() >= 2 {
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        wits[0],
                        wits[1],
                        false,
                    )));
                }
            }
        }
    }
    None
}

/// Top-level entry point for all ported Lean Rounds 11–30 deciders.
/// Returns `Some((decision, tag))` if resolved.
pub fn decide_lean_ported(formula: &Formula) -> Option<(Decision, &'static str)> {
    // Run on prenexed version (always logically equivalent!)
    let pre = prenex_and(formula, 0, 6);
    for f in [formula, &pre] {
        // 1. `∃y1 ∃y2. a = b` split/mod + Vieta jumping + linear-division large-witness search
        if let Formula::Exists(f1) = f {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Eq(a, b) = f2.as_ref() {
                    if let Some(d) = MPoly::diff_terms(a, b) {
                        if tri_unsat_split(&d, 0, 1, 2) {
                            return Some((
                                Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                "lean_ex2_eq_split",
                            ));
                        }
                        if decide_ex2_vieta_jumping(&d) {
                            return Some((
                                Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                                "lean_ex2_vieta_jumping",
                            ));
                        }
                        if let Some(dec) = find_ex2_linear_witnesses(&d) {
                            return Some((dec, "lean_ex2_lin_witness"));
                        }
                    }
                }
            }
        }
        // 2. `∃y1 ¬∃y2 ∃y3. a = b`
        if let Formula::Exists(f1) = f {
            if let Formula::Not(f2) = f1.as_ref() {
                if let Formula::Exists(f3) = f2.as_ref() {
                    if let Formula::Exists(f4) = f3.as_ref() {
                        if let Formula::Eq(a, b) = f4.as_ref() {
                            if let Some(dec) = decide_ex_not_ex_ex_eq(a, b) {
                                return Some((dec, "lean_ex_not_ex2_eq"));
                            }
                        }
                    }
                }
            }
        }
        // 3. `∃y1 ¬∃y2 ¬∃y3. a = b`
        if let Formula::Exists(f1) = f {
            if let Formula::Not(f2) = f1.as_ref() {
                if let Formula::Exists(f3) = f2.as_ref() {
                    if let Formula::Not(f4) = f3.as_ref() {
                        if let Formula::Exists(f5) = f4.as_ref() {
                            if let Formula::Eq(a, b) = f5.as_ref() {
                                if let Some(dec) = decide_ex_not_ex_not_ex_eq(a, b) {
                                    return Some((dec, "lean_ex_not_ex_not_ex"));
                                }
                            }
                        }
                    }
                }
            }
        }
        // 4. `¬∃y1 ¬∃y2. a = b`
        if let Formula::Not(f1) = f {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Not(f3) = f2.as_ref() {
                    if let Formula::Exists(f4) = f3.as_ref() {
                        if let Formula::Eq(a, b) = f4.as_ref() {
                            if let Some(dec) = decide_not_ex_not_ex_eq(a, b) {
                                return Some((dec, "lean_not_ex_not_ex"));
                            }
                        }
                    }
                }
            }
        }
        // 5. `¬∃y1 ∃y2. a = b`
        if let Formula::Not(f1) = f {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Exists(f3) = f2.as_ref() {
                    if let Formula::Eq(a, b) = f3.as_ref() {
                        if let Some(dec) = decide_not_ex_ex_eq(a, b) {
                            return Some((dec, "lean_not_ex_ex"));
                        }
                    }
                }
            }
        }
        // 6. `¬∃y1 ¬∃y2 ∃y3. a = b`
        if let Formula::Not(f1) = f {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Not(f3) = f2.as_ref() {
                    if let Formula::Exists(f4) = f3.as_ref() {
                        if let Formula::Exists(f5) = f4.as_ref() {
                            if let Formula::Eq(a, b) = f5.as_ref() {
                                if let Some(dec) = decide_not_ex_not_ex_ex_eq(a, b) {
                                    return Some((dec, "lean_not_ex_not_ex_ex"));
                                }
                            }
                        }
                    }
                }
            }
        }
        // 7. `¬∃y1 ∃y2 ∃y3. a = b`
        if let Formula::Not(f1) = f {
            if let Formula::Exists(f2) = f1.as_ref() {
                if let Formula::Exists(f3) = f2.as_ref() {
                    if let Formula::Exists(f4) = f3.as_ref() {
                        if let Formula::Eq(a, b) = f4.as_ref() {
                            if let Some(dec) = decide_not_ex_ex_ex_eq(a, b) {
                                return Some((dec, "lean_not_ex_ex_ex"));
                            }
                        }
                    }
                }
            }
        }
        // 8. 4-var / 5-var alternations
        if let Some(res) = decide_deep_alt_eq(f) {
            return Some(res);
        }
        // 9. Conjunction patterns
        if let Some(res) = decide_conj_patterns(f) {
            return Some(res);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::decider::{decide, DeciderConfig, Decision, NotUniqueReason};
    use crate::formula::Formula;

    #[test]
    fn quadratic_and_simple_holdout_examples() {
        let cfg = DeciderConfig::default();
        let cases = [
            "¬(∃y1. y1 * y1 = S(Sy1 * SSSSx))",
            "¬(∃y1. (¬(y1 = S0) ∧ x + y1 = x * x))",
            "¬(∃y1. (¬(y1 = Sx) ∧ x + y1 = x * x))",
            "¬(x = S0) ∧ ∃y1. x * x = S(x * y1)",
            "¬(x = S0) ∧ ∃y1. x * x = S(y1 * y1)",
            "¬(x = S0) ∧ ∃y1. x * y1 = S(x * x)",
            "¬(∃y1. x = y1 + y1) ∧ ∃y1. x = y1 * Sy1",
            // Vieta-jumping Size 15 formulas
            "∃y1. ∃y2. y1 * y1 = SS(x * y2 * (y1 + y2))",
            "∃y1. ∃y2. x * x = SS(y1 * y2 * (x + y1))",
            "∃y1. ∃y2. y1 * Sy1 = S(x * y2 * (y1 + y2))",
            "∃y1. ∃y2. x * Sx = S(y1 * y2 * (x + y1))",
        ];
        for s in cases {
            let f = Formula::parse(s).unwrap_or_else(|e| panic!("parse {s}: {e}"));
            let dec = decide(&f, &cfg);
            assert_eq!(
                dec,
                Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                "expected Unsatisfiable for {s}, got {dec:?}"
            );
        }
    }
}
