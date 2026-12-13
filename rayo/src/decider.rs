//! Multi-stage sound decider for determining whether a first-order Peano
//! arithmetic formula `φ(x)` is satisfied by a unique `k ∈ N = {0, 1, 2, ...}`.
//!
//! **Soundness invariant**: Every `Decision::Unique(k)` and
//! `Decision::NotUnique(_)` is mathematically proven. Any arithmetic overflow,
//! unbounded quantifier, or solver timeout returns `Decision::Holdout`.

use std::collections::BTreeSet;

use crate::formula::{Formula, Term};
use crate::z3_solver;

/// Result of attempting to decide a formula.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision {
    /// Proven to be satisfied by exactly one `k ∈ N`.
    Unique(u128),
    /// Proven NOT to have a unique solution.
    NotUnique(NotUniqueReason),
    /// Found one verified solution `k`, but could not prove whether another
    /// solution exists. (Can never uniquely define any value other than `k`.)
    HoldoutWithWitness(u128),
    /// Could not find any solution and could not prove unsatisfiable.
    Holdout,
}

/// Explanation for why a formula was proven not to have a unique solution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotUniqueReason {
    /// Free variable `x` does not appear (either 0 or infinitely many solutions).
    NoFreeVar,
    /// Proven to have 0 solutions in `N`.
    Unsatisfiable,
    /// Found two distinct verified solutions `k1 != k2` in `N`.
    MultipleSolutions(u128, u128),
    /// Proven to have infinitely many solutions in `N` (e.g. cofinite solution set).
    InfinitelyMany,
    /// Proven not unique by external SMT solver.
    SmtNotUnique,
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
}

impl Default for DeciderConfig {
    fn default() -> Self {
        Self {
            witness_limit: 64,
            inner_quantifier_limit: 16,
            use_z3: false,
            z3_path: "z3".to_string(),
            z3_timeout_ms: 500,
        }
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

    fn into_decision(self) -> Decision {
        match self {
            SolutionSet::Finite(s) => match s.len() {
                0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                1 => Decision::Unique(*s.iter().next().unwrap()),
                _ => {
                    let mut it = s.iter();
                    let k1 = *it.next().unwrap();
                    let k2 = *it.next().unwrap();
                    Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2))
                }
            },
            SolutionSet::Cofinite(_) => Decision::NotUnique(NotUniqueReason::InfinitelyMany),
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

/// Strip matching outer `Succ` constructors from an equality (`S(a) = S(b) <=> a = b`).
fn strip_succ_eq(mut a: Term, mut b: Term) -> Formula {
    loop {
        match (a, b) {
            (Term::Succ(ia), Term::Succ(ib)) => {
                a = *ia;
                b = *ib;
            }
            (ta, tb) => return Formula::eq(ta, tb),
        }
    }
}

/// Sound equivalence-preserving simplification at binder `depth`.
fn simplify(f: &Formula, depth: u8) -> Formula {
    match f {
        Formula::Eq(a, b) => {
            if a == b {
                return tautology();
            }
            if let (Some(va), Some(vb)) = (a.eval_const(), b.eval_const()) {
                return if va == vb {
                    tautology()
                } else {
                    contradiction()
                };
            }
            strip_succ_eq(a.clone(), b.clone())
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

            // ∃y. ¬(y = t) where y not in t is always true (choose y = t + 1)
            if let Formula::Not(inner) = &sbody {
                if let Formula::Eq(a, b) = inner.as_ref() {
                    let is_var_eq_other = (*a == Term::Var(bound_var)
                        && (b.var_mask() & bound_bit) == 0)
                        || (*b == Term::Var(bound_var) && (a.var_mask() & bound_bit) == 0);
                    if is_var_eq_other {
                        return tautology();
                    }
                }
            }

            // Collect conjuncts of body for substitution / constant-root elimination
            let mut conjuncts = Vec::new();
            flatten_and(&sbody, &mut conjuncts);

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

/// Representation of a 2-variable term `t(x, y)` that is linear in `x`:
/// `t(x, y) = coeff_x(y) * x + const_y(y)`.
struct LinearInX {
    coeff_x: Poly,
    const_y: Poly,
}

impl LinearInX {
    fn from_term(t: &Term) -> Option<Self> {
        match t {
            Term::Zero => Some(Self {
                coeff_x: Poly::constant(0),
                const_y: Poly::constant(0),
            }),
            Term::Var(0) => Some(Self {
                coeff_x: Poly::constant(1),
                const_y: Poly::constant(0),
            }),
            Term::Var(1) => Some(Self {
                coeff_x: Poly::constant(0),
                const_y: Poly::var(),
            }),
            Term::Var(_) => None,
            Term::Succ(inner) => {
                let l = Self::from_term(inner)?;
                Some(Self {
                    coeff_x: l.coeff_x,
                    const_y: l.const_y.add(&Poly::constant(1))?,
                })
            }
            Term::Add(a, b) => {
                let la = Self::from_term(a)?;
                let lb = Self::from_term(b)?;
                Some(Self {
                    coeff_x: la.coeff_x.add(&lb.coeff_x)?,
                    const_y: la.const_y.add(&lb.const_y)?,
                })
            }
            Term::Mul(a, b) => {
                let la = Self::from_term(a)?;
                let lb = Self::from_term(b)?;
                // Non-linear in x if both factors contain x
                if !la.coeff_x.coeffs.is_empty() && !lb.coeff_x.coeffs.is_empty() {
                    return None;
                }
                let cx1 = la.coeff_x.mul(&lb.const_y)?;
                let cx2 = lb.coeff_x.mul(&la.const_y)?;
                Some(Self {
                    coeff_x: cx1.add(&cx2)?,
                    const_y: la.const_y.mul(&lb.const_y)?,
                })
            }
        }
    }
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
            Some(Decision::Unique(0))
        }
        Some(0) => {
            let c0 = num.coeffs[0];
            if c0 % denom == 0 {
                let x = c0 / denom;
                if x >= 0 {
                    return Some(Decision::Unique(x as u128));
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
                let mut found_residue = false;
                for r in 0..abs_d {
                    let val = num.eval(r)?;
                    if val % denom == 0 {
                        found_residue = true;
                        break;
                    }
                }
                if found_residue {
                    return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany));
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
    let l = LinearInX::from_term(lhs)?;
    let r = LinearInX::from_term(rhs)?;

    // A(y) * x = B(y)
    let a = l.coeff_x.sub(&r.coeff_x)?;
    let b = r.const_y.sub(&l.const_y)?;

    // Case 1: A(y) == 0 (x cancels out)
    let Some(deg_a) = a.degree() else {
        let b_roots = b.roots_in_nat()?;
        return if b_roots.is_empty() {
            Some(Decision::NotUnique(NotUniqueReason::Unsatisfiable))
        } else {
            Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany))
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
                return Some(Decision::NotUnique(NotUniqueReason::InfinitelyMany));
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
    let mut sols = BTreeSet::new();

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
                        let by = b.eval(yu)?;
                        if by % ay == 0 {
                            let x = by / ay;
                            if x >= 0 {
                                sols.insert(x as u128);
                                if sols.len() >= 2 {
                                    return Some(true);
                                }
                            }
                        }
                    }
                }
            }
            Some(false)
        };

        let mut d: u128 = 1;
        while d.saturating_mul(d) <= abs_r0 {
            if abs_r0 % d == 0 {
                let d_i = i128::try_from(d).ok()?;
                if test_divisor(d_i)? || test_divisor(d_i.checked_neg()?)? {
                    let mut it = sols.iter();
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        *it.next().unwrap(),
                        *it.next().unwrap(),
                    )));
                }
                let q_div = abs_r0 / d;
                if q_div != d {
                    let q_i = i128::try_from(q_div).ok()?;
                    if test_divisor(q_i)? || test_divisor(q_i.checked_neg()?)? {
                        let mut it = sols.iter();
                        return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                            *it.next().unwrap(),
                            *it.next().unwrap(),
                        )));
                    }
                }
            }
            d += 1;
        }

        return Some(SolutionSet::Finite(sols).into_decision());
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
        let by = b.eval(y)?;
        if by % ay == 0 {
            let x = by / ay;
            if x >= 0 {
                sols.insert(x as u128);
                if sols.len() >= 2 {
                    let mut it = sols.iter();
                    return Some(Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                        *it.next().unwrap(),
                        *it.next().unwrap(),
                    )));
                }
            }
        }
    }

    Some(SolutionSet::Finite(sols).into_decision())
}

/// Decide whether `formula` (with free variable `x = Var(0)`) is satisfied by
/// a unique `k ∈ N`.
pub fn decide(formula: &Formula, config: &DeciderConfig) -> Decision {
    // Stage 1: Free variable check
    if !formula.has_free_var() {
        return Decision::NotUnique(NotUniqueReason::NoFreeVar);
    }

    // Stage 2: Equivalence-preserving simplification & quantifier elimination
    let simplified = simplify(formula, 0);
    if !simplified.has_free_var() {
        if is_contradiction(&simplified) {
            return Decision::NotUnique(NotUniqueReason::Unsatisfiable);
        }
        if is_tautology(&simplified) {
            return Decision::NotUnique(NotUniqueReason::InfinitelyMany);
        }
        return Decision::NotUnique(NotUniqueReason::NoFreeVar);
    }

    // Stage 3: Exact univariate polynomial solver for quantifier-free formulas
    if simplified.is_quantifier_free() {
        if let Some(set) = solve_qf(&simplified, 0, &[]) {
            return set.into_decision();
        }
    }

    // Stage 3.5: Exact polynomial-division solver for `∃y1. P(x, y1) = Q(x, y1)` linear in x
    if let Formula::Exists(body) = &simplified {
        if let Formula::Eq(lhs, rhs) = body.as_ref() {
            if let Some(decision) = solve_exists_linear_in_x(lhs, rhs) {
                return decision;
            }
        }
    }

    // Stage 4: Conjunction candidate filtering (if QF conjuncts restrict x to a finite set)
    let mut conjuncts = Vec::new();
    flatten_and(&simplified, &mut conjuncts);
    if conjuncts.len() > 1 {
        let mut qf_set = SolutionSet::all();
        let mut quantified = Vec::new();
        for c in conjuncts {
            if c.is_quantifier_free() {
                if let Some(s) = solve_qf(c, 0, &[]) {
                    qf_set = qf_set.intersect(s);
                    if qf_set.is_empty() {
                        return Decision::NotUnique(NotUniqueReason::Unsatisfiable);
                    }
                } else {
                    quantified.push(c);
                }
            } else {
                quantified.push(c);
            }
        }

        if let SolutionSet::Finite(candidates) = qf_set {
            let mut trues = Vec::new();
            let mut has_unknown = false;
            let mut env = vec![0u128];
            for k in candidates {
                env[0] = k;
                let mut status = TriBool::True;
                for q in &quantified {
                    status = status.and(eval_formula(q, &mut env, config.inner_quantifier_limit));
                    if status == TriBool::False {
                        break;
                    }
                }
                match status {
                    TriBool::True => {
                        trues.push(k);
                        if trues.len() >= 2 {
                            return Decision::NotUnique(NotUniqueReason::MultipleSolutions(
                                trues[0], trues[1],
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
                return match trues.len() {
                    0 => Decision::NotUnique(NotUniqueReason::Unsatisfiable),
                    1 => Decision::Unique(trues[0]),
                    _ => unreachable!(),
                };
            }
        }
    }

    // Stage 5: Witness search for 2+ solutions
    let mut first_witness: Option<u128> = None;
    let mut env = vec![0u128];
    for k in 0..=config.witness_limit {
        env[0] = k;
        if eval_formula(&simplified, &mut env, config.inner_quantifier_limit) == TriBool::True {
            if let Some(k1) = first_witness {
                return Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k));
            }
            first_witness = Some(k);
        }
    }

    // Stage 6: Optional Z3 fallback
    if config.use_z3 {
        let z3_res = z3_solver::decide_with_z3(&simplified, &config.z3_path, config.z3_timeout_ms);
        return match (z3_res, first_witness) {
            (Decision::Holdout, Some(k)) => Decision::HoldoutWithWitness(k),
            (other, _) => other,
        };
    }

    match first_witness {
        Some(k) => Decision::HoldoutWithWitness(k),
        None => Decision::Holdout,
    }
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
        assert_eq!(decide(&f1, &cfg), Decision::Unique(1));

        // x * x = x -> MultipleSolutions(0, 1)
        let f2 = Formula::eq(Term::mul(Term::var(0), Term::var(0)), Term::var(0));
        assert_eq!(
            decide(&f2, &cfg),
            Decision::NotUnique(NotUniqueReason::MultipleSolutions(0, 1))
        );

        // x * x = S^4(0) -> Unique(2)
        let f3 = Formula::eq(Term::mul(Term::var(0), Term::var(0)), Term::numeral(4));
        assert_eq!(decide(&f3, &cfg), Decision::Unique(2));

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

        // x + 0 = x -> InfinitelyMany
        let f6 = Formula::eq(Term::add(Term::var(0), Term::zero()), Term::var(0));
        assert_eq!(
            decide(&f6, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany)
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
        assert_eq!(decide(&f1, &cfg), Decision::Unique(4));

        // ∃y1. (x = y1 + y1) -> InfinitelyMany (all even numbers)
        let f2 = Formula::exists(Formula::eq(
            Term::var(0),
            Term::add(Term::var(1), Term::var(1)),
        ));
        assert_eq!(
            decide(&f2, &cfg),
            Decision::NotUnique(NotUniqueReason::InfinitelyMany)
        );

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
        assert_eq!(decide(&f4, &cfg), Decision::Unique(1));

        // ∃y1. (y1 * y1 = S^4(0) ∧ x = S(y1)) -> Unique(3)
        let f5 = Formula::exists(Formula::and(
            Formula::eq(Term::mul(Term::var(1), Term::var(1)), Term::numeral(4)),
            Formula::eq(Term::var(0), Term::succ(Term::var(1))),
        ));
        assert_eq!(decide(&f5, &cfg), Decision::Unique(3));

        // ∃y1. (x * x = S(x * y1)) -> quadratic in x, has witness x = 1 (y1 = 0), so HoldoutWithWitness(1)
        let f6 = Formula::exists(Formula::eq(
            Term::mul(Term::var(0), Term::var(0)),
            Term::succ(Term::mul(Term::var(0), Term::var(1))),
        ));
        assert_eq!(decide(&f6, &cfg), Decision::HoldoutWithWitness(1));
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
        assert_eq!(decide(&f13, &cfg), Decision::Unique(18));

        // Size 14: ∃y1. S(x * SSy1) = y1 * S(y1 * y1) -> Unique(67)
        let f14 = Formula::exists(Formula::eq(
            Term::succ(Term::mul(x.clone(), Term::succ(Term::succ(y.clone())))),
            Term::mul(y.clone(), Term::succ(Term::mul(y.clone(), y.clone()))),
        ));
        assert_eq!(f14.size(), 14);
        assert_eq!(decide(&f14, &cfg), Decision::Unique(67));

        // Size 15: ∃y1. y1 * S(y1 * y1) = S(x * SSSy1) -> Unique(709)
        let f15 = Formula::exists(Formula::eq(
            Term::mul(y.clone(), Term::succ(Term::mul(y.clone(), y.clone()))),
            Term::succ(Term::mul(
                x.clone(),
                Term::succ(Term::succ(Term::succ(y.clone()))),
            )),
        ));
        assert_eq!(f15.size(), 15);
        assert_eq!(decide(&f15, &cfg), Decision::Unique(709));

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
        assert_eq!(decide(&f17, &cfg), Decision::Unique(661_650));

        // Nonlinear denominator: ∃y1. x * S(y1 * y1) = S(y1 * (y1 * y1))
        // y^3 + 1 = y(y^2 + 1) + (1 - y), so (y^2 + 1) | (y - 1) => y = 0 (x = 1) and y = 1 (x = 1) -> Unique(1)!
        let f_quad_den = Formula::exists(Formula::eq(
            Term::mul(x.clone(), Term::succ(Term::mul(y.clone(), y.clone()))),
            Term::succ(Term::mul(y.clone(), Term::mul(y.clone(), y.clone()))),
        ));
        assert_eq!(decide(&f_quad_den, &cfg), Decision::Unique(1));
    }

    #[test]
    fn soundness_crosscheck_small_sizes() {
        let cfg = DeciderConfig::default();
        for s in 3..=6 {
            for f in collect_formulas(s, EnumConfig::default()) {
                match decide(&f, &cfg) {
                    Decision::Unique(k) => {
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
                    Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2)) => {
                        assert_ne!(k1, k2);
                        let mut env = vec![k1];
                        assert_eq!(eval_formula(&f, &mut env, 16), TriBool::True);
                        env[0] = k2;
                        assert_eq!(eval_formula(&f, &mut env, 16), TriBool::True);
                    }
                    _ => {}
                }
            }
        }
    }
}
