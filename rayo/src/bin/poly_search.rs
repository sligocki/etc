//! Dedicated high-speed, bounded-memory champion finder for polynomial-division
//! formulas of the form:
//!   `∃y1. S^a(x * S^c(y1)) = P(y1)`   (AST size `n = 5 + a + c + size(P)`)
//!
//! Materializes deduplicated `y1`-polynomials up to `table_cap` (default 18,
//! ~15 MB RAM) and streams larger `P(y1)` on the fly across Rayon threads with
//! zero-allocation stack expression references, using a fast `i128`/`u64`
//! Remainder Theorem + Miller-Rabin path and `BigUint` for computing champions.

use std::collections::{BTreeSet, HashSet};
use std::env;
use std::process;
use std::thread;
use std::time::Instant;

use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use rayon::prelude::*;

use rayo::formula::{Formula, Term};

/// Default max polynomial AST size materialized in memory; larger sizes are
/// streamed on the fly so peak RAM stays flat (~15-30 MB) even at `n = 35+`.
const DEFAULT_TABLE_CAP: usize = 18;

#[derive(Debug, Clone, Copy)]
enum Op {
    Zero,
    VarY,
    Succ(u32),
    Add(u32, u32),
    Mul(u32, u32),
}

struct YPolyNode {
    /// Non-negative coefficients `c_0, c_1, ..., c_d` (trimmed).
    coeffs: Vec<u128>,
    op: Op,
    starts_with_succ: bool,
}

impl YPolyNode {
    fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn is_one(&self) -> bool {
        self.coeffs.len() == 1 && self.coeffs[0] == 1
    }
}

/// Zero-allocation stack reference to a streamed polynomial expression;
/// converted into a `Term` only when a new champion is discovered.
enum ExprRef<'a> {
    Table(u32),
    Succ(&'a ExprRef<'a>),
    Add(u32, &'a ExprRef<'a>),
    Mul(u32, &'a ExprRef<'a>),
    AddBoth(&'a ExprRef<'a>, &'a ExprRef<'a>),
    MulBoth(&'a ExprRef<'a>, &'a ExprRef<'a>),
}

impl<'a> ExprRef<'a> {
    fn to_term(&self, table: &YPolyTable) -> Term {
        match self {
            ExprRef::Table(id) => table.reconstruct_term(*id),
            ExprRef::Succ(inner) => Term::succ(inner.to_term(table)),
            ExprRef::Add(a, b) => Term::add(table.reconstruct_term(*a), b.to_term(table)),
            ExprRef::Mul(a, b) => Term::mul(table.reconstruct_term(*a), b.to_term(table)),
            ExprRef::AddBoth(a, b) => Term::add(a.to_term(table), b.to_term(table)),
            ExprRef::MulBoth(a, b) => Term::mul(a.to_term(table), b.to_term(table)),
        }
    }
}

struct YPolyTable {
    nodes: Vec<YPolyNode>,
    by_size: Vec<Vec<u32>>,
}

#[inline]
fn coeffs_is_zero(c: &[u128]) -> bool {
    c.is_empty()
}

#[inline]
fn coeffs_is_one(c: &[u128]) -> bool {
    c.len() == 1 && c[0] == 1
}

#[inline]
fn coeffs_degree(c: &[u128]) -> usize {
    c.len().saturating_sub(1)
}

fn poly_add(a: &[u128], b: &[u128]) -> Option<Vec<u128>> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let va = a.get(i).copied().unwrap_or(0);
        let vb = b.get(i).copied().unwrap_or(0);
        out.push(va.checked_add(vb)?);
    }
    while matches!(out.last(), Some(&0)) {
        out.pop();
    }
    Some(out)
}

fn poly_succ(a: &[u128]) -> Option<Vec<u128>> {
    if a.is_empty() {
        return Some(vec![1]);
    }
    let mut out = a.to_vec();
    out[0] = out[0].checked_add(1)?;
    Some(out)
}

fn poly_mul(a: &[u128], b: &[u128]) -> Option<Vec<u128>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let mut out = vec![0u128; a.len() + b.len() - 1];
    for (i, &va) in a.iter().enumerate() {
        if va == 0 {
            continue;
        }
        for (j, &vb) in b.iter().enumerate() {
            if vb == 0 {
                continue;
            }
            let prod = va.checked_mul(vb)?;
            out[i + j] = out[i + j].checked_add(prod)?;
        }
    }
    while matches!(out.last(), Some(&0)) {
        out.pop();
    }
    Some(out)
}

/// Fast `i128` evaluation of `P(-c)` returning `None` on overflow.
#[inline]
fn eval_neg_i128(coeffs: &[u128], c: u64) -> Option<i128> {
    let neg_c = -(c as i128);
    let mut acc: i128 = 0;
    for &coeff in coeffs.iter().rev() {
        let ci = i128::try_from(coeff).ok()?;
        acc = acc.checked_mul(neg_c)?.checked_add(ci)?;
    }
    Some(acc)
}

/// Exact `BigInt` evaluation of `P(-c)`.
fn eval_neg_big(coeffs: &[u128], c: u64) -> BigInt {
    let neg_c = -BigInt::from(c);
    let mut acc = BigInt::zero();
    for &coeff in coeffs.iter().rev() {
        acc = acc * &neg_c + BigInt::from(coeff);
    }
    acc
}

/// Exact `BigUint` evaluation of `P(y)` for `y >= 0`.
fn eval_biguint(coeffs: &[u128], y: &BigUint) -> BigUint {
    let mut acc = BigUint::zero();
    for &coeff in coeffs.iter().rev() {
        acc = acc * y + BigUint::from(coeff);
    }
    acc
}

impl YPolyTable {
    /// Build deduplicated table of minimal-AST-size `y1`-polynomials up to `max_size`.
    fn build(max_size: usize) -> Self {
        let mut nodes = Vec::new();
        let mut by_size = vec![Vec::new(); max_size + 1];
        let mut seen: HashSet<Vec<u128>> = HashSet::new();

        if max_size >= 1 {
            nodes.push(YPolyNode {
                coeffs: Vec::new(),
                op: Op::Zero,
                starts_with_succ: false,
            });
            seen.insert(Vec::new());
            by_size[1].push(0);

            nodes.push(YPolyNode {
                coeffs: vec![0, 1],
                op: Op::VarY,
                starts_with_succ: false,
            });
            seen.insert(vec![0, 1]);
            by_size[1].push(1);
        }

        for s in 2..=max_size {
            let mut cur_ids = Vec::new();

            if s >= 3 {
                let rem = s - 1;
                for sa in 1..=(rem / 2) {
                    let sb = rem - sa;
                    let list_a = &by_size[sa];
                    let list_b = &by_size[sb];

                    if sa < sb {
                        for &ia in list_a {
                            let na = &nodes[ia as usize];
                            if na.is_zero() {
                                continue;
                            }
                            let a_succ = na.starts_with_succ;
                            let a_one = na.is_one();
                            let a_coeffs = na.coeffs.clone();
                            for &ib in list_b {
                                let (add_c, mul_c) = {
                                    let nb = &nodes[ib as usize];
                                    if nb.is_zero() {
                                        continue;
                                    }
                                    let add_c = if !a_succ && !nb.starts_with_succ {
                                        poly_add(&a_coeffs, &nb.coeffs)
                                    } else {
                                        None
                                    };
                                    let mul_c = if !a_one && !nb.is_one() {
                                        poly_mul(&a_coeffs, &nb.coeffs)
                                    } else {
                                        None
                                    };
                                    (add_c, mul_c)
                                };
                                if let Some(c) = add_c {
                                    if seen.insert(c.clone()) {
                                        let id = nodes.len() as u32;
                                        nodes.push(YPolyNode {
                                            coeffs: c,
                                            op: Op::Add(ia, ib),
                                            starts_with_succ: false,
                                        });
                                        cur_ids.push(id);
                                    }
                                }
                                if let Some(c) = mul_c {
                                    if seen.insert(c.clone()) {
                                        let id = nodes.len() as u32;
                                        nodes.push(YPolyNode {
                                            coeffs: c,
                                            op: Op::Mul(ia, ib),
                                            starts_with_succ: false,
                                        });
                                        cur_ids.push(id);
                                    }
                                }
                            }
                        }
                    } else {
                        for idx_a in 0..list_a.len() {
                            let ia = list_a[idx_a];
                            let na = &nodes[ia as usize];
                            if na.is_zero() {
                                continue;
                            }
                            let a_succ = na.starts_with_succ;
                            let a_one = na.is_one();
                            let a_coeffs = na.coeffs.clone();
                            for &ib in &list_a[idx_a..] {
                                let (add_c, mul_c) = {
                                    let nb = &nodes[ib as usize];
                                    if nb.is_zero() {
                                        continue;
                                    }
                                    let add_c = if !a_succ && !nb.starts_with_succ {
                                        poly_add(&a_coeffs, &nb.coeffs)
                                    } else {
                                        None
                                    };
                                    let mul_c = if !a_one && !nb.is_one() {
                                        poly_mul(&a_coeffs, &nb.coeffs)
                                    } else {
                                        None
                                    };
                                    (add_c, mul_c)
                                };
                                if let Some(c) = add_c {
                                    if seen.insert(c.clone()) {
                                        let id = nodes.len() as u32;
                                        nodes.push(YPolyNode {
                                            coeffs: c,
                                            op: Op::Add(ia, ib),
                                            starts_with_succ: false,
                                        });
                                        cur_ids.push(id);
                                    }
                                }
                                if let Some(c) = mul_c {
                                    if seen.insert(c.clone()) {
                                        let id = nodes.len() as u32;
                                        nodes.push(YPolyNode {
                                            coeffs: c,
                                            op: Op::Mul(ia, ib),
                                            starts_with_succ: false,
                                        });
                                        cur_ids.push(id);
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Succ(t) where size(t) = s - 1
            for &it in &by_size[s - 1] {
                let c_opt = poly_succ(&nodes[it as usize].coeffs);
                if let Some(c) = c_opt {
                    if seen.insert(c.clone()) {
                        let id = nodes.len() as u32;
                        nodes.push(YPolyNode {
                            coeffs: c,
                            op: Op::Succ(it),
                            starts_with_succ: true,
                        });
                        cur_ids.push(id);
                    }
                }
            }

            by_size[s] = cur_ids;
        }

        // `seen` is dropped here, freeing ~half the build-time memory immediately.
        Self { nodes, by_size }
    }

    fn cap(&self) -> usize {
        self.by_size.len().saturating_sub(1)
    }

    fn reconstruct_term(&self, id: u32) -> Term {
        match self.nodes[id as usize].op {
            Op::Zero => Term::zero(),
            Op::VarY => Term::var(1),
            Op::Succ(t) => Term::succ(self.reconstruct_term(t)),
            Op::Add(a, b) => Term::add(self.reconstruct_term(a), self.reconstruct_term(b)),
            Op::Mul(a, b) => Term::mul(self.reconstruct_term(a), self.reconstruct_term(b)),
        }
    }

    /// Stream all `y`-polynomials of size `s` without allocating a table beyond `cap()`.
    fn visit_polys(&self, s: usize, emit: &mut dyn FnMut(&[u128], bool, &ExprRef<'_>)) {
        if s == 0 {
            return;
        }
        if s <= self.cap() {
            for &id in &self.by_size[s] {
                let node = &self.nodes[id as usize];
                let expr = ExprRef::Table(id);
                emit(&node.coeffs, node.starts_with_succ, &expr);
            }
            return;
        }

        // 1. Succ(t) where size(t) = s - 1
        self.visit_polys(s - 1, &mut |tc, _ts, t_expr| {
            if let Some(c) = poly_succ(tc) {
                let expr = ExprRef::Succ(t_expr);
                emit(&c, true, &expr);
            }
        });

        // 2. Add(a, b) and Mul(a, b) where sa + sb = s - 1, sa <= sb
        if s >= 3 {
            let rem = s - 1;
            for sa in 1..=(rem / 2) {
                let sb = rem - sa;
                if sa < sb {
                    if sa <= self.cap() {
                        self.visit_polys(sb, &mut |bc, b_succ, b_expr| {
                            if coeffs_is_zero(bc) {
                                return;
                            }
                            let b_one = coeffs_is_one(bc);
                            for &ia in &self.by_size[sa] {
                                let na = &self.nodes[ia as usize];
                                if na.is_zero() {
                                    continue;
                                }
                                if !na.starts_with_succ && !b_succ {
                                    if let Some(c) = poly_add(&na.coeffs, bc) {
                                        let expr = ExprRef::Add(ia, b_expr);
                                        emit(&c, false, &expr);
                                    }
                                }
                                if !na.is_one() && !b_one {
                                    if let Some(c) = poly_mul(&na.coeffs, bc) {
                                        let expr = ExprRef::Mul(ia, b_expr);
                                        emit(&c, false, &expr);
                                    }
                                }
                            }
                        });
                    } else {
                        self.visit_polys(sa, &mut |ac, a_succ, a_expr| {
                            if coeffs_is_zero(ac) {
                                return;
                            }
                            let a_one = coeffs_is_one(ac);
                            self.visit_polys(sb, &mut |bc, b_succ, b_expr| {
                                if coeffs_is_zero(bc) {
                                    return;
                                }
                                if !a_succ && !b_succ {
                                    if let Some(c) = poly_add(ac, bc) {
                                        let expr = ExprRef::AddBoth(a_expr, b_expr);
                                        emit(&c, false, &expr);
                                    }
                                }
                                if !a_one && !coeffs_is_one(bc) {
                                    if let Some(c) = poly_mul(ac, bc) {
                                        let expr = ExprRef::MulBoth(a_expr, b_expr);
                                        emit(&c, false, &expr);
                                    }
                                }
                            });
                        });
                    }
                } else if sa <= self.cap() {
                    let list = &self.by_size[sa];
                    for (idx_a, &ia) in list.iter().enumerate() {
                        let na = &self.nodes[ia as usize];
                        if na.is_zero() {
                            continue;
                        }
                        for &ib in &list[idx_a..] {
                            let nb = &self.nodes[ib as usize];
                            if nb.is_zero() {
                                continue;
                            }
                            let b_expr = ExprRef::Table(ib);
                            if !na.starts_with_succ && !nb.starts_with_succ {
                                if let Some(c) = poly_add(&na.coeffs, &nb.coeffs) {
                                    let expr = ExprRef::Add(ia, &b_expr);
                                    emit(&c, false, &expr);
                                }
                            }
                            if !na.is_one() && !nb.is_one() {
                                if let Some(c) = poly_mul(&na.coeffs, &nb.coeffs) {
                                    let expr = ExprRef::Mul(ia, &b_expr);
                                    emit(&c, false, &expr);
                                }
                            }
                        }
                    }
                } else {
                    self.visit_polys(sa, &mut |ac, a_succ, a_expr| {
                        if coeffs_is_zero(ac) {
                            return;
                        }
                        let a_one = coeffs_is_one(ac);
                        self.visit_polys(sb, &mut |bc, b_succ, b_expr| {
                            if coeffs_is_zero(bc) || ac > bc {
                                return;
                            }
                            if !a_succ && !b_succ {
                                if let Some(c) = poly_add(ac, bc) {
                                    let expr = ExprRef::AddBoth(a_expr, b_expr);
                                    emit(&c, false, &expr);
                                }
                            }
                            if !a_one && !coeffs_is_one(bc) {
                                if let Some(c) = poly_mul(ac, bc) {
                                    let expr = ExprRef::MulBoth(a_expr, b_expr);
                                    emit(&c, false, &expr);
                                }
                            }
                        });
                    });
                }
            }
        }
    }

    /// Parallel streaming fold over all `y`-polynomials of size `s`.
    fn par_fold_polys<T>(
        &self,
        s: usize,
        identity: &(dyn Fn() -> T + Sync),
        fold_op: &(dyn Fn(&mut T, &[u128], bool, &ExprRef<'_>) + Sync),
        reduce_op: &(dyn Fn(T, T) -> T + Sync),
    ) -> T
    where
        T: Send,
    {
        if s == 0 {
            return identity();
        }
        if s <= self.cap() {
            return self.by_size[s]
                .par_iter()
                .fold(identity, |mut acc, &id| {
                    let node = &self.nodes[id as usize];
                    let expr = ExprRef::Table(id);
                    fold_op(&mut acc, &node.coeffs, node.starts_with_succ, &expr);
                    acc
                })
                .reduce(identity, reduce_op);
        }

        let (succ_res, bin_res) = rayon::join(
            || {
                let wrapped = |acc: &mut T, tc: &[u128], _ts: bool, t_expr: &ExprRef<'_>| {
                    if let Some(c) = poly_succ(tc) {
                        let expr = ExprRef::Succ(t_expr);
                        fold_op(acc, &c, true, &expr);
                    }
                };
                self.par_fold_polys(s - 1, identity, &wrapped, reduce_op)
            },
            || {
                if s < 3 {
                    return identity();
                }
                let rem = s - 1;
                (1..=(rem / 2))
                    .into_par_iter()
                    .map(|sa| {
                        let sb = rem - sa;
                        if sa < sb {
                            if sa <= self.cap() {
                                let wrapped =
                                    |acc: &mut T, bc: &[u128], b_succ: bool, b_expr: &ExprRef<'_>| {
                                        if coeffs_is_zero(bc) {
                                            return;
                                        }
                                        let b_one = coeffs_is_one(bc);
                                        for &ia in &self.by_size[sa] {
                                            let na = &self.nodes[ia as usize];
                                            if na.is_zero() {
                                                continue;
                                            }
                                            if !na.starts_with_succ && !b_succ {
                                                if let Some(c) = poly_add(&na.coeffs, bc) {
                                                    let expr = ExprRef::Add(ia, b_expr);
                                                    fold_op(acc, &c, false, &expr);
                                                }
                                            }
                                            if !na.is_one() && !b_one {
                                                if let Some(c) = poly_mul(&na.coeffs, bc) {
                                                    let expr = ExprRef::Mul(ia, b_expr);
                                                    fold_op(acc, &c, false, &expr);
                                                }
                                            }
                                        }
                                    };
                                self.par_fold_polys(sb, identity, &wrapped, reduce_op)
                            } else {
                                let wrapped =
                                    |acc: &mut T, ac: &[u128], a_succ: bool, a_expr: &ExprRef<'_>| {
                                        if coeffs_is_zero(ac) {
                                            return;
                                        }
                                        let a_one = coeffs_is_one(ac);
                                        self.visit_polys(sb, &mut |bc, b_succ, b_expr| {
                                            if coeffs_is_zero(bc) {
                                                return;
                                            }
                                            if !a_succ && !b_succ {
                                                if let Some(c) = poly_add(ac, bc) {
                                                    let expr = ExprRef::AddBoth(a_expr, b_expr);
                                                    fold_op(acc, &c, false, &expr);
                                                }
                                            }
                                            if !a_one && !coeffs_is_one(bc) {
                                                if let Some(c) = poly_mul(ac, bc) {
                                                    let expr = ExprRef::MulBoth(a_expr, b_expr);
                                                    fold_op(acc, &c, false, &expr);
                                                }
                                            }
                                        });
                                    };
                                self.par_fold_polys(sa, identity, &wrapped, reduce_op)
                            }
                        } else if sa <= self.cap() {
                            let list = &self.by_size[sa];
                            (0..list.len())
                                .into_par_iter()
                                .fold(identity, |mut acc, idx_a| {
                                    let ia = list[idx_a];
                                    let na = &self.nodes[ia as usize];
                                    if na.is_zero() {
                                        return acc;
                                    }
                                    for &ib in &list[idx_a..] {
                                        let nb = &self.nodes[ib as usize];
                                        if nb.is_zero() {
                                            continue;
                                        }
                                        let b_expr = ExprRef::Table(ib);
                                        if !na.starts_with_succ && !nb.starts_with_succ {
                                            if let Some(c) = poly_add(&na.coeffs, &nb.coeffs) {
                                                let expr = ExprRef::Add(ia, &b_expr);
                                                fold_op(&mut acc, &c, false, &expr);
                                            }
                                        }
                                        if !na.is_one() && !nb.is_one() {
                                            if let Some(c) = poly_mul(&na.coeffs, &nb.coeffs) {
                                                let expr = ExprRef::Mul(ia, &b_expr);
                                                fold_op(&mut acc, &c, false, &expr);
                                            }
                                        }
                                    }
                                    acc
                                })
                                .reduce(identity, reduce_op)
                        } else {
                            let wrapped =
                                |acc: &mut T, ac: &[u128], a_succ: bool, a_expr: &ExprRef<'_>| {
                                    if coeffs_is_zero(ac) {
                                        return;
                                    }
                                    let a_one = coeffs_is_one(ac);
                                    self.visit_polys(sb, &mut |bc, b_succ, b_expr| {
                                        if coeffs_is_zero(bc) || ac > bc {
                                            return;
                                        }
                                        if !a_succ && !b_succ {
                                            if let Some(c) = poly_add(ac, bc) {
                                                let expr = ExprRef::AddBoth(a_expr, b_expr);
                                                fold_op(acc, &c, false, &expr);
                                            }
                                        }
                                        if !a_one && !coeffs_is_one(bc) {
                                            if let Some(c) = poly_mul(ac, bc) {
                                                let expr = ExprRef::MulBoth(a_expr, b_expr);
                                                fold_op(acc, &c, false, &expr);
                                            }
                                        }
                                    });
                                };
                            self.par_fold_polys(sa, identity, &wrapped, reduce_op)
                        }
                    })
                    .reduce(identity, reduce_op)
            },
        );

        reduce_op(succ_res, bin_res)
    }
}

fn build_formula(a: usize, c: usize, rhs: Term) -> Formula {
    let mut y_plus_c = Term::var(1);
    for _ in 0..c {
        y_plus_c = Term::succ(y_plus_c);
    }
    let mut lhs = Term::mul(Term::var(0), y_plus_c);
    for _ in 0..a {
        lhs = Term::succ(lhs);
    }
    Formula::exists(Formula::eq(lhs, rhs))
}

fn remap_var(t: &Term, from: u8, to: u8) -> Term {
    match t {
        Term::Zero => Term::Zero,
        Term::Var(v) if *v == from => Term::Var(to),
        Term::Var(v) => Term::Var(*v),
        Term::Succ(inner) => Term::succ(remap_var(inner, from, to)),
        Term::Add(a, b) => Term::add(remap_var(a, from, to), remap_var(b, from, to)),
        Term::Mul(a, b) => Term::mul(remap_var(a, from, to), remap_var(b, from, to)),
    }
}

fn build_pow_term(var: u8, k: usize) -> Term {
    let mut t = Term::var(var);
    for _ in 1..k {
        t = Term::mul(Term::var(var), t);
    }
    t
}

/// Build `∃y1. ∃y2. (y1 = q_of_y2 ∧ S^a(x * S^c(y2)) = r_of_y1_y2)`.
fn build_alias1_formula(a: usize, c: usize, q_of_y2: Term, r_of_y1_y2: Term) -> Formula {
    let mut y2_plus_c = Term::var(2);
    for _ in 0..c {
        y2_plus_c = Term::succ(y2_plus_c);
    }
    let mut lhs = Term::mul(Term::var(0), y2_plus_c);
    for _ in 0..a {
        lhs = Term::succ(lhs);
    }
    Formula::exists(Formula::exists(Formula::and(
        Formula::eq(Term::var(1), q_of_y2),
        Formula::eq(lhs, r_of_y1_y2),
    )))
}

/// Build `∃y1. ∃y2. ∃y3. (y2 = y3^m2 ∧ (y1 = y2^m1 ∧ S^a(x * S^c(y3)) = r_of_y1_y2_y3))`.
fn build_alias2_formula(
    a: usize,
    c: usize,
    m1: usize,
    m2: usize,
    r_of_y1_y2_y3: Term,
) -> Formula {
    let mut y3_plus_c = Term::var(3);
    for _ in 0..c {
        y3_plus_c = Term::succ(y3_plus_c);
    }
    let mut lhs = Term::mul(Term::var(0), y3_plus_c);
    for _ in 0..a {
        lhs = Term::succ(lhs);
    }
    Formula::exists(Formula::exists(Formula::exists(Formula::and(
        Formula::eq(Term::var(2), build_pow_term(3, m2)),
        Formula::and(
            Formula::eq(Term::var(1), build_pow_term(2, m1)),
            Formula::eq(lhs, r_of_y1_y2_y3),
        ),
    ))))
}

/// Evaluate a term over `Var(1)` (`u`) and `Var(2)` (`v`) in `i128` (fast path).
fn eval_term2_i128(t: &Term, u: i128, v: i128) -> Option<i128> {
    match t {
        Term::Zero => Some(0),
        Term::Var(1) => Some(u),
        Term::Var(2) => Some(v),
        Term::Var(_) => None,
        Term::Succ(inner) => eval_term2_i128(inner, u, v)?.checked_add(1),
        Term::Add(a, b) => eval_term2_i128(a, u, v)?.checked_add(eval_term2_i128(b, u, v)?),
        Term::Mul(a, b) => eval_term2_i128(a, u, v)?.checked_mul(eval_term2_i128(b, u, v)?),
    }
}

/// Evaluate a term over `Var(1)` (`u`) and `Var(2)` (`v`) in `BigInt`.
fn eval_term2_bigint(t: &Term, u: &BigInt, v: &BigInt) -> BigInt {
    match t {
        Term::Zero => BigInt::zero(),
        Term::Var(1) => u.clone(),
        Term::Var(2) => v.clone(),
        Term::Var(_) => BigInt::zero(),
        Term::Succ(inner) => eval_term2_bigint(inner, u, v) + 1,
        Term::Add(a, b) => eval_term2_bigint(a, u, v) + eval_term2_bigint(b, u, v),
        Term::Mul(a, b) => eval_term2_bigint(a, u, v) * eval_term2_bigint(b, u, v),
    }
}

/// Evaluate a term over `Var(1)` (`u`) and `Var(2)` (`v`) in `BigUint`.
fn eval_term2_biguint(t: &Term, u: &BigUint, v: &BigUint) -> BigUint {
    match t {
        Term::Zero => BigUint::zero(),
        Term::Var(1) => u.clone(),
        Term::Var(2) => v.clone(),
        Term::Var(_) => BigUint::zero(),
        Term::Succ(inner) => eval_term2_biguint(inner, u, v) + 1u32,
        Term::Add(a, b) => eval_term2_biguint(a, u, v) + eval_term2_biguint(b, u, v),
        Term::Mul(a, b) => eval_term2_biguint(a, u, v) * eval_term2_biguint(b, u, v),
    }
}

/// Build pruned 2-variable terms `R(Var(1), Var(2))` up to `max_size`.
fn build_rhs2_terms(max_size: usize) -> Vec<Vec<Term>> {
    let mut by_size: Vec<Vec<Term>> = vec![Vec::new(); max_size + 1];
    if max_size >= 1 {
        by_size[1] = vec![Term::Zero, Term::Var(1), Term::Var(2)];
    }

    let is_one_t = |t: &Term| matches!(t, Term::Succ(i) if **i == Term::Zero);

    for s in 2..=max_size {
        let mut cur = Vec::new();
        for t in &by_size[s - 1] {
            cur.push(Term::succ(t.clone()));
        }
        if s >= 3 {
            let rem = s - 1;
            for sa in 1..=(rem / 2) {
                let sb = rem - sa;
                let mut try_pair = |a: &Term, b: &Term| {
                    if *a == Term::Zero || *b == Term::Zero {
                        return;
                    }
                    let add_ok = !matches!(a, Term::Succ(_) | Term::Add(_, _))
                        && !matches!(b, Term::Succ(_))
                        && match b {
                            Term::Add(bh, _) => {
                                let bhs = bh.size();
                                sa < bhs || (sa == bhs && a <= bh.as_ref())
                            }
                            _ => true,
                        };
                    if add_ok {
                        cur.push(Term::add(a.clone(), b.clone()));
                    }
                    let mul_ok = !is_one_t(a)
                        && !is_one_t(b)
                        && !matches!(a, Term::Mul(_, _))
                        && match b {
                            Term::Mul(bh, _) => {
                                let bhs = bh.size();
                                sa < bhs || (sa == bhs && a <= bh.as_ref())
                            }
                            _ => true,
                        };
                    if mul_ok {
                        cur.push(Term::mul(a.clone(), b.clone()));
                    }
                };

                if sa < sb {
                    for a in &by_size[sa] {
                        for b in &by_size[sb] {
                            try_pair(a, b);
                        }
                    }
                } else {
                    let list = &by_size[sa];
                    for (i, a) in list.iter().enumerate() {
                        for b in &list[i..] {
                            try_pair(a, b);
                        }
                    }
                }
            }
        }
        cur.sort();
        by_size[s] = cur;
    }
    by_size
}

/// Check if `x * (y + c) + a = P(y)` has a provably unique (Rayo) or exact-min
/// (Mayo) prime-remainder solution where `rem_big = P(-c) - a` and `eval_p(y)` computes `P(y)`.
///
/// In Mayo mode, also accepts `|R| = m * q` with `1 <= m < c` and `q >= c` prime:
/// every divisor of `|R|` that is `>= c` has the form `d' * q` for `d' | m`, so
/// `min_{d' | m} x(d' * q)` is the exact minimum solution.
fn check_unique_prime_rem(
    rem_i128: Option<i128>,
    rem_big_fn: impl FnOnce() -> BigInt,
    eval_p: impl Fn(&BigUint) -> BigUint,
    a: u64,
    c: u64,
    mayo: bool,
) -> Option<BigUint> {
    if c < 2 {
        return None;
    }
    let a_big = BigUint::from(a);
    let c_big = BigUint::from(c);

    let min_over_cofactor_u64 = |m: u64, q: u64| -> Option<BigUint> {
        let mut best: Option<BigUint> = None;
        for d_prime in 1..=m {
            if m % d_prime == 0 {
                let d = d_prime * q;
                let y = BigUint::from(d - c);
                let py = eval_p(&y);
                if py >= a_big {
                    let num = py - &a_big;
                    let denom = BigUint::from(d);
                    debug_assert!((&num % &denom).is_zero());
                    let x = num / denom;
                    if best.as_ref().map_or(true, |b| x < *b) {
                        best = Some(x);
                    }
                }
            }
        }
        best
    };

    if let Some(r_i128) = rem_i128 {
        if r_i128 == 0 {
            return None;
        }
        let abs_u128 = r_i128.unsigned_abs();
        if let Ok(r_u64) = u64::try_from(abs_u128) {
            let max_m = if mayo { c - 1 } else { 1 };
            for m in 1..=max_m {
                if r_u64 % m == 0 {
                    let q = r_u64 / m;
                    if q >= c && is_prime_u64(q) {
                        return min_over_cofactor_u64(m, q);
                    }
                }
            }
            return None;
        }
    }

    let r = rem_big_fn();
    if r.is_zero() {
        return None;
    }
    let abs_r = r.magnitude();
    let max_m = if mayo { c - 1 } else { 1 };
    for m in 1..=max_m {
        let m_big = BigUint::from(m);
        if (abs_r % &m_big).is_zero() {
            let q = abs_r / &m_big;
            if q >= c_big && is_prime_big(&q) {
                let mut best: Option<BigUint> = None;
                for d_prime in 1..=m {
                    if m % d_prime == 0 {
                        let d = &q * BigUint::from(d_prime);
                        let y = &d - &c_big;
                        let py = eval_p(&y);
                        if py >= a_big {
                            let num = py - &a_big;
                            debug_assert!((&num % &d).is_zero());
                            let x = num / d;
                            if best.as_ref().map_or(true, |b| x < *b) {
                                best = Some(x);
                            }
                        }
                    }
                }
                return best;
            }
        }
    }
    None
}

/// Deterministic Miller-Rabin for `u64` (exact for all `n < 2^64`).
fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: &[u64] = &[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in SMALL {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }

    let mod_pow = |mut base: u128, mut exp: u64, m: u128| -> u128 {
        let mut res = 1u128;
        base %= m;
        while exp > 0 {
            if exp & 1 == 1 {
                res = (res * base) % m;
            }
            base = (base * base) % m;
            exp >>= 1;
        }
        res
    };

    const BASES: &[u64] = &[2, 325, 9375, 28178, 450775, 9780504, 1795265022];
    let n128 = n as u128;
    for &a in BASES {
        if a % n == 0 {
            continue;
        }
        let mut x = mod_pow(a as u128, d, n128);
        if x == 1 || x == n128 - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = (x * x) % n128;
            if x == n128 - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

/// Primality test for `BigUint` (exact for `< 2^64`, 24-base Miller-Rabin above).
fn is_prime_big(n: &BigUint) -> bool {
    if let Some(u) = n.to_u64() {
        return is_prime_u64(u);
    }
    if n.is_even() {
        return false;
    }
    const SMALL: &[u64] = &[
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ];
    for &p in SMALL {
        if (n % p).is_zero() {
            return false;
        }
    }

    let one = BigUint::one();
    let n_minus_1 = n - &one;
    let mut d = n_minus_1.clone();
    let mut s = 0u64;
    while d.is_even() {
        d >>= 1;
        s += 1;
    }

    const BASES: &[u64] = &[
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    ];
    for &a in BASES {
        let base = BigUint::from(a);
        let mut x = base.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = (&x * &x) % n;
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

/// If `∃y. x * (y + c) + a = P(y)` has a provably unique solution `x ∈ N`,
/// return `Some(x)`. Uses a fast zero-allocation `i128`/`u64` path before
/// touching `BigInt`/`BigUint`.
fn check_unique_div(coeffs: &[u128], a: u64, c: u64, mayo: bool) -> Option<BigUint> {
    if coeffs_degree(coeffs) == 0 {
        return None;
    }

    // Fast path: evaluate P(-c) - a in i128 without allocating BigInt
    if let Some(p_neg) = eval_neg_i128(coeffs, c) {
        if let Some(r_i128) = p_neg.checked_sub(a as i128) {
            if r_i128 == 0 {
                return None;
            }
            let abs_r_u128 = r_i128.unsigned_abs();
            if let Ok(r_u64) = u64::try_from(abs_r_u128) {
                if c >= 2 {
                    let max_m = if mayo { c - 1 } else { 1 };
                    for m in 1..=max_m {
                        if r_u64 % m == 0 {
                            let q = r_u64 / m;
                            if q >= c && is_prime_u64(q) {
                                let a_big = BigUint::from(a);
                                let mut best: Option<BigUint> = None;
                                for d_prime in 1..=m {
                                    if m % d_prime == 0 {
                                        let d = d_prime * q;
                                        let y = BigUint::from(d - c);
                                        let py = eval_biguint(coeffs, &y);
                                        if py >= a_big {
                                            let x = (py - &a_big) / BigUint::from(d);
                                            if best.as_ref().map_or(true, |b| x < *b) {
                                                best = Some(x);
                                            }
                                        }
                                    }
                                }
                                return best;
                            }
                        }
                    }
                }
                let small_limit = if c == 1 { 10_000 } else { c.saturating_mul(c) };
                if r_u64 <= small_limit {
                    let a_big = BigUint::from(a);
                    let mut sols = BTreeSet::new();
                    let mut d = 1u64;
                    while d.saturating_mul(d) <= r_u64 {
                        if r_u64 % d == 0 {
                            for &cand in &[d, r_u64 / d] {
                                if cand >= c {
                                    let y = BigUint::from(cand - c);
                                    let py = eval_biguint(coeffs, &y);
                                    if py >= a_big {
                                        let x = (py - &a_big) / BigUint::from(cand);
                                        sols.insert(x);
                                        if !mayo && sols.len() >= 2 {
                                            return None;
                                        }
                                    }
                                }
                            }
                        }
                        d += 1;
                    }
                    if mayo {
                        return sols.into_iter().next();
                    } else if sols.len() == 1 {
                        return sols.into_iter().next();
                    }
                }
                return None;
            }
        }
    }

    // Fallback for huge |R| > u64::MAX
    let r = eval_neg_big(coeffs, c) - BigInt::from(a);
    if r.is_zero() {
        return None;
    }
    let abs_r = r.magnitude();
    let c_big = BigUint::from(c);
    let a_big = BigUint::from(a);

    if c >= 2 {
        let max_m = if mayo { c - 1 } else { 1 };
        for m in 1..=max_m {
            let m_big = BigUint::from(m);
            if (abs_r % &m_big).is_zero() {
                let q = abs_r / &m_big;
                if q >= c_big && is_prime_big(&q) {
                    let mut best: Option<BigUint> = None;
                    for d_prime in 1..=m {
                        if m % d_prime == 0 {
                            let d = &q * BigUint::from(d_prime);
                            let y = &d - &c_big;
                            let py = eval_biguint(coeffs, &y);
                            if py >= a_big {
                                let num = py - &a_big;
                                debug_assert!((&num % &d).is_zero());
                                let x = num / d;
                                if best.as_ref().map_or(true, |b| x < *b) {
                                    best = Some(x);
                                }
                            }
                        }
                    }
                    return best;
                }
            }
        }
    }

    None
}

#[derive(Clone)]
struct Champion {
    base_x: BigUint,
    /// Exponents applied on top of `base_formula`, innermost-first.
    /// E.g., `[4, 4]` means `(base_x^4)^4 = base_x^16`.
    exponents: Vec<usize>,
    /// Precomputed `log10(value)` for fast O(1) comparison across arbitrary sizes.
    log10_val: f64,
    base_formula: Formula,
}

impl Champion {
    fn from_direct(x: BigUint, formula: Formula) -> Self {
        let log10_val = biguint_log10(&x);
        Self {
            base_x: x,
            exponents: Vec::new(),
            log10_val,
            base_formula: formula,
        }
    }

    fn with_power(&self, k: usize) -> Self {
        let mut exponents = self.exponents.clone();
        exponents.push(k);
        Self {
            base_x: self.base_x.clone(),
            exponents,
            log10_val: self.log10_val * (k as f64),
            base_formula: self.base_formula.clone(),
        }
    }

    fn total_exp(&self) -> Option<u32> {
        let mut prod: u32 = 1;
        for &k in &self.exponents {
            prod = prod.checked_mul(u32::try_from(k).ok()?)?;
        }
        Some(prod)
    }

    /// Compare two champions accurately (using exact BigUint when small, log10 otherwise).
    fn is_better_than(&self, other: &Self) -> bool {
        if (self.log10_val - other.log10_val).abs() > 1e-9 {
            return self.log10_val > other.log10_val;
        }
        if let (Some(a), Some(b)) = (self.exact_value_if_small(), other.exact_value_if_small()) {
            return a > b;
        }
        self.log10_val > other.log10_val
    }

    fn exact_value_if_small(&self) -> Option<BigUint> {
        if self.log10_val > 2000.0 {
            return None;
        }
        let exp = self.total_exp()?;
        Some(self.base_x.pow(exp))
    }

    fn format_value(&self) -> String {
        if let Some(val) = self.exact_value_if_small() {
            return format_big(&val);
        }
        let exp10 = self.log10_val.floor();
        let mantissa = 10f64.powf(self.log10_val - exp10);
        format!("{:.4}e{} ({}d)", mantissa, exp10 as u64, (exp10 as u64) + 1)
    }

    fn build_full_formula(&self) -> Formula {
        let mut f = self.base_formula.clone();
        for &k in &self.exponents {
            f = wrap_power(f, k);
        }
        f
    }
}

fn biguint_log10(n: &BigUint) -> f64 {
    if n.is_zero() {
        return f64::NEG_INFINITY;
    }
    let s = n.to_string();
    let len = s.len();
    let prefix_len = len.min(15);
    let prefix: f64 = s[..prefix_len].parse().unwrap_or(1.0);
    prefix.log10() + ((len - prefix_len) as f64)
}

fn shift_up_term(t: &Term) -> Term {
    match t {
        Term::Zero => Term::Zero,
        Term::Var(v) => Term::Var(*v + 1),
        Term::Succ(inner) => Term::succ(shift_up_term(inner)),
        Term::Add(a, b) => Term::add(shift_up_term(a), shift_up_term(b)),
        Term::Mul(a, b) => Term::mul(shift_up_term(a), shift_up_term(b)),
    }
}

fn shift_up_formula(f: &Formula) -> Formula {
    match f {
        Formula::Eq(a, b) => Formula::eq(shift_up_term(a), shift_up_term(b)),
        Formula::Not(inner) => Formula::not(shift_up_formula(inner)),
        Formula::And(a, b) => Formula::and(shift_up_formula(a), shift_up_formula(b)),
        Formula::Exists(body) => Formula::exists(shift_up_formula(body)),
    }
}

/// Wrap `inner(x)` into `∃y1. (x = y1^k ∧ inner[x := y1])`, adding `2k + 3` AST nodes.
fn wrap_power(inner: Formula, k: usize) -> Formula {
    let shifted = shift_up_formula(&inner);
    let mut pow = Term::var(1);
    for _ in 1..k {
        pow = Term::mul(Term::var(1), pow);
    }
    Formula::exists(Formula::and(Formula::eq(Term::var(0), pow), shifted))
}

fn format_big(n: &BigUint) -> String {
    let s = n.to_string();
    if s.len() <= 27 {
        s
    } else {
        let lead = &s[..1];
        let frac = &s[1..5];
        format!("{}.{}e{} ({}d)", lead, frac, s.len() - 1, s.len())
    }
}

fn print_usage() {
    eprintln!(
        "Usage: poly_search <size> [options]\n\
         \n\
         Searches formulas of the form `∃y. S^a(x * S^c(y)) = P(y)` and augments\n\
         them with optimal power chains `∃y1. (x = y1^k ∧ ...)` via DP.\n\
         \n\
         Options:\n\
           --up-to <N>       Run for each size from --from (default 13) up to N\n\
           --from <M>        Starting size for --up-to (default: 13)\n\
           --max-a <A>       Max outer S^a on LHS (default: 3)\n\
           --max-direct <M>  Max size for direct polynomial search (default: 33)\n\
           --no-aliases      Disable aliased P(y) search (1-alias & 2-alias)\n\
           --no-chains       Disable power-chain DP augmentation\n\
           --table-cap <S>   Max y-poly AST size kept in RAM (default: 18)\n\
           --pretty          Format formulas in compact math notation\n\
           --mayo            Search for Mayo_FOA (min solution) instead of Rayo_FOA\n\
           --threads <N>     Number of worker threads (default: available cores)\n\
           -h, --help        Show this help message"
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }

    let mut single_size: Option<usize> = None;
    let mut up_to: Option<usize> = None;
    let mut from_size: usize = 13;
    let mut max_a: usize = 3;
    let mut max_direct: usize = 33;
    let mut use_aliases = true;
    let mut use_chains = true;
    let mut table_cap: usize = DEFAULT_TABLE_CAP;
    let mut pretty = false;
    let mut mayo = false;
    let mut threads: usize = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                process::exit(0);
            }
            "--up-to" => {
                i += 1;
                up_to = Some(args[i].parse().expect("invalid --up-to"));
            }
            "--from" => {
                i += 1;
                from_size = args[i].parse().expect("invalid --from");
            }
            "--max-a" => {
                i += 1;
                max_a = args[i].parse().expect("invalid --max-a");
            }
            "--max-direct" => {
                i += 1;
                max_direct = args[i].parse().expect("invalid --max-direct");
            }
            "--no-aliases" => {
                use_aliases = false;
            }
            "--no-chains" => {
                use_chains = false;
            }
            "--table-cap" => {
                i += 1;
                table_cap = args[i].parse().expect("invalid --table-cap");
            }
            "--pretty" => {
                pretty = true;
            }
            "--mayo" => {
                mayo = true;
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse::<usize>().expect("invalid --threads").max(1);
            }
            other if !other.starts_with('-') => {
                single_size = Some(other.parse().expect("invalid size"));
            }
            other => {
                eprintln!("Unknown option: {}", other);
                print_usage();
                process::exit(1);
            }
        }
        i += 1;
    }

    let target_sizes: Vec<usize> = match (single_size, up_to) {
        (Some(s), None) => vec![s],
        (None, Some(max_s)) => (from_size..=max_s).collect(),
        _ => {
            eprintln!("Specify either <size> or --up-to <N>.");
            process::exit(1);
        }
    };

    let max_n = *target_sizes.iter().max().unwrap_or(&0);
    let direct_cap = if use_chains {
        max_n.min(max_direct)
    } else {
        max_n
    };
    let max_sp = direct_cap.saturating_sub(6).min(table_cap);

    let build_start = Instant::now();
    let table = YPolyTable::build(max_sp);
    let total_polys: usize = table.by_size.iter().map(Vec::len).sum();
    eprintln!(
        "Built {} distinct minimal y-polynomials up to size {} (cap={}) in {:.3}s",
        total_polys,
        max_sp,
        table_cap,
        build_start.elapsed().as_secs_f64()
    );

    // Precompute small alias definitions Q(y) (size 3..=9, deg >= 2) and
    // 2-variable RHS terms R(y1, y2) (size 1..=12) for aliased P(y) search.
    const MAX_ALIAS_Q_SIZE: usize = 9;
    const MAX_ALIAS_R_SIZE: usize = 12;
    let (alias_qs, rhs2_by_size): (Vec<(usize, u32)>, Vec<Vec<Term>>) = if use_aliases {
        let mut qs = Vec::new();
        for sq in 3..=MAX_ALIAS_Q_SIZE.min(table.cap()) {
            for &id in &table.by_size[sq] {
                if coeffs_degree(&table.nodes[id as usize].coeffs) >= 2 {
                    qs.push((sq, id));
                }
            }
        }
        let rhs2_all = build_rhs2_terms(MAX_ALIAS_R_SIZE);
        let rhs2_filtered: Vec<Vec<Term>> = rhs2_all
            .into_iter()
            .map(|list| {
                list.into_iter()
                    .filter(|t| (t.var_mask() & 2) != 0)
                    .collect()
            })
            .collect();
        (qs, rhs2_filtered)
    } else {
        (Vec::new(), Vec::new())
    };

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .expect("failed to build rayon thread pool");

    let target_set: HashSet<usize> = target_sizes.iter().copied().collect();
    let compute_start = if use_chains { 13.min(from_size) } else { from_size };

    let mut dp: Vec<Option<Champion>> = vec![None; max_n + 1];
    let mut rows: Vec<(usize, String, String, f64)> = Vec::new();

    for n in compute_start..=max_n {
        let t0 = Instant::now();

        // 1. Direct polynomial-division search (up to `direct_cap`)
        let mut best: Option<Champion> = if n <= direct_cap {
            pool.install(|| {
                let mut pairs = Vec::new();
                for a in 0..=max_a {
                    for c in 1.. {
                        if 5 + a + c + 1 > n {
                            break;
                        }
                        let sp = n - 5 - a - c;
                        pairs.push((a, c, sp));
                    }
                }

                pairs
                    .into_par_iter()
                    .filter_map(|(a, c, sp)| {
                        table.par_fold_polys(
                            sp,
                            &|| Option::<(BigUint, Term)>::None,
                            &|best_local: &mut Option<(BigUint, Term)>,
                              coeffs,
                              starts_with_succ,
                              expr| {
                                if a > 0 && starts_with_succ {
                                    return;
                                }
                                if let Some(x) = check_unique_div(coeffs, a as u64, c as u64, mayo) {
                                    let is_better = match best_local {
                                        None => true,
                                        Some((cur_x, _)) => x > *cur_x,
                                    };
                                    if is_better {
                                        *best_local = Some((x, expr.to_term(&table)));
                                    }
                                }
                            },
                            &|b1: Option<(BigUint, Term)>, b2: Option<(BigUint, Term)>| match (
                                b1, b2,
                            ) {
                                (Some(c1), Some(c2)) => {
                                    if c2.0 > c1.0 {
                                        Some(c2)
                                    } else {
                                        Some(c1)
                                    }
                                }
                                (Some(c), None) | (None, Some(c)) => Some(c),
                                (None, None) => None,
                            },
                        )
                        .map(|(x, rhs)| Champion::from_direct(x, build_formula(a, c, rhs)))
                    })
                    .reduce_with(|b1, b2| if b2.is_better_than(&b1) { b2 } else { b1 })
            })
        } else {
            None
        };

        // 1b. 1-alias P(y): `∃y1. ∃y2. (y1 = Q(y2) ∧ S^a(x * S^c(y2)) = R(y1, y2))`
        //     AST size = 9 + a + c + size(Q) + size(R)
        if use_aliases && n >= 18 {
            let alias1_best: Option<Champion> = pool.install(|| {
                let mut jobs = Vec::new();
                for a in 0..=max_a.min(2) {
                    for c in 2..=8 {
                        for &(sq, qid) in &alias_qs {
                            let prefix = 9 + a + c + sq;
                            if prefix >= n {
                                continue;
                            }
                            let sr = n - prefix;
                            if sr >= 1 && sr < rhs2_by_size.len() && !rhs2_by_size[sr].is_empty() {
                                jobs.push((a, c, qid, sr));
                            }
                        }
                    }
                }

                jobs.into_par_iter()
                    .filter_map(|(a, c, qid, sr)| {
                        let q_coeffs = &table.nodes[qid as usize].coeffs;
                        let q_neg_i128 = eval_neg_i128(q_coeffs, c as u64);
                        let q_neg_big = eval_neg_big(q_coeffs, c as u64);
                        let neg_c_i128 = -(c as i128);
                        let neg_c_big = -BigInt::from(c as u64);

                        let mut local_best: Option<(BigUint, &Term)> = None;
                        for r_term in &rhs2_by_size[sr] {
                            if a > 0 && matches!(r_term, Term::Succ(_)) {
                                continue;
                            }
                            let rem_i128 = q_neg_i128.and_then(|qn| {
                                eval_term2_i128(r_term, qn, neg_c_i128)?.checked_sub(a as i128)
                            });
                            if let Some(x) = check_unique_prime_rem(
                                rem_i128,
                                || {
                                    eval_term2_bigint(r_term, &q_neg_big, &neg_c_big)
                                        - BigInt::from(a as u64)
                                },
                                |y| {
                                    let qy = eval_biguint(q_coeffs, y);
                                    eval_term2_biguint(r_term, &qy, y)
                                },
                                a as u64,
                                c as u64,
                                mayo,
                            ) {
                                let is_better = match &local_best {
                                    None => true,
                                    Some((cur, _)) => x > *cur,
                                };
                                if is_better {
                                    local_best = Some((x, r_term));
                                }
                            }
                        }
                        local_best.map(|(x, r_term)| {
                            let q_y2 = remap_var(&table.reconstruct_term(qid), 1, 2);
                            let f = build_alias1_formula(a, c, q_y2, r_term.clone());
                            Champion::from_direct(x, f)
                        })
                    })
                    .reduce_with(|b1, b2| if b2.is_better_than(&b1) { b2 } else { b1 })
            });

            if let Some(cand) = alias1_best {
                let is_better = match &best {
                    None => true,
                    Some(cur) => cand.is_better_than(cur),
                };
                if is_better {
                    best = Some(cand);
                }
            }
        }

        // 1c. 2-alias P(y): `∃y1. ∃y2. ∃y3. (y2 = y3^m2 ∧ (y1 = y2^m1 ∧ S^a(x * S^c(y3)) = R(y1, y3)))`
        //     plus mixed monomials `y3^e3 * y2^e2 * y1^e1 + d` (e.g. M_31 = 2^31 - 1 at n = 35!).
        //     AST size = 11 + a + c + 2*m1 + 2*m2 + size(R).
        if use_aliases && n >= 26 {
            let alias2_best: Option<Champion> = pool.install(|| {
                let mut jobs = Vec::new();
                for a in 0..=1 {
                    for c in 2..=6 {
                        for m2 in 2..=5 {
                            for m1 in 2..=5 {
                                let prefix = 11 + a + c + 2 * m1 + 2 * m2;
                                if prefix >= n {
                                    continue;
                                }
                                let sr = n - prefix;
                                if sr >= 1 {
                                    jobs.push((a, c, m1, m2, sr));
                                }
                            }
                        }
                    }
                }

                jobs.into_par_iter()
                    .filter_map(|(a, c, m1, m2, sr)| {
                        let neg_c_big = -BigInt::from(c as u64);
                        let y2_neg = neg_c_big.pow(m2 as u32);
                        let y1_neg = y2_neg.pow(m1 as u32);
                        let neg_c_i128 = -(c as i128);
                        let y1_neg_i128 = i128::try_from(&y1_neg).ok();

                        let mut local_best: Option<Champion> = None;

                        // (i) R(y1, y3) from our 2-var table (remap Var(2) -> Var(3))
                        if sr < rhs2_by_size.len() {
                            for r_term in &rhs2_by_size[sr] {
                                if a > 0 && matches!(r_term, Term::Succ(_)) {
                                    continue;
                                }
                                let rem_i128 = y1_neg_i128.and_then(|u| {
                                    eval_term2_i128(r_term, u, neg_c_i128)?.checked_sub(a as i128)
                                });
                                if let Some(x) = check_unique_prime_rem(
                                    rem_i128,
                                    || {
                                        eval_term2_bigint(r_term, &y1_neg, &neg_c_big)
                                            - BigInt::from(a as u64)
                                    },
                                    |y3| {
                                        let y1 = y3.pow((m1 * m2) as u32);
                                        eval_term2_biguint(r_term, &y1, y3)
                                    },
                                    a as u64,
                                    c as u64,
                                    mayo,
                                ) {
                                    let cand = Champion::from_direct(
                                        x,
                                        build_alias2_formula(
                                            a,
                                            c,
                                            m1,
                                            m2,
                                            remap_var(r_term, 2, 3),
                                        ),
                                    );
                                    if local_best
                                        .as_ref()
                                        .map_or(true, |cur| cand.is_better_than(cur))
                                    {
                                        local_best = Some(cand);
                                    }
                                }
                            }
                        }

                        // (ii) Mixed monomial `y3^e3 * y2^e2 * y1^e1 + d` (d ∈ {0, 1})
                        for d in 0..=1usize {
                            if a > 0 && d > 0 {
                                continue;
                            }
                            if sr <= d {
                                continue;
                            }
                            let prod_nodes = sr - d;
                            if prod_nodes % 2 == 0 {
                                continue;
                            }
                            let total_factors = (prod_nodes + 1) / 2;
                            if total_factors < 2 || total_factors > 8 {
                                continue;
                            }
                            for e1 in 1..=total_factors {
                                for e2 in 1..=(total_factors - e1) {
                                    let e3 = total_factors - e1 - e2;
                                    let deg_total = e1 * m1 * m2 + e2 * m2 + e3;
                                    let rem_big = neg_c_big.pow(deg_total as u32)
                                        + BigInt::from(d as u64)
                                        - BigInt::from(a as u64);
                                    let rem_i128 = i128::try_from(&rem_big).ok();
                                    if let Some(x) = check_unique_prime_rem(
                                        rem_i128,
                                        || rem_big.clone(),
                                        |y3| y3.pow(deg_total as u32) + BigUint::from(d as u64),
                                        a as u64,
                                        c as u64,
                                        mayo,
                                    ) {
                                        let mut factors = Vec::with_capacity(total_factors);
                                        for _ in 0..e3 {
                                            factors.push(Term::var(3));
                                        }
                                        for _ in 0..e2 {
                                            factors.push(Term::var(2));
                                        }
                                        for _ in 0..e1 {
                                            factors.push(Term::var(1));
                                        }
                                        let mut prod = factors.pop().unwrap();
                                        while let Some(fac) = factors.pop() {
                                            prod = Term::mul(fac, prod);
                                        }
                                        let rhs = if d == 1 { Term::succ(prod) } else { prod };
                                        let cand = Champion::from_direct(
                                            x,
                                            build_alias2_formula(a, c, m1, m2, rhs),
                                        );
                                        if local_best
                                            .as_ref()
                                            .map_or(true, |cur| cand.is_better_than(cur))
                                        {
                                            local_best = Some(cand);
                                        }
                                    }
                                }
                            }
                        }

                        local_best
                    })
                    .reduce_with(|b1, b2| if b2.is_better_than(&b1) { b2 } else { b1 })
            });

            if let Some(cand) = alias2_best {
                let is_better = match &best {
                    None => true,
                    Some(cur) => cand.is_better_than(cur),
                };
                if is_better {
                    best = Some(cand);
                }
            }
        }

        // 2. Power-chain DP: `∃y1. (x = y1^k ∧ prev[x := y1])` adds `2k + 3` AST nodes
        if use_chains {
            for k in 2.. {
                let delta = 2 * k + 3;
                if delta >= n {
                    break;
                }
                if let Some(prev) = &dp[n - delta] {
                    let cand = prev.with_power(k);
                    let is_better = match &best {
                        None => true,
                        Some(cur) => cand.is_better_than(cur),
                    };
                    if is_better {
                        best = Some(cand);
                    }
                }
            }
        }

        let elapsed = t0.elapsed().as_secs_f64();
        dp[n] = best.clone();

        if target_set.contains(&n) {
            if let Some(champ) = best {
                let formula = champ.build_full_formula();
                assert_eq!(formula.size(), n, "size mismatch for {}", formula);
                assert!(formula.is_valid(), "invalid formula {}", formula);
                let f_str = if pretty {
                    formula.pretty()
                } else {
                    formula.to_string()
                };
                let val_str = champ.format_value();
                println!("n = {:>2}: k = {}  |  {}  ({:.3}s)", n, val_str, f_str, elapsed);
                rows.push((n, val_str, f_str, elapsed));
            } else {
                println!("n = {:>2}: none found ({:.3}s)", n, elapsed);
                rows.push((n, "-".to_string(), "-".to_string(), elapsed));
            }
        }
    }

    let label = if mayo { "Mayo_FOA(n) ≥" } else { "Rayo_FOA(n) ≥" };
    println!("\n| n | {} | Champion Formula | Time |", label);
    println!("|---:|---:|---|---:|");
    for (n, k, f, t) in rows {
        println!("| {} | {} | `{}` | {:.3}s |", n, k, f, t);
    }
}
