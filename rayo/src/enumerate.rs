//! Exhaustive enumerator for valid first-order Peano arithmetic formulas of a
//! given AST size `n`.
//!
//! Uses precomputed tables of terms and small subformulas indexed by
//! `(binder_depth, size)`, and streams top-level size-`n` formulas via a
//! callback to keep memory usage bounded.

use rayon::prelude::*;

use crate::formula::{Formula, Term};

/// Which subset of formulas to enumerate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EnumMode {
    /// Full first-order Peano arithmetic over `{0, S, +, *, =, ¬, ∧, ∃}`.
    #[default]
    Full,
    /// Single-quantifier 2-variable polynomial equations: `∃y1. P(x, y1) = Q(x, y1)`.
    Poly2,
    /// `∃y1. P(x, y1) = Q(x, y1)` restricted to equations linear in `x` (`A(y1) * x = B(y1)`).
    Poly2LinX,
}

impl EnumMode {
    pub fn as_str(&self) -> &'static str {
        match self {
            EnumMode::Full => "full",
            EnumMode::Poly2 => "poly2",
            EnumMode::Poly2LinX => "poly2-lin-x",
        }
    }
}

/// Configuration for formula enumeration.
#[derive(Debug, Clone, Copy)]
pub struct EnumConfig {
    /// If true, only emit top-level formulas where the free variable `x` (`Var(0)`) occurs.
    pub require_free_var: bool,
    /// If true, skip provably redundant syntactic symmetries (commutativity of
    /// `+, *, =, ∧`, `a = a`, `a ∧ a`, `¬¬φ`, unused `∃`, `0 + t`, `0 * t`, `S(0) * t`).
    pub prune_redundant: bool,
    /// Formula class to enumerate (`Full`, `Poly2`, or `Poly2LinX`).
    pub mode: EnumMode,
}

impl Default for EnumConfig {
    fn default() -> Self {
        Self {
            require_free_var: true,
            prune_redundant: true,
            mode: EnumMode::Full,
        }
    }
}

/// Maximum term AST size materialized in memory; larger terms are streamed
/// recursively on the fly to keep memory bounded even at `n = 24+`.
const MAX_TERM_TABLE_SIZE: usize = 11;

/// Precomputed term and subformula tables up to target size `n`.
struct EnumTables {
    config: EnumConfig,
    /// `terms[depth][size]` holds all terms of AST size `size` valid at `depth`,
    /// populated up to `min(max_term_size, MAX_TERM_TABLE_SIZE)`.
    terms: Vec<Vec<Vec<Term>>>,
    /// `subformulas[depth][size]` holds all formulas of AST size `size` valid at `depth`,
    /// populated for `size <= (n - depth).saturating_sub(4)` (all sizes needed as
    /// children of `And`).
    subformulas: Vec<Vec<Vec<Formula>>>,
}

fn is_one(t: &Term) -> bool {
    matches!(t, Term::Succ(inner) if **inner == Term::Zero)
}

/// Sound pruning checks for `Add(a, b)` when `prune_redundant` is enabled:
/// - No `0 + t`
/// - Float `S` out of `+` (`S(a) + b ≡ S(a + b)`, exact same size or smaller)
/// - Right-associated sorted chain: `a` is not `Add`, and if `b = Add(b1, _)`
///   then `(size(a), a) <= (size(b1), b1)`.
#[inline]
fn can_add_pruned(a: &Term, sa: usize, b: &Term) -> bool {
    if *a == Term::Zero || *b == Term::Zero {
        return false;
    }
    if matches!(a, Term::Succ(_)) || matches!(b, Term::Succ(_)) {
        return false;
    }
    if matches!(a, Term::Add(_, _)) {
        return false;
    }
    if let Term::Add(b_head, _) = b {
        let b_head_size = b_head.size();
        if sa > b_head_size || (sa == b_head_size && a > b_head.as_ref()) {
            return false;
        }
    }
    true
}

/// Sound pruning checks for `Mul(a, b)` when `prune_redundant` is enabled:
/// - No `0 * t` or `S0 * t`
/// - Respect `linear_in_x` (no `x`-term times `x`-term)
/// - Right-associated sorted chain: `a` is not `Mul`, and if `b = Mul(b1, _)`
///   then `(size(a), a) <= (size(b1), b1)`.
#[inline]
fn can_mul_pruned(a: &Term, sa: usize, b: &Term, linear_in_x: bool) -> bool {
    if *a == Term::Zero || *b == Term::Zero || is_one(a) || is_one(b) {
        return false;
    }
    if linear_in_x && (a.var_mask() & 1) != 0 && (b.var_mask() & 1) != 0 {
        return false;
    }
    if matches!(a, Term::Mul(_, _)) {
        return false;
    }
    if let Term::Mul(b_head, _) = b {
        let b_head_size = b_head.size();
        if sa > b_head_size || (sa == b_head_size && a > b_head.as_ref()) {
            return false;
        }
    }
    true
}

/// Sound pruning check for `Eq(a, b)` when `prune_redundant` is enabled:
/// - Strip matching outer `S` (`S(a) = S(b) <=> a = b`, 2 nodes smaller).
#[inline]
fn can_eq_pruned(a: &Term, b: &Term) -> bool {
    !(matches!(a, Term::Succ(_)) && matches!(b, Term::Succ(_)))
}

/// Sound pruning check for `And(a, b)` when `prune_redundant` is enabled:
/// - Right-associated strictly sorted chain (`a ∧ a ∧ c ≡ a ∧ c` is smaller).
/// - Skip immediate contradiction `a ∧ ¬a` / `¬a ∧ a`.
#[inline]
fn can_and_pruned(a: &Formula, sa: usize, b: &Formula) -> bool {
    if matches!(a, Formula::And(_, _)) {
        return false;
    }
    if matches!(a, Formula::Not(inner) if inner.as_ref() == b)
        || matches!(b, Formula::Not(inner) if inner.as_ref() == a)
    {
        return false;
    }
    if let Formula::And(b_head, _) = b {
        let b_head_size = b_head.size();
        if sa > b_head_size || (sa == b_head_size && a >= b_head.as_ref()) {
            return false;
        }
    }
    true
}

/// Returns true iff every top-level `And`-conjunct of `f` mentions `bound_bit`.
fn all_conjuncts_use(f: &Formula, bound_bit: u64) -> bool {
    match f {
        Formula::And(a, b) => all_conjuncts_use(a, bound_bit) && all_conjuncts_use(b, bound_bit),
        other => (other.var_mask() & bound_bit) != 0,
    }
}

fn collect_add_chain(t: &Term, out: &mut Vec<Term>) {
    match t {
        Term::Add(a, b) => {
            collect_add_chain(a, out);
            collect_add_chain(b, out);
        }
        other => out.push(other.clone()),
    }
}

fn collect_mul_chain(t: &Term, out: &mut Vec<Term>) {
    match t {
        Term::Mul(a, b) => {
            collect_mul_chain(a, out);
            collect_mul_chain(b, out);
        }
        other => out.push(other.clone()),
    }
}

fn swap_term_canonical(t: &Term, v1: u8, v2: u8) -> Term {
    match t {
        Term::Zero => Term::Zero,
        Term::Var(v) => {
            if *v == v1 {
                Term::Var(v2)
            } else if *v == v2 {
                Term::Var(v1)
            } else {
                Term::Var(*v)
            }
        }
        Term::Succ(inner) => Term::succ(swap_term_canonical(inner, v1, v2)),
        Term::Add(_, _) => {
            let mut items = Vec::new();
            collect_add_chain(t, &mut items);
            for item in &mut items {
                *item = swap_term_canonical(item, v1, v2);
            }
            items.sort_by(|a, b| a.size().cmp(&b.size()).then_with(|| a.cmp(b)));
            let mut it = items.into_iter().rev();
            let mut acc = it.next().unwrap();
            for item in it {
                acc = Term::add(item, acc);
            }
            acc
        }
        Term::Mul(_, _) => {
            let mut items = Vec::new();
            collect_mul_chain(t, &mut items);
            for item in &mut items {
                *item = swap_term_canonical(item, v1, v2);
            }
            items.sort_by(|a, b| a.size().cmp(&b.size()).then_with(|| a.cmp(b)));
            let mut it = items.into_iter().rev();
            let mut acc = it.next().unwrap();
            for item in it {
                acc = Term::mul(item, acc);
            }
            acc
        }
    }
}

fn collect_and_chain(f: &Formula, out: &mut Vec<Formula>) {
    match f {
        Formula::And(a, b) => {
            collect_and_chain(a, out);
            collect_and_chain(b, out);
        }
        other => out.push(other.clone()),
    }
}

/// Swap binder levels `v1 <-> v2` inside `f` and restore canonical
/// commutativity/associativity ordering (an involution on canonical formulas).
fn swap_formula_canonical(f: &Formula, v1: u8, v2: u8) -> Formula {
    match f {
        Formula::Eq(a, b) => {
            let sa = swap_term_canonical(a, v1, v2);
            let sb = swap_term_canonical(b, v1, v2);
            if sa.size() < sb.size() || (sa.size() == sb.size() && sa <= sb) {
                Formula::eq(sa, sb)
            } else {
                Formula::eq(sb, sa)
            }
        }
        Formula::Not(inner) => Formula::not(swap_formula_canonical(inner, v1, v2)),
        Formula::Exists(body) => Formula::exists(swap_formula_canonical(body, v1, v2)),
        Formula::And(_, _) => {
            let mut items = Vec::new();
            collect_and_chain(f, &mut items);
            for item in &mut items {
                *item = swap_formula_canonical(item, v1, v2);
            }
            items.sort_by(|a, b| a.size().cmp(&b.size()).then_with(|| a.cmp(b)));
            let mut it = items.into_iter().rev();
            let mut acc = it.next().unwrap();
            for item in it {
                acc = Formula::and(item, acc);
            }
            acc
        }
    }
}

/// Sound pruning checks for `Exists(body)` at binder `depth` (binding `y = depth + 1`):
/// - `y` must appear in `body`, and in every top-level `And`-conjunct (scope extrusion).
/// - Skip trivial tautologies `∃y. y = t` and `∃y. ¬(y = t)` where `y` not in `t`.
/// - For adjacent existentials `∃y1. ∃y2. inner`, require `inner <= swap(inner, y1, y2)`.
fn can_exists_pruned(body: &Formula, depth: usize) -> bool {
    let bound_var = (depth + 1) as u8;
    let bound_bit = 1u64 << (bound_var as u32);

    if (body.var_mask() & bound_bit) == 0 {
        return false;
    }

    // Scope extrusion: every top-level And-conjunct must use `bound_var`,
    // and skip `∃y. (y = c ∧ Q)` where `c` is `0` or another variable (strictly smaller `Q[y := c]`).
    if matches!(body, Formula::And(_, _)) {
        if !all_conjuncts_use(body, bound_bit) {
            return false;
        }
        fn has_size1_var_eq(f: &Formula, bound_var: u8) -> bool {
            match f {
                Formula::And(a, b) => has_size1_var_eq(a, bound_var) || has_size1_var_eq(b, bound_var),
                Formula::Eq(a, b) => {
                    let is_other_size1 = |t: &Term| match t {
                        Term::Zero => true,
                        Term::Var(v) => *v != bound_var,
                        _ => false,
                    };
                    (*a == Term::Var(bound_var) && is_other_size1(b))
                        || (*b == Term::Var(bound_var) && is_other_size1(a))
                }
                _ => false,
            }
        }
        if has_size1_var_eq(body, bound_var) {
            return false;
        }
    }

    // Trivial tautologies `∃y. y = t` and `∃y. ¬(y = t)` (with y not in t)
    let inner_eq = match body {
        Formula::Eq(a, b) => Some((a, b)),
        Formula::Not(n) => match n.as_ref() {
            Formula::Eq(a, b) => Some((a, b)),
            _ => None,
        },
        _ => None,
    };
    if let Some((a, b)) = inner_eq {
        if (*a == Term::Var(bound_var) && (b.var_mask() & bound_bit) == 0)
            || (*b == Term::Var(bound_var) && (a.var_mask() & bound_bit) == 0)
        {
            return false;
        }
    }

    // Canonical order of adjacent existentials `∃v1. ∃v2. inner`
    if let Formula::Exists(inner) = body {
        let v1 = bound_var;
        let v2 = bound_var + 1;
        let swapped = swap_formula_canonical(inner, v1, v2);
        if inner.as_ref() > &swapped {
            return false;
        }
    }

    true
}

impl EnumTables {
    fn build_terms_at_depth(
        depth: usize,
        max_term_size: usize,
        prune_redundant: bool,
        linear_in_x: bool,
    ) -> Vec<Vec<Term>> {
        let mut by_size: Vec<Vec<Term>> = vec![Vec::new(); max_term_size + 1];

        if max_term_size >= 1 {
            by_size[1].push(Term::Zero);
            for v in (0..=(depth as u8)).rev() {
                by_size[1].push(Term::Var(v));
            }
            by_size[1].sort();
        }

        for s in 2..=max_term_size {
            let mut cur = Vec::new();

            // Succ(t) where size(t) = s - 1
            for t in &by_size[s - 1] {
                cur.push(Term::succ(t.clone()));
            }

            // Add(a, b) and Mul(a, b) where 1 + sa + sb = s => sa + sb = s - 1
            if s >= 3 {
                let rem = s - 1;
                if prune_redundant {
                    for sa in 1..=(rem / 2) {
                        let sb = rem - sa;
                        if sa < sb {
                            for a in &by_size[sa] {
                                for b in &by_size[sb] {
                                    if can_add_pruned(a, sa, b) {
                                        cur.push(Term::add(a.clone(), b.clone()));
                                    }
                                    if can_mul_pruned(a, sa, b, linear_in_x) {
                                        cur.push(Term::mul(a.clone(), b.clone()));
                                    }
                                }
                            }
                        } else {
                            // sa == sb: enforce i <= j for commutativity (by_size[sa] is sorted)
                            let list = &by_size[sa];
                            for (i, a) in list.iter().enumerate() {
                                for b in &list[i..] {
                                    if can_add_pruned(a, sa, b) {
                                        cur.push(Term::add(a.clone(), b.clone()));
                                    }
                                    if can_mul_pruned(a, sa, b, linear_in_x) {
                                        cur.push(Term::mul(a.clone(), b.clone()));
                                    }
                                }
                            }
                        }
                    }
                } else {
                    for sa in 1..rem {
                        let sb = rem - sa;
                        for a in &by_size[sa] {
                            let a_has_x = (a.var_mask() & 1) != 0;
                            for b in &by_size[sb] {
                                cur.push(Term::add(a.clone(), b.clone()));
                                let b_has_x = (b.var_mask() & 1) != 0;
                                if !(linear_in_x && a_has_x && b_has_x) {
                                    cur.push(Term::mul(a.clone(), b.clone()));
                                }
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

    fn build(target_size: usize, config: EnumConfig) -> Self {
        Self::build_with_term_cap(target_size, config, MAX_TERM_TABLE_SIZE)
    }

    fn build_with_term_cap(target_size: usize, config: EnumConfig, term_cap: usize) -> Self {
        match config.mode {
            EnumMode::Poly2 | EnumMode::Poly2LinX => {
                let max_term_size = target_size.saturating_sub(3).min(term_cap);
                let linear_in_x = config.mode == EnumMode::Poly2LinX;
                let terms = vec![
                    Vec::new(),
                    Self::build_terms_at_depth(
                        1,
                        max_term_size,
                        config.prune_redundant,
                        linear_in_x,
                    ),
                ];
                return Self {
                    config,
                    terms,
                    subformulas: Vec::new(),
                };
            }
            EnumMode::Full => {}
        }

        let max_depth = target_size.saturating_sub(3);
        let mut terms = Vec::with_capacity(max_depth + 1);

        for depth in 0..=max_depth {
            let max_term_size = (target_size - depth).saturating_sub(2).min(term_cap);
            terms.push(Self::build_terms_at_depth(
                depth,
                max_term_size,
                config.prune_redundant,
                false,
            ));
        }

        // Build subformulas bottom-up by size `s`, and within each size from
        // deepest depth to 0 so `Exists` at (depth, s) can read (depth + 1, s - 1).
        let max_sub_overall = target_size.saturating_sub(4);
        let mut subformulas: Vec<Vec<Vec<Formula>>> = (0..=max_depth)
            .map(|depth| {
                let cap = (target_size - depth).saturating_sub(4);
                vec![Vec::new(); cap + 1]
            })
            .collect();

        for s in 3..=max_sub_overall {
            for depth in (0..=max_depth).rev() {
                let max_for_depth = (target_size - depth).saturating_sub(4);
                if s > max_for_depth {
                    continue;
                }

                let mut cur = Vec::new();
                Self::emit_eq(&terms[depth], s, config, |f| cur.push(f));

                // Not(inner) where size(inner) = s - 1
                if s >= 4 {
                    for inner in &subformulas[depth][s - 1] {
                        if config.prune_redundant && matches!(inner, Formula::Not(_)) {
                            continue;
                        }
                        cur.push(Formula::not(inner.clone()));
                    }
                }

                // Exists(body) where body is at depth + 1, size s - 1
                if s >= 4 && depth + 1 <= max_depth {
                    for body in &subformulas[depth + 1][s - 1] {
                        if config.prune_redundant && !can_exists_pruned(body, depth) {
                            continue;
                        }
                        cur.push(Formula::exists(body.clone()));
                    }
                }

                // And(a, b) where sa + sb = s - 1, sa >= 3, sb >= 3
                if s >= 7 {
                    let rem = s - 1;
                    if config.prune_redundant {
                        for sa in 3..=(rem / 2) {
                            let sb = rem - sa;
                            if sb < 3 {
                                continue;
                            }
                            if sa < sb {
                                for a in &subformulas[depth][sa] {
                                    for b in &subformulas[depth][sb] {
                                        if can_and_pruned(a, sa, b) {
                                            cur.push(Formula::and(a.clone(), b.clone()));
                                        }
                                    }
                                }
                            } else {
                                let list = &subformulas[depth][sa];
                                for (i, a) in list.iter().enumerate() {
                                    for b in &list[(i + 1)..] {
                                        if can_and_pruned(a, sa, b) {
                                            cur.push(Formula::and(a.clone(), b.clone()));
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        for sa in 3..=(rem - 3) {
                            let sb = rem - sa;
                            for a in &subformulas[depth][sa] {
                                for b in &subformulas[depth][sb] {
                                    cur.push(Formula::and(a.clone(), b.clone()));
                                }
                            }
                        }
                    }
                }

                cur.sort();
                subformulas[depth][s] = cur;
            }
        }

        Self {
            config,
            terms,
            subformulas,
        }
    }

    /// Stream all terms of size `size` valid at `depth` without materializing
    /// tables larger than `terms_at_depth.len() - 1`.
    fn visit_terms(
        terms_at_depth: &[Vec<Term>],
        size: usize,
        prune_redundant: bool,
        linear_in_x: bool,
        emit: &mut dyn FnMut(Term),
    ) {
        if size == 0 {
            return;
        }
        if size < terms_at_depth.len() {
            for t in &terms_at_depth[size] {
                emit(t.clone());
            }
            return;
        }

        // 1. Succ(t) where size(t) = size - 1
        Self::visit_terms(
            terms_at_depth,
            size - 1,
            prune_redundant,
            linear_in_x,
            &mut |t| emit(Term::succ(t)),
        );

        // 2. Add(a, b) and Mul(a, b) where sa + sb = size - 1
        if size >= 3 {
            let rem = size - 1;
            if prune_redundant {
                for sa in 1..=(rem / 2) {
                    let sb = rem - sa;
                    if sa < sb {
                        // Stream the larger side `sb` once, and pair with smaller `sa`
                        if sa < terms_at_depth.len() {
                            Self::visit_terms(
                                terms_at_depth,
                                sb,
                                prune_redundant,
                                linear_in_x,
                                &mut |b| {
                                    for a in &terms_at_depth[sa] {
                                        if can_add_pruned(a, sa, &b) {
                                            emit(Term::add(a.clone(), b.clone()));
                                        }
                                        if can_mul_pruned(a, sa, &b, linear_in_x) {
                                            emit(Term::mul(a.clone(), b.clone()));
                                        }
                                    }
                                },
                            );
                        } else {
                            Self::visit_terms(
                                terms_at_depth,
                                sa,
                                prune_redundant,
                                linear_in_x,
                                &mut |a| {
                                    Self::visit_terms(
                                        terms_at_depth,
                                        sb,
                                        prune_redundant,
                                        linear_in_x,
                                        &mut |b| {
                                            if can_add_pruned(&a, sa, &b) {
                                                emit(Term::add(a.clone(), b.clone()));
                                            }
                                            if can_mul_pruned(&a, sa, &b, linear_in_x) {
                                                emit(Term::mul(a.clone(), b.clone()));
                                            }
                                        },
                                    );
                                },
                            );
                        }
                    } else if sa < terms_at_depth.len() {
                        // sa == sb and materialized: index order i <= j
                        let list = &terms_at_depth[sa];
                        for (i, a) in list.iter().enumerate() {
                            for b in &list[i..] {
                                if can_add_pruned(a, sa, b) {
                                    emit(Term::add(a.clone(), b.clone()));
                                }
                                if can_mul_pruned(a, sa, b, linear_in_x) {
                                    emit(Term::mul(a.clone(), b.clone()));
                                }
                            }
                        }
                    } else {
                        // sa == sb and streamed: structural Ord a <= b
                        Self::visit_terms(
                            terms_at_depth,
                            sa,
                            prune_redundant,
                            linear_in_x,
                            &mut |a| {
                                Self::visit_terms(
                                    terms_at_depth,
                                    sb,
                                    prune_redundant,
                                    linear_in_x,
                                    &mut |b| {
                                        if a > b {
                                            return;
                                        }
                                        if can_add_pruned(&a, sa, &b) {
                                            emit(Term::add(a.clone(), b.clone()));
                                        }
                                        if can_mul_pruned(&a, sa, &b, linear_in_x) {
                                            emit(Term::mul(a.clone(), b.clone()));
                                        }
                                    },
                                );
                            },
                        );
                    }
                }
            } else {
                for sa in 1..rem {
                    let sb = rem - sa;
                    if sa < terms_at_depth.len() && sb >= terms_at_depth.len() {
                        Self::visit_terms(
                            terms_at_depth,
                            sb,
                            prune_redundant,
                            linear_in_x,
                            &mut |b| {
                                let b_has_x = (b.var_mask() & 1) != 0;
                                for a in &terms_at_depth[sa] {
                                    emit(Term::add(a.clone(), b.clone()));
                                    let a_has_x = (a.var_mask() & 1) != 0;
                                    if !(linear_in_x && a_has_x && b_has_x) {
                                        emit(Term::mul(a.clone(), b.clone()));
                                    }
                                }
                            },
                        );
                    } else {
                        Self::visit_terms(
                            terms_at_depth,
                            sa,
                            prune_redundant,
                            linear_in_x,
                            &mut |a| {
                                let a_has_x = (a.var_mask() & 1) != 0;
                                Self::visit_terms(
                                    terms_at_depth,
                                    sb,
                                    prune_redundant,
                                    linear_in_x,
                                    &mut |b| {
                                        emit(Term::add(a.clone(), b.clone()));
                                        let b_has_x = (b.var_mask() & 1) != 0;
                                        if !(linear_in_x && a_has_x && b_has_x) {
                                            emit(Term::mul(a.clone(), b.clone()));
                                        }
                                    },
                                );
                            },
                        );
                    }
                }
            }
        }
    }

    /// Parallel streaming fold over all terms of size `size` at `depth`.
    fn par_fold_terms<T>(
        terms_at_depth: &[Vec<Term>],
        size: usize,
        prune_redundant: bool,
        linear_in_x: bool,
        identity: &(dyn Fn() -> T + Sync),
        fold_op: &(dyn Fn(&mut T, Term) + Sync),
        reduce_op: &(dyn Fn(T, T) -> T + Sync),
    ) -> T
    where
        T: Send,
    {
        if size == 0 {
            return identity();
        }
        if size < terms_at_depth.len() {
            return terms_at_depth[size]
                .par_iter()
                .fold(identity, |mut acc, t| {
                    fold_op(&mut acc, t.clone());
                    acc
                })
                .reduce(identity, reduce_op);
        }

        let (succ_res, bin_res) = rayon::join(
            || {
                let wrapped = |acc: &mut T, t: Term| fold_op(acc, Term::succ(t));
                Self::par_fold_terms(
                    terms_at_depth,
                    size - 1,
                    prune_redundant,
                    linear_in_x,
                    identity,
                    &wrapped,
                    reduce_op,
                )
            },
            || {
                if size < 3 {
                    return identity();
                }
                let rem = size - 1;
                if prune_redundant {
                    (1..=(rem / 2))
                        .into_par_iter()
                        .map(|sa| {
                            let sb = rem - sa;
                            if sa < sb {
                                if sa < terms_at_depth.len() {
                                    let wrapped = |acc: &mut T, b: Term| {
                                        for a in &terms_at_depth[sa] {
                                            if can_add_pruned(a, sa, &b) {
                                                fold_op(acc, Term::add(a.clone(), b.clone()));
                                            }
                                            if can_mul_pruned(a, sa, &b, linear_in_x) {
                                                fold_op(acc, Term::mul(a.clone(), b.clone()));
                                            }
                                        }
                                    };
                                    Self::par_fold_terms(
                                        terms_at_depth,
                                        sb,
                                        prune_redundant,
                                        linear_in_x,
                                        identity,
                                        &wrapped,
                                        reduce_op,
                                    )
                                } else {
                                    let wrapped = |acc: &mut T, a: Term| {
                                        Self::visit_terms(
                                            terms_at_depth,
                                            sb,
                                            prune_redundant,
                                            linear_in_x,
                                            &mut |b| {
                                                if can_add_pruned(&a, sa, &b) {
                                                    fold_op(acc, Term::add(a.clone(), b.clone()));
                                                }
                                                if can_mul_pruned(&a, sa, &b, linear_in_x) {
                                                    fold_op(acc, Term::mul(a.clone(), b.clone()));
                                                }
                                            },
                                        );
                                    };
                                    Self::par_fold_terms(
                                        terms_at_depth,
                                        sa,
                                        prune_redundant,
                                        linear_in_x,
                                        identity,
                                        &wrapped,
                                        reduce_op,
                                    )
                                }
                            } else if sa < terms_at_depth.len() {
                                let list = &terms_at_depth[sa];
                                (0..list.len())
                                    .into_par_iter()
                                    .fold(identity, |mut acc, i| {
                                        let a = &list[i];
                                        for b in &list[i..] {
                                            if can_add_pruned(a, sa, b) {
                                                fold_op(&mut acc, Term::add(a.clone(), b.clone()));
                                            }
                                            if can_mul_pruned(a, sa, b, linear_in_x) {
                                                fold_op(&mut acc, Term::mul(a.clone(), b.clone()));
                                            }
                                        }
                                        acc
                                    })
                                    .reduce(identity, reduce_op)
                            } else {
                                let wrapped = |acc: &mut T, a: Term| {
                                    Self::visit_terms(
                                        terms_at_depth,
                                        sb,
                                        prune_redundant,
                                        linear_in_x,
                                        &mut |b| {
                                            if a > b {
                                                return;
                                            }
                                            if can_add_pruned(&a, sa, &b) {
                                                fold_op(acc, Term::add(a.clone(), b.clone()));
                                            }
                                            if can_mul_pruned(&a, sa, &b, linear_in_x) {
                                                fold_op(acc, Term::mul(a.clone(), b.clone()));
                                            }
                                        },
                                    );
                                };
                                Self::par_fold_terms(
                                    terms_at_depth,
                                    sa,
                                    prune_redundant,
                                    linear_in_x,
                                    identity,
                                    &wrapped,
                                    reduce_op,
                                )
                            }
                        })
                        .reduce(identity, reduce_op)
                } else {
                    (1..rem)
                        .into_par_iter()
                        .map(|sa| {
                            let sb = rem - sa;
                            if sa < terms_at_depth.len() && sb >= terms_at_depth.len() {
                                let wrapped = |acc: &mut T, b: Term| {
                                    let b_has_x = (b.var_mask() & 1) != 0;
                                    for a in &terms_at_depth[sa] {
                                        fold_op(acc, Term::add(a.clone(), b.clone()));
                                        let a_has_x = (a.var_mask() & 1) != 0;
                                        if !(linear_in_x && a_has_x && b_has_x) {
                                            fold_op(acc, Term::mul(a.clone(), b.clone()));
                                        }
                                    }
                                };
                                Self::par_fold_terms(
                                    terms_at_depth,
                                    sb,
                                    prune_redundant,
                                    linear_in_x,
                                    identity,
                                    &wrapped,
                                    reduce_op,
                                )
                            } else {
                                let wrapped = |acc: &mut T, a: Term| {
                                    let a_has_x = (a.var_mask() & 1) != 0;
                                    Self::visit_terms(
                                        terms_at_depth,
                                        sb,
                                        prune_redundant,
                                        linear_in_x,
                                        &mut |b| {
                                            fold_op(acc, Term::add(a.clone(), b.clone()));
                                            let b_has_x = (b.var_mask() & 1) != 0;
                                            if !(linear_in_x && a_has_x && b_has_x) {
                                                fold_op(acc, Term::mul(a.clone(), b.clone()));
                                            }
                                        },
                                    );
                                };
                                Self::par_fold_terms(
                                    terms_at_depth,
                                    sa,
                                    prune_redundant,
                                    linear_in_x,
                                    identity,
                                    &wrapped,
                                    reduce_op,
                                )
                            }
                        })
                        .reduce(identity, reduce_op)
                }
            },
        );

        reduce_op(succ_res, bin_res)
    }

    fn emit_eq(
        terms_at_depth: &[Vec<Term>],
        size: usize,
        config: EnumConfig,
        mut emit: impl FnMut(Formula),
    ) {
        if size < 3 {
            return;
        }
        let rem = size - 1;
        let prune = config.prune_redundant;
        let linear_in_x = config.mode == EnumMode::Poly2LinX;

        if prune {
            for sa in 1..=(rem / 2) {
                let sb = rem - sa;
                if sa < sb {
                    if sa < terms_at_depth.len() && sb < terms_at_depth.len() {
                        for a in &terms_at_depth[sa] {
                            for b in &terms_at_depth[sb] {
                                if can_eq_pruned(a, b) {
                                    emit(Formula::eq(a.clone(), b.clone()));
                                }
                            }
                        }
                    } else if sa < terms_at_depth.len() {
                        Self::visit_terms(terms_at_depth, sb, prune, linear_in_x, &mut |b| {
                            for a in &terms_at_depth[sa] {
                                if can_eq_pruned(a, &b) {
                                    emit(Formula::eq(a.clone(), b.clone()));
                                }
                            }
                        });
                    } else {
                        Self::visit_terms(terms_at_depth, sa, prune, linear_in_x, &mut |a| {
                            Self::visit_terms(terms_at_depth, sb, prune, linear_in_x, &mut |b| {
                                if can_eq_pruned(&a, &b) {
                                    emit(Formula::eq(a.clone(), b.clone()));
                                }
                            });
                        });
                    }
                } else if sa < terms_at_depth.len() {
                    // sa == sb: strict i < j breaks commutativity and skips a = a
                    let list = &terms_at_depth[sa];
                    for (i, a) in list.iter().enumerate() {
                        for b in &list[(i + 1)..] {
                            if can_eq_pruned(a, b) {
                                emit(Formula::eq(a.clone(), b.clone()));
                            }
                        }
                    }
                } else {
                    // sa == sb and streamed: strict a < b
                    Self::visit_terms(terms_at_depth, sa, prune, linear_in_x, &mut |a| {
                        Self::visit_terms(terms_at_depth, sb, prune, linear_in_x, &mut |b| {
                            if a < b && can_eq_pruned(&a, &b) {
                                emit(Formula::eq(a.clone(), b.clone()));
                            }
                        });
                    });
                }
            }
        } else {
            for sa in 1..rem {
                let sb = rem - sa;
                if sa < terms_at_depth.len() && sb < terms_at_depth.len() {
                    for a in &terms_at_depth[sa] {
                        for b in &terms_at_depth[sb] {
                            emit(Formula::eq(a.clone(), b.clone()));
                        }
                    }
                } else if sa < terms_at_depth.len() {
                    Self::visit_terms(terms_at_depth, sb, prune, linear_in_x, &mut |b| {
                        for a in &terms_at_depth[sa] {
                            emit(Formula::eq(a.clone(), b.clone()));
                        }
                    });
                } else {
                    Self::visit_terms(terms_at_depth, sa, prune, linear_in_x, &mut |a| {
                        Self::visit_terms(terms_at_depth, sb, prune, linear_in_x, &mut |b| {
                            emit(Formula::eq(a.clone(), b.clone()));
                        });
                    });
                }
            }
        }
    }

    /// Recursively stream all formulas at `(depth, size)` into `emit`.
    fn visit(&self, depth: usize, size: usize, emit: &mut dyn FnMut(Formula)) {
        if size < 3 {
            return;
        }

        // Fast path: already materialized in `subformulas`
        if size < self.subformulas[depth].len() {
            for f in &self.subformulas[depth][size] {
                emit(f.clone());
            }
            return;
        }

        // 1. Eq(a, b)
        Self::emit_eq(&self.terms[depth], size, self.config, &mut *emit);

        // 2. Not(inner)
        if size >= 4 {
            let prune = self.config.prune_redundant;
            self.visit(depth, size - 1, &mut |inner| {
                if prune && matches!(inner, Formula::Not(_)) {
                    return;
                }
                emit(Formula::not(inner));
            });
        }

        // 3. Exists(body)
        if size >= 4 && depth + 1 < self.terms.len() {
            let prune = self.config.prune_redundant;
            self.visit(depth + 1, size - 1, &mut |body| {
                if prune && !can_exists_pruned(&body, depth) {
                    return;
                }
                emit(Formula::exists(body));
            });
        }

        // 4. And(a, b): both children have size <= size - 4, so both are in `subformulas[depth]`.
        if size >= 7 {
            let rem = size - 1;
            if self.config.prune_redundant {
                for sa in 3..=(rem / 2) {
                    let sb = rem - sa;
                    if sb < 3 {
                        continue;
                    }
                    if sa < sb {
                        for a in &self.subformulas[depth][sa] {
                            for b in &self.subformulas[depth][sb] {
                                if can_and_pruned(a, sa, b) {
                                    emit(Formula::and(a.clone(), b.clone()));
                                }
                            }
                        }
                    } else {
                        let list = &self.subformulas[depth][sa];
                        for (i, a) in list.iter().enumerate() {
                            for b in &list[(i + 1)..] {
                                if can_and_pruned(a, sa, b) {
                                    emit(Formula::and(a.clone(), b.clone()));
                                }
                            }
                        }
                    }
                }
            } else {
                for sa in 3..=(rem - 3) {
                    let sb = rem - sa;
                    for a in &self.subformulas[depth][sa] {
                        for b in &self.subformulas[depth][sb] {
                            emit(Formula::and(a.clone(), b.clone()));
                        }
                    }
                }
            }
        }
    }
    /// Recursively stream all formulas at `(depth, size)` in parallel, folding
    /// into per-thread accumulators and reducing with `reduce_op`.
    fn par_fold<T>(
        &self,
        depth: usize,
        size: usize,
        identity: &(dyn Fn() -> T + Sync),
        fold_op: &(dyn Fn(&mut T, Formula) + Sync),
        reduce_op: &(dyn Fn(T, T) -> T + Sync),
    ) -> T
    where
        T: Send,
    {
        if size < 3 {
            return identity();
        }

        // Fast path: already materialized in `subformulas`
        if size < self.subformulas[depth].len() {
            return self.subformulas[depth][size]
                .par_iter()
                .fold(identity, |mut acc, f| {
                    fold_op(&mut acc, f.clone());
                    acc
                })
                .reduce(identity, reduce_op);
        }

        // For small subproblems, avoid rayon task overhead
        if size <= 6 {
            let mut acc = identity();
            self.visit(depth, size, &mut |f| fold_op(&mut acc, f));
            return acc;
        }

        let (eq_and_not, exists_and_and) = rayon::join(
            || {
                rayon::join(
                    || self.par_fold_eq(depth, size, identity, fold_op, reduce_op),
                    || {
                        if size >= 4 {
                            let prune = self.config.prune_redundant;
                            let wrapped = |acc: &mut T, inner: Formula| {
                                if prune && matches!(inner, Formula::Not(_)) {
                                    return;
                                }
                                fold_op(acc, Formula::not(inner));
                            };
                            self.par_fold(depth, size - 1, identity, &wrapped, reduce_op)
                        } else {
                            identity()
                        }
                    },
                )
            },
            || {
                rayon::join(
                    || {
                        if size >= 4 && depth + 1 < self.terms.len() {
                            let prune = self.config.prune_redundant;
                            let wrapped = |acc: &mut T, body: Formula| {
                                if prune && !can_exists_pruned(&body, depth) {
                                    return;
                                }
                                fold_op(acc, Formula::exists(body));
                            };
                            self.par_fold(depth + 1, size - 1, identity, &wrapped, reduce_op)
                        } else {
                            identity()
                        }
                    },
                    || self.par_fold_and(depth, size, identity, fold_op, reduce_op),
                )
            },
        );

        let r1 = reduce_op(eq_and_not.0, eq_and_not.1);
        let r2 = reduce_op(exists_and_and.0, exists_and_and.1);
        reduce_op(r1, r2)
    }

    fn par_fold_eq<T>(
        &self,
        depth: usize,
        size: usize,
        identity: &(dyn Fn() -> T + Sync),
        fold_op: &(dyn Fn(&mut T, Formula) + Sync),
        reduce_op: &(dyn Fn(T, T) -> T + Sync),
    ) -> T
    where
        T: Send,
    {
        if size < 3 {
            return identity();
        }
        let terms_at_depth = &self.terms[depth];
        let rem = size - 1;
        let prune = self.config.prune_redundant;
        let linear_in_x = self.config.mode == EnumMode::Poly2LinX;

        let sa_range = if prune {
            1..=(rem / 2)
        } else {
            1..=(rem - 1)
        };
        sa_range
            .into_par_iter()
            .map(|sa| {
                let sb = rem - sa;
                if prune && sa == sb {
                    if sa < terms_at_depth.len() {
                        let list = &terms_at_depth[sa];
                        (0..list.len())
                            .into_par_iter()
                            .fold(identity, |mut acc, i| {
                                let a = &list[i];
                                for b in &list[(i + 1)..] {
                                    if can_eq_pruned(a, b) {
                                        fold_op(&mut acc, Formula::eq(a.clone(), b.clone()));
                                    }
                                }
                                acc
                            })
                            .reduce(identity, reduce_op)
                    } else {
                        let wrapped = |acc: &mut T, a: Term| {
                            Self::visit_terms(
                                terms_at_depth,
                                sb,
                                prune,
                                linear_in_x,
                                &mut |b| {
                                    if a < b && can_eq_pruned(&a, &b) {
                                        fold_op(acc, Formula::eq(a.clone(), b.clone()));
                                    }
                                },
                            );
                        };
                        Self::par_fold_terms(
                            terms_at_depth,
                            sa,
                            prune,
                            linear_in_x,
                            identity,
                            &wrapped,
                            reduce_op,
                        )
                    }
                } else if sa < terms_at_depth.len() && sb < terms_at_depth.len() {
                    if terms_at_depth[sb].len() > terms_at_depth[sa].len() {
                        terms_at_depth[sb]
                            .par_iter()
                            .fold(identity, |mut acc, b| {
                                for a in &terms_at_depth[sa] {
                                    if !prune || can_eq_pruned(a, b) {
                                        fold_op(&mut acc, Formula::eq(a.clone(), b.clone()));
                                    }
                                }
                                acc
                            })
                            .reduce(identity, reduce_op)
                    } else {
                        terms_at_depth[sa]
                            .par_iter()
                            .fold(identity, |mut acc, a| {
                                for b in &terms_at_depth[sb] {
                                    if !prune || can_eq_pruned(a, b) {
                                        fold_op(&mut acc, Formula::eq(a.clone(), b.clone()));
                                    }
                                }
                                acc
                            })
                            .reduce(identity, reduce_op)
                    }
                } else if sa < terms_at_depth.len() {
                    let wrapped = |acc: &mut T, b: Term| {
                        for a in &terms_at_depth[sa] {
                            if !prune || can_eq_pruned(a, &b) {
                                fold_op(acc, Formula::eq(a.clone(), b.clone()));
                            }
                        }
                    };
                    Self::par_fold_terms(
                        terms_at_depth,
                        sb,
                        prune,
                        linear_in_x,
                        identity,
                        &wrapped,
                        reduce_op,
                    )
                } else {
                    let wrapped = |acc: &mut T, a: Term| {
                        Self::visit_terms(
                            terms_at_depth,
                            sb,
                            prune,
                            linear_in_x,
                            &mut |b| {
                                if !prune || can_eq_pruned(&a, &b) {
                                    fold_op(acc, Formula::eq(a.clone(), b.clone()));
                                }
                            },
                        );
                    };
                    Self::par_fold_terms(
                        terms_at_depth,
                        sa,
                        prune,
                        linear_in_x,
                        identity,
                        &wrapped,
                        reduce_op,
                    )
                }
            })
            .reduce(identity, reduce_op)
    }

    fn par_fold_and<T>(
        &self,
        depth: usize,
        size: usize,
        identity: &(dyn Fn() -> T + Sync),
        fold_op: &(dyn Fn(&mut T, Formula) + Sync),
        reduce_op: &(dyn Fn(T, T) -> T + Sync),
    ) -> T
    where
        T: Send,
    {
        if size < 7 {
            return identity();
        }
        let subs = &self.subformulas[depth];
        let rem = size - 1;
        let prune = self.config.prune_redundant;

        let sa_range = if prune {
            3..=(rem / 2)
        } else {
            3..=(rem - 3)
        };

        sa_range
            .into_par_iter()
            .map(|sa| {
                let sb = rem - sa;
                if sb < 3 {
                    return identity();
                }
                if prune && sa == sb {
                    let list = &subs[sa];
                    (0..list.len())
                        .into_par_iter()
                        .fold(identity, |mut acc, i| {
                            let a = &list[i];
                            for b in &list[(i + 1)..] {
                                if can_and_pruned(a, sa, b) {
                                    fold_op(&mut acc, Formula::and(a.clone(), b.clone()));
                                }
                            }
                            acc
                        })
                        .reduce(identity, reduce_op)
                } else {
                    subs[sa]
                        .par_iter()
                        .fold(identity, |mut acc, a| {
                            for b in &subs[sb] {
                                if !prune || can_and_pruned(a, sa, b) {
                                    fold_op(&mut acc, Formula::and(a.clone(), b.clone()));
                                }
                            }
                            acc
                        })
                        .reduce(identity, reduce_op)
                }
            })
            .reduce(identity, reduce_op)
    }
}

/// Enumerate all valid top-level formulas of exact AST size `size` matching
/// `config` in parallel using Rayon, folding into per-thread accumulators and
/// reducing them with `reduce_op`.
pub fn par_fold_formulas<T, ID, F, R>(
    size: usize,
    config: EnumConfig,
    identity: ID,
    fold_op: F,
    reduce_op: R,
) -> T
where
    T: Send,
    ID: Fn() -> T + Sync,
    F: Fn(&mut T, Formula) + Sync,
    R: Fn(T, T) -> T + Sync,
{
    if matches!(config.mode, EnumMode::Poly2 | EnumMode::Poly2LinX) {
        if size < 4 {
            return identity();
        }
        let tables = EnumTables::build(size, config);
        let wrapped = |acc: &mut T, eq_body: Formula| {
            if config.prune_redundant && !can_exists_pruned(&eq_body, 0) {
                return;
            }
            if config.require_free_var && (eq_body.var_mask() & 1) == 0 {
                return;
            }
            fold_op(acc, Formula::exists(eq_body));
        };
        return tables.par_fold_eq(1, size - 1, &identity, &wrapped, &reduce_op);
    }

    if size < 3 {
        return identity();
    }
    let tables = EnumTables::build(size, config);
    let filtered = |acc: &mut T, f: Formula| {
        if config.require_free_var && !f.has_free_var() {
            return;
        }
        fold_op(acc, f);
    };
    tables.par_fold(0, size, &identity, &filtered, &reduce_op)
}

/// Enumerate all valid top-level formulas of exact AST size `size` matching
/// `config`, passing each formula to `visitor`.
pub fn enumerate_formulas(size: usize, config: EnumConfig, mut visitor: impl FnMut(Formula)) {
    if matches!(config.mode, EnumMode::Poly2 | EnumMode::Poly2LinX) {
        if size < 4 {
            return;
        }
        let tables = EnumTables::build(size, config);
        EnumTables::emit_eq(&tables.terms[1], size - 1, config, |eq_body| {
            if config.prune_redundant && !can_exists_pruned(&eq_body, 0) {
                return;
            }
            if config.require_free_var && (eq_body.var_mask() & 1) == 0 {
                return;
            }
            visitor(Formula::exists(eq_body));
        });
        return;
    }

    if size < 3 {
        return;
    }
    let tables = EnumTables::build(size, config);
    tables.visit(0, size, &mut |f| {
        if config.require_free_var && !f.has_free_var() {
            return;
        }
        visitor(f);
    });
}

/// Convenience helper that collects all enumerated formulas of size `size` into a `Vec`.
pub fn collect_formulas(size: usize, config: EnumConfig) -> Vec<Formula> {
    let mut out = Vec::new();
    enumerate_formulas(size, config, |f| out.push(f));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn size_below_three_is_empty() {
        for s in 0..3 {
            assert!(collect_formulas(s, EnumConfig::default()).is_empty());
        }
    }

    #[test]
    fn size_three_counts() {
        // Pruned with free var: only `0 = x` (1 formula)
        let pruned = collect_formulas(3, EnumConfig::default());
        assert_eq!(pruned.len(), 1);
        assert_eq!(pruned[0], Formula::eq(Term::zero(), Term::var(0)));

        // Raw with free var: `0 = x`, `x = 0`, `x = x` (3 formulas)
        let raw = collect_formulas(
            3,
            EnumConfig {
                require_free_var: true,
                prune_redundant: false,
                mode: EnumMode::Full,
            },
        );
        assert_eq!(raw.len(), 3);

        // Raw including closed: also `0 = 0` (4 formulas)
        let raw_all = collect_formulas(
            3,
            EnumConfig {
                require_free_var: false,
                prune_redundant: false,
                mode: EnumMode::Full,
            },
        );
        assert_eq!(raw_all.len(), 4);
    }

    #[test]
    fn all_emitted_formulas_valid_exact_size_and_unique() {
        for &prune in &[true, false] {
            let cfg = EnumConfig {
                require_free_var: true,
                prune_redundant: prune,
                mode: EnumMode::Full,
            };
            let max_s = if prune { 7 } else { 6 };
            for s in 3..=max_s {
                let list = collect_formulas(s, cfg);
                let mut seen = HashSet::with_capacity(list.len());
                for f in &list {
                    assert_eq!(f.size(), s, "wrong size for {}", f);
                    assert!(f.is_valid(), "invalid formula {}", f);
                    assert!(f.has_free_var(), "missing free var in {}", f);
                    assert!(seen.insert(f.clone()), "duplicate formula {}", f);
                }
            }
        }
    }

    #[test]
    fn par_fold_matches_sequential_enumeration() {
        for &prune in &[true, false] {
            let cfg = EnumConfig {
                require_free_var: true,
                prune_redundant: prune,
                mode: EnumMode::Full,
            };
            let max_s = if prune { 8 } else { 6 };
            for s in 3..=max_s {
                let seq: HashSet<Formula> = collect_formulas(s, cfg).into_iter().collect();
                let par: HashSet<Formula> = par_fold_formulas(
                    s,
                    cfg,
                    HashSet::new,
                    |set, f| {
                        set.insert(f);
                    },
                    |mut a, b| {
                        a.extend(b);
                        a
                    },
                );
                assert_eq!(seq, par, "mismatch at size {} (prune={})", s, prune);
            }
        }
    }

    #[test]
    fn poly2_and_poly2_lin_x_modes() {
        for mode in [EnumMode::Poly2, EnumMode::Poly2LinX] {
            let cfg = EnumConfig {
                require_free_var: true,
                prune_redundant: true,
                mode,
            };
            assert!(collect_formulas(3, cfg).is_empty());
            for s in 4..=8 {
                let seq: HashSet<Formula> = collect_formulas(s, cfg).into_iter().collect();
                let par: HashSet<Formula> = par_fold_formulas(
                    s,
                    cfg,
                    HashSet::new,
                    |set, f| {
                        set.insert(f);
                    },
                    |mut a, b| {
                        a.extend(b);
                        a
                    },
                );
                assert_eq!(seq, par);
                for f in &seq {
                    assert_eq!(f.size(), s);
                    assert!(f.is_valid());
                    assert!(matches!(f, Formula::Exists(b) if matches!(b.as_ref(), Formula::Eq(_, _))));
                }
            }
        }

        // Poly2LinX must be a strict subset of Poly2 at size 7 (excludes e.g. `∃y1. y1 = x * x`)
        let p2 = collect_formulas(
            7,
            EnumConfig {
                mode: EnumMode::Poly2,
                ..EnumConfig::default()
            },
        );
        let p2_lin = collect_formulas(
            7,
            EnumConfig {
                mode: EnumMode::Poly2LinX,
                ..EnumConfig::default()
            },
        );
        assert!(p2_lin.len() < p2.len());
        let p2_set: HashSet<Formula> = p2.into_iter().collect();
        for f in &p2_lin {
            assert!(p2_set.contains(f));
        }
    }

    #[test]
    fn streaming_terms_matches_materialized_tables() {
        for mode in [EnumMode::Poly2, EnumMode::Poly2LinX] {
            for &prune in &[true, false] {
                let cfg = EnumConfig {
                    require_free_var: true,
                    prune_redundant: prune,
                    mode,
                };
                let size = if prune { 10 } else { 8 };
                // Full materialized tables
                let full_tables = EnumTables::build_with_term_cap(size, cfg, 100);
                // Heavily capped tables (forces streaming on both seq and par)
                let capped_tables = EnumTables::build_with_term_cap(size, cfg, 3);

                let collect_seq = |tables: &EnumTables| -> HashSet<Formula> {
                    let mut set = HashSet::new();
                    EnumTables::emit_eq(&tables.terms[1], size - 1, cfg, |eq_body| {
                        let mask = eq_body.var_mask();
                        if cfg.prune_redundant && (mask & 2) == 0 {
                            return;
                        }
                        if cfg.require_free_var && (mask & 1) == 0 {
                            return;
                        }
                        set.insert(Formula::exists(eq_body));
                    });
                    set
                };

                let collect_par = |tables: &EnumTables| -> HashSet<Formula> {
                    let wrapped = |set: &mut HashSet<Formula>, eq_body: Formula| {
                        let mask = eq_body.var_mask();
                        if cfg.prune_redundant && (mask & 2) == 0 {
                            return;
                        }
                        if cfg.require_free_var && (mask & 1) == 0 {
                            return;
                        }
                        set.insert(Formula::exists(eq_body));
                    };
                    tables.par_fold_eq(
                        1,
                        size - 1,
                        &HashSet::new,
                        &wrapped,
                        &|mut a, b| {
                            a.extend(b);
                            a
                        },
                    )
                };

                let expected = collect_seq(&full_tables);
                assert_eq!(
                    collect_seq(&capped_tables),
                    expected,
                    "seq streaming mismatch ({:?}, prune={})",
                    mode,
                    prune
                );
                assert_eq!(
                    collect_par(&capped_tables),
                    expected,
                    "par streaming mismatch ({:?}, prune={})",
                    mode,
                    prune
                );
            }
        }
    }

    #[test]
    fn known_champions_present() {
        let cfg = EnumConfig::default();

        // Size 4 contains `x = S(0)` (in canonical order: `x` size 1 < `S(0)` size 2)
        let f4 = collect_formulas(4, cfg);
        assert!(f4.contains(&Formula::eq(Term::var(0), Term::numeral(1))));

        // Size 5 contains `x = S(S(0))`
        let f5 = collect_formulas(5, cfg);
        assert!(f5.contains(&Formula::eq(Term::var(0), Term::numeral(2))));
    }
}
