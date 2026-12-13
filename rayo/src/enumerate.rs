//! Exhaustive enumerator for valid first-order Peano arithmetic formulas of a
//! given AST size `n`.
//!
//! Uses precomputed tables of terms and small subformulas indexed by
//! `(binder_depth, size)`, and streams top-level size-`n` formulas via a
//! callback to keep memory usage bounded.

use crate::formula::{Formula, Term};

/// Configuration for formula enumeration.
#[derive(Debug, Clone, Copy)]
pub struct EnumConfig {
    /// If true, only emit top-level formulas where the free variable `x` (`Var(0)`) occurs.
    pub require_free_var: bool,
    /// If true, skip provably redundant syntactic symmetries (commutativity of
    /// `+, *, =, ∧`, `a = a`, `a ∧ a`, `¬¬φ`, unused `∃`, `0 + t`, `0 * t`, `S(0) * t`).
    pub prune_redundant: bool,
}

impl Default for EnumConfig {
    fn default() -> Self {
        Self {
            require_free_var: true,
            prune_redundant: true,
        }
    }
}

/// Precomputed term and subformula tables up to target size `n`.
struct EnumTables {
    config: EnumConfig,
    /// `terms[depth][size]` holds all terms of AST size `size` valid at `depth`.
    terms: Vec<Vec<Vec<Term>>>,
    /// `subformulas[depth][size]` holds all formulas of AST size `size` valid at `depth`,
    /// populated for `size <= (n - depth).saturating_sub(4)` (all sizes needed as
    /// children of `And`).
    subformulas: Vec<Vec<Vec<Formula>>>,
}

fn is_one(t: &Term) -> bool {
    matches!(t, Term::Succ(inner) if **inner == Term::Zero)
}

impl EnumTables {
    fn build(target_size: usize, config: EnumConfig) -> Self {
        let max_depth = target_size.saturating_sub(3);
        let mut terms = Vec::with_capacity(max_depth + 1);

        for depth in 0..=max_depth {
            let max_term_size = (target_size - depth).saturating_sub(2);
            let mut by_size: Vec<Vec<Term>> = vec![Vec::new(); max_term_size + 1];

            if max_term_size >= 1 {
                by_size[1].push(Term::Zero);
                for v in 0..=(depth as u8) {
                    by_size[1].push(Term::Var(v));
                }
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
                    if config.prune_redundant {
                        for sa in 1..=(rem / 2) {
                            let sb = rem - sa;
                            if sa < sb {
                                for a in &by_size[sa] {
                                    if *a == Term::Zero {
                                        continue;
                                    }
                                    let a_is_one = is_one(a);
                                    for b in &by_size[sb] {
                                        if *b == Term::Zero {
                                            continue;
                                        }
                                        cur.push(Term::add(a.clone(), b.clone()));
                                        if !a_is_one && !is_one(b) {
                                            cur.push(Term::mul(a.clone(), b.clone()));
                                        }
                                    }
                                }
                            } else {
                                // sa == sb: enforce i <= j for commutativity
                                let list = &by_size[sa];
                                for (i, a) in list.iter().enumerate() {
                                    if *a == Term::Zero {
                                        continue;
                                    }
                                    let a_is_one = is_one(a);
                                    for b in &list[i..] {
                                        if *b == Term::Zero {
                                            continue;
                                        }
                                        cur.push(Term::add(a.clone(), b.clone()));
                                        if !a_is_one && !is_one(b) {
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
                                for b in &by_size[sb] {
                                    cur.push(Term::add(a.clone(), b.clone()));
                                    cur.push(Term::mul(a.clone(), b.clone()));
                                }
                            }
                        }
                    }
                }

                by_size[s] = cur;
            }

            terms.push(by_size);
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
                    let bound_bit = 1u64 << ((depth + 1) as u32);
                    for body in &subformulas[depth + 1][s - 1] {
                        if config.prune_redundant && (body.var_mask() & bound_bit) == 0 {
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
                                        cur.push(Formula::and(a.clone(), b.clone()));
                                    }
                                }
                            } else {
                                let list = &subformulas[depth][sa];
                                for (i, a) in list.iter().enumerate() {
                                    for b in &list[(i + 1)..] {
                                        cur.push(Formula::and(a.clone(), b.clone()));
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

                subformulas[depth][s] = cur;
            }
        }

        Self {
            config,
            terms,
            subformulas,
        }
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
        if config.prune_redundant {
            for sa in 1..=(rem / 2) {
                let sb = rem - sa;
                if sa < sb {
                    for a in &terms_at_depth[sa] {
                        for b in &terms_at_depth[sb] {
                            emit(Formula::eq(a.clone(), b.clone()));
                        }
                    }
                } else {
                    // sa == sb: strict i < j breaks commutativity and skips a = a
                    let list = &terms_at_depth[sa];
                    for (i, a) in list.iter().enumerate() {
                        for b in &list[(i + 1)..] {
                            emit(Formula::eq(a.clone(), b.clone()));
                        }
                    }
                }
            }
        } else {
            for sa in 1..rem {
                let sb = rem - sa;
                for a in &terms_at_depth[sa] {
                    for b in &terms_at_depth[sb] {
                        emit(Formula::eq(a.clone(), b.clone()));
                    }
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
            let bound_bit = 1u64 << ((depth + 1) as u32);
            self.visit(depth + 1, size - 1, &mut |body| {
                if prune && (body.var_mask() & bound_bit) == 0 {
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
                                emit(Formula::and(a.clone(), b.clone()));
                            }
                        }
                    } else {
                        let list = &self.subformulas[depth][sa];
                        for (i, a) in list.iter().enumerate() {
                            for b in &list[(i + 1)..] {
                                emit(Formula::and(a.clone(), b.clone()));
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
}

/// Enumerate all valid top-level formulas of exact AST size `size` matching
/// `config`, passing each formula to `visitor`.
pub fn enumerate_formulas(size: usize, config: EnumConfig, mut visitor: impl FnMut(Formula)) {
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
            },
        );
        assert_eq!(raw.len(), 3);

        // Raw including closed: also `0 = 0` (4 formulas)
        let raw_all = collect_formulas(
            3,
            EnumConfig {
                require_free_var: false,
                prune_redundant: false,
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
