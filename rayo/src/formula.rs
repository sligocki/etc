//! Representation, validation, evaluation, and formatting for first-order
//! Peano arithmetic formulas over {0, S, +, *, =} with logical connectives
//! {¬, ∧, ∃}.
//!
//! Variables use **de Bruijn levels**:
//! - `Var(0)` is always the top-level free variable `x`.
//! - `Var(1)` is the outermost `∃`-bound variable (`y1`), `Var(2)` is `y2`, etc.
//! - At quantifier nesting depth `depth`, valid variable levels are `0..=depth`.
//! - Two formulas are α-equivalent iff their ASTs are structurally identical.

use std::fmt;

/// A term in the language `{0, S, +, *}` with de Bruijn level variables.
///
/// Ordering (`Ord`) matches Lean's `Term.cmp` (de Bruijn index order):
/// `Zero < Var(d) < ... < Var(1) < Var(0) < Succ < Add < Mul`,
/// i.e. innermost bound variable first (`... < y2 < y1 < x`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    Zero,
    Var(u8),
    Succ(Box<Term>),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
}

impl PartialOrd for Term {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Term {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        let tag = |t: &Term| -> u8 {
            match t {
                Term::Zero => 0,
                Term::Var(_) => 1,
                Term::Succ(_) => 2,
                Term::Add(_, _) => 3,
                Term::Mul(_, _) => 4,
            }
        };
        match (self, other) {
            (Term::Zero, Term::Zero) => Ordering::Equal,
            // Match Lean's de Bruijn index ordering: Var(d) < ... < Var(1) < Var(0) (y_d < ... < y1 < x)
            (Term::Var(a), Term::Var(b)) => b.cmp(a),
            (Term::Succ(a), Term::Succ(b)) => a.cmp(b),
            (Term::Add(a1, b1), Term::Add(a2, b2)) | (Term::Mul(a1, b1), Term::Mul(a2, b2)) => {
                a1.cmp(a2).then_with(|| b1.cmp(b2))
            }
            _ => tag(self).cmp(&tag(other)),
        }
    }
}

/// A first-order formula over `{=}` and `{¬, ∧, ∃}`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Formula {
    Eq(Term, Term),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Exists(Box<Formula>),
}

impl Term {
    pub fn zero() -> Self {
        Term::Zero
    }

    pub fn var(level: u8) -> Self {
        Term::Var(level)
    }

    pub fn succ(t: Term) -> Self {
        Term::Succ(Box::new(t))
    }

    pub fn add(a: Term, b: Term) -> Self {
        Term::Add(Box::new(a), Box::new(b))
    }

    pub fn mul(a: Term, b: Term) -> Self {
        Term::Mul(Box::new(a), Box::new(b))
    }

    /// Build the canonical numeral `S(S(...(0)...))` for `n`.
    pub fn numeral(n: usize) -> Self {
        let mut t = Term::Zero;
        for _ in 0..n {
            t = Term::succ(t);
        }
        t
    }

    /// AST node count of this term.
    pub fn size(&self) -> usize {
        match self {
            Term::Zero | Term::Var(_) => 1,
            Term::Succ(t) => 1 + t.size(),
            Term::Add(a, b) | Term::Mul(a, b) => 1 + a.size() + b.size(),
        }
    }

    /// Bitmask of de Bruijn variable levels occurring in this term.
    /// Bit `v` is set iff `Var(v)` appears (for `v < 64`).
    pub fn var_mask(&self) -> u64 {
        match self {
            Term::Zero => 0,
            Term::Var(v) => {
                debug_assert!(*v < 64);
                1u64 << (*v as u32)
            }
            Term::Succ(t) => t.var_mask(),
            Term::Add(a, b) | Term::Mul(a, b) => a.var_mask() | b.var_mask(),
        }
    }

    /// Returns true iff every variable in this term has level `<= depth`.
    pub fn is_valid_at(&self, depth: u8) -> bool {
        match self {
            Term::Zero => true,
            Term::Var(v) => *v <= depth,
            Term::Succ(t) => t.is_valid_at(depth),
            Term::Add(a, b) | Term::Mul(a, b) => a.is_valid_at(depth) && b.is_valid_at(depth),
        }
    }

    /// Evaluate this term under variable assignment `env` where `env[v]` is
    /// the value of `Var(v)`. Returns `None` on arithmetic overflow or missing var.
    pub fn eval(&self, env: &[u128]) -> Option<u128> {
        match self {
            Term::Zero => Some(0),
            Term::Var(v) => env.get(*v as usize).copied(),
            Term::Succ(t) => t.eval(env)?.checked_add(1),
            Term::Add(a, b) => a.eval(env)?.checked_add(b.eval(env)?),
            Term::Mul(a, b) => a.eval(env)?.checked_mul(b.eval(env)?),
        }
    }

    /// Replace `Var(target)` with `replacement` and shift any `Var(v)` with
    /// `v > target` down by 1 (used when eliminating the binder at level `target`).
    ///
    /// Precondition: `replacement` only mentions variables with level `< target`.
    pub fn substitute_and_eliminate(&self, target: u8, replacement: &Term) -> Term {
        match self {
            Term::Zero => Term::Zero,
            Term::Var(v) => {
                if *v == target {
                    replacement.clone()
                } else if *v > target {
                    Term::Var(*v - 1)
                } else {
                    Term::Var(*v)
                }
            }
            Term::Succ(t) => Term::succ(t.substitute_and_eliminate(target, replacement)),
            Term::Add(a, b) => Term::add(
                a.substitute_and_eliminate(target, replacement),
                b.substitute_and_eliminate(target, replacement),
            ),
            Term::Mul(a, b) => Term::mul(
                a.substitute_and_eliminate(target, replacement),
                b.substitute_and_eliminate(target, replacement),
            ),
        }
    }

    /// Shift any `Var(v)` with `v > removed` down by 1 (used when removing an
    /// unused binder at level `removed`).
    pub fn shift_down_above(&self, removed: u8) -> Term {
        match self {
            Term::Zero => Term::Zero,
            Term::Var(v) => {
                debug_assert_ne!(*v, removed);
                if *v > removed {
                    Term::Var(*v - 1)
                } else {
                    Term::Var(*v)
                }
            }
            Term::Succ(t) => Term::succ(t.shift_down_above(removed)),
            Term::Add(a, b) => Term::add(
                a.shift_down_above(removed),
                b.shift_down_above(removed),
            ),
            Term::Mul(a, b) => Term::mul(
                a.shift_down_above(removed),
                b.shift_down_above(removed),
            ),
        }
    }

    /// Try to evaluate a closed (constant) term to a `u128`.
    pub fn eval_const(&self) -> Option<u128> {
        if self.var_mask() != 0 {
            return None;
        }
        self.eval(&[])
    }

    fn fmt_prec(&self, f: &mut fmt::Formatter<'_>, parent_prec: u8) -> fmt::Result {
        // Precedence: Add = 1, Mul = 2, Atom/Succ = 3
        match self {
            Term::Zero => write!(f, "0"),
            Term::Var(0) => write!(f, "x"),
            Term::Var(v) => write!(f, "y{}", v),
            Term::Succ(t) => match t.as_ref() {
                Term::Add(_, _) | Term::Mul(_, _) => write!(f, "S({})", t),
                _ => write!(f, "S{}", t),
            },
            Term::Add(a, b) => {
                if parent_prec > 1 {
                    write!(f, "(")?;
                }
                a.fmt_prec(f, 1)?;
                write!(f, " + ")?;
                b.fmt_prec(f, 1)?;
                if parent_prec > 1 {
                    write!(f, ")")?;
                }
                Ok(())
            }
            Term::Mul(a, b) => {
                if parent_prec > 2 {
                    write!(f, "(")?;
                }
                a.fmt_prec(f, 2)?;
                write!(f, " * ")?;
                b.fmt_prec(f, 2)?;
                if parent_prec > 2 {
                    write!(f, ")")?;
                }
                Ok(())
            }
        }
    }
    /// Format this term in compact mathematical notation:
    /// - `S^k(0)` -> `k`
    /// - `S^k(t)` -> `t + k`
    /// - repeated multiplication of identical factors -> `t^k`
    /// - `y1` -> `y` when `single_binder` is true
    pub fn pretty(&self, single_binder: bool) -> String {
        let mut out = String::new();
        self.fmt_pretty(&mut out, 0, single_binder);
        out
    }

    fn peel_succ(&self) -> (usize, &Term) {
        let mut k = 0;
        let mut cur = self;
        while let Term::Succ(inner) = cur {
            k += 1;
            cur = inner;
        }
        (k, cur)
    }

    fn collect_mul_factors<'a>(&'a self, out: &mut Vec<&'a Term>) {
        match self {
            Term::Mul(a, b) => {
                a.collect_mul_factors(out);
                b.collect_mul_factors(out);
            }
            other => out.push(other),
        }
    }

    fn fmt_pretty(&self, out: &mut String, parent_prec: u8, single_binder: bool) {
        // Precedence: Add = 1, Mul = 2, Pow = 3, Atom = 4
        match self {
            Term::Zero => out.push('0'),
            Term::Var(0) => out.push('x'),
            Term::Var(1) if single_binder => out.push('y'),
            Term::Var(v) => out.push_str(&format!("y{}", v)),
            Term::Succ(_) => {
                let (k, base) = self.peel_succ();
                if *base == Term::Zero {
                    out.push_str(&k.to_string());
                } else {
                    if parent_prec > 1 {
                        out.push('(');
                    }
                    base.fmt_pretty(out, 1, single_binder);
                    out.push_str(&format!(" + {}", k));
                    if parent_prec > 1 {
                        out.push(')');
                    }
                }
            }
            Term::Add(a, b) => {
                if parent_prec > 1 {
                    out.push('(');
                }
                a.fmt_pretty(out, 1, single_binder);
                out.push_str(" + ");
                b.fmt_pretty(out, 1, single_binder);
                if parent_prec > 1 {
                    out.push(')');
                }
            }
            Term::Mul(_, _) => {
                let mut factors = Vec::new();
                self.collect_mul_factors(&mut factors);

                // Group consecutive identical factors into (factor, exponent)
                let mut grouped: Vec<(&Term, usize)> = Vec::new();
                for fac in factors {
                    if let Some((last, exp)) = grouped.last_mut() {
                        if *last == fac {
                            *exp += 1;
                            continue;
                        }
                    }
                    grouped.push((fac, 1));
                }

                let is_single_pow = grouped.len() == 1 && grouped[0].1 > 1;
                let my_prec = if is_single_pow { 3 } else { 2 };
                if parent_prec > my_prec {
                    out.push('(');
                }
                for (i, (fac, exp)) in grouped.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" * ");
                    }
                    if *exp == 1 {
                        fac.fmt_pretty(out, 2, single_binder);
                    } else {
                        fac.fmt_pretty(out, 4, single_binder);
                        out.push('^');
                        out.push_str(&exp.to_string());
                    }
                }
                if parent_prec > my_prec {
                    out.push(')');
                }
            }
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_prec(f, 0)
    }
}

impl Formula {
    pub fn eq(a: Term, b: Term) -> Self {
        Formula::Eq(a, b)
    }

    pub fn not(f: Formula) -> Self {
        Formula::Not(Box::new(f))
    }

    pub fn and(a: Formula, b: Formula) -> Self {
        Formula::And(Box::new(a), Box::new(b))
    }

    pub fn exists(f: Formula) -> Self {
        Formula::Exists(Box::new(f))
    }

    /// AST node count of this formula.
    /// Every connective (`=`, `¬`, `∧`, `∃`) counts as 1.
    pub fn size(&self) -> usize {
        match self {
            Formula::Eq(a, b) => 1 + a.size() + b.size(),
            Formula::Not(f) | Formula::Exists(f) => 1 + f.size(),
            Formula::And(a, b) => 1 + a.size() + b.size(),
        }
    }

    /// Bitmask of variable levels occurring in this formula (at their raw
    /// de Bruijn levels). Bit 0 is set iff the top-level free variable `x`
    /// appears.
    pub fn var_mask(&self) -> u64 {
        match self {
            Formula::Eq(a, b) => a.var_mask() | b.var_mask(),
            Formula::Not(f) | Formula::Exists(f) => f.var_mask(),
            Formula::And(a, b) => a.var_mask() | b.var_mask(),
        }
    }

    /// Returns true iff the free variable `x` (`Var(0)`) occurs in this formula.
    pub fn has_free_var(&self) -> bool {
        (self.var_mask() & 1) != 0
    }

    /// Returns true iff this formula contains no `∃` quantifiers.
    pub fn is_quantifier_free(&self) -> bool {
        match self {
            Formula::Eq(_, _) => true,
            Formula::Not(f) => f.is_quantifier_free(),
            Formula::And(a, b) => a.is_quantifier_free() && b.is_quantifier_free(),
            Formula::Exists(_) => false,
        }
    }

    /// Returns true iff this formula is well-scoped at top level (depth 0),
    /// meaning `Var(0)` is the only free variable and all bound variables are
    /// in scope of their enclosing `∃` binders.
    pub fn is_valid(&self) -> bool {
        self.is_valid_at(0)
    }

    /// Returns true iff this formula is well-scoped at binder depth `depth`.
    pub fn is_valid_at(&self, depth: u8) -> bool {
        match self {
            Formula::Eq(a, b) => a.is_valid_at(depth) && b.is_valid_at(depth),
            Formula::Not(f) => f.is_valid_at(depth),
            Formula::And(a, b) => a.is_valid_at(depth) && b.is_valid_at(depth),
            Formula::Exists(f) => depth < 63 && f.is_valid_at(depth + 1),
        }
    }

    /// Substitute `Var(target)` with `replacement` and shift all `Var(v)` with
    /// `v > target` down by 1.
    pub fn substitute_and_eliminate(&self, target: u8, replacement: &Term) -> Formula {
        match self {
            Formula::Eq(a, b) => Formula::eq(
                a.substitute_and_eliminate(target, replacement),
                b.substitute_and_eliminate(target, replacement),
            ),
            Formula::Not(f) => Formula::not(f.substitute_and_eliminate(target, replacement)),
            Formula::And(a, b) => Formula::and(
                a.substitute_and_eliminate(target, replacement),
                b.substitute_and_eliminate(target, replacement),
            ),
            Formula::Exists(f) => Formula::exists(f.substitute_and_eliminate(target, replacement)),
        }
    }

    /// Shift all `Var(v)` with `v > removed` down by 1.
    pub fn shift_down_above(&self, removed: u8) -> Formula {
        match self {
            Formula::Eq(a, b) => {
                Formula::eq(a.shift_down_above(removed), b.shift_down_above(removed))
            }
            Formula::Not(f) => Formula::not(f.shift_down_above(removed)),
            Formula::And(a, b) => {
                Formula::and(a.shift_down_above(removed), b.shift_down_above(removed))
            }
            Formula::Exists(f) => Formula::exists(f.shift_down_above(removed)),
        }
    }

    fn fmt_at(&self, f: &mut fmt::Formatter<'_>, depth: u8, parens_if_and: bool) -> fmt::Result {
        match self {
            Formula::Eq(a, b) => write!(f, "{} = {}", a, b),
            Formula::Not(inner) => match inner.as_ref() {
                Formula::Not(_) => {
                    write!(f, "¬")?;
                    inner.fmt_at(f, depth, true)
                }
                _ => {
                    write!(f, "¬(")?;
                    inner.fmt_at(f, depth, false)?;
                    write!(f, ")")
                }
            },
            Formula::And(a, b) => {
                if parens_if_and {
                    write!(f, "(")?;
                }
                a.fmt_at(f, depth, false)?;
                write!(f, " ∧ ")?;
                b.fmt_at(f, depth, false)?;
                if parens_if_and {
                    write!(f, ")")?;
                }
                Ok(())
            }
            Formula::Exists(body) => {
                let bound_level = depth + 1;
                if parens_if_and {
                    write!(f, "(")?;
                }
                write!(f, "∃y{}. ", bound_level)?;
                match body.as_ref() {
                    Formula::And(_, _) => {
                        write!(f, "(")?;
                        body.fmt_at(f, bound_level, false)?;
                        write!(f, ")")?;
                    }
                    _ => {
                        body.fmt_at(f, bound_level, false)?;
                    }
                }
                if parens_if_and {
                    write!(f, ")")?;
                }
                Ok(())
            }
        }
    }
    /// Maximum binder depth occurring inside this formula.
    fn max_binder_depth(&self, depth: u8) -> u8 {
        match self {
            Formula::Eq(_, _) => depth,
            Formula::Not(inner) => inner.max_binder_depth(depth),
            Formula::And(a, b) => a.max_binder_depth(depth).max(b.max_binder_depth(depth)),
            Formula::Exists(body) => body.max_binder_depth(depth + 1),
        }
    }

    /// Format this formula in compact mathematical notation (e.g. `∃y. x * (y + 4) = y^3 * (y^4 + 1) + 1`).
    pub fn pretty(&self) -> String {
        let single_binder = self.max_binder_depth(0) <= 1;
        let mut out = String::new();
        self.fmt_pretty_at(&mut out, 0, false, single_binder);
        out
    }

    fn fmt_pretty_at(&self, out: &mut String, depth: u8, parens_if_and: bool, single_binder: bool) {
        match self {
            Formula::Eq(a, b) => {
                out.push_str(&a.pretty(single_binder));
                out.push_str(" = ");
                out.push_str(&b.pretty(single_binder));
            }
            Formula::Not(inner) => match inner.as_ref() {
                Formula::Not(_) => {
                    out.push('¬');
                    inner.fmt_pretty_at(out, depth, true, single_binder);
                }
                _ => {
                    out.push_str("¬(");
                    inner.fmt_pretty_at(out, depth, false, single_binder);
                    out.push(')');
                }
            },
            Formula::And(a, b) => {
                if parens_if_and {
                    out.push('(');
                }
                a.fmt_pretty_at(out, depth, false, single_binder);
                out.push_str(" ∧ ");
                b.fmt_pretty_at(out, depth, false, single_binder);
                if parens_if_and {
                    out.push(')');
                }
            }
            Formula::Exists(body) => {
                let bound_level = depth + 1;
                if parens_if_and {
                    out.push('(');
                }
                if single_binder && bound_level == 1 {
                    out.push_str("∃y. ");
                } else {
                    out.push_str(&format!("∃y{}. ", bound_level));
                }
                match body.as_ref() {
                    Formula::And(_, _) => {
                        out.push('(');
                        body.fmt_pretty_at(out, bound_level, false, single_binder);
                        out.push(')');
                    }
                    _ => {
                        body.fmt_pretty_at(out, bound_level, false, single_binder);
                    }
                }
                if parens_if_and {
                    out.push(')');
                }
            }
        }
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_at(f, 0, false)
    }
}

/// Recursive-descent parser for `Formula` matching `Display` output.
struct Parser<'a> {
    chars: Vec<char>,
    pos: usize,
    _src: &'a str,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            chars: src.chars().collect(),
            pos: 0,
            _src: src,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.chars.len() && self.chars[self.pos].is_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<char> {
        self.skip_ws();
        self.chars.get(self.pos).copied()
    }

    fn eat(&mut self, expected: char) -> Result<(), String> {
        self.skip_ws();
        match self.chars.get(self.pos) {
            Some(&c) if c == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!(
                "expected '{}' at pos {}, got {:?}",
                expected, self.pos, other
            )),
        }
    }

    fn parse_formula(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_formula_atom()?;
        while self.peek() == Some('∧') {
            self.pos += 1;
            let rhs = self.parse_formula_atom()?;
            lhs = Formula::and(lhs, rhs);
        }
        Ok(lhs)
    }

    fn parse_formula_atom(&mut self) -> Result<Formula, String> {
        match self.peek() {
            Some('¬') => {
                self.pos += 1;
                if self.peek() == Some('(') {
                    self.pos += 1;
                    let inner = self.parse_formula()?;
                    self.eat(')')?;
                    Ok(Formula::not(inner))
                } else {
                    let inner = self.parse_formula_atom()?;
                    Ok(Formula::not(inner))
                }
            }
            Some('∃') => {
                self.pos += 1;
                self.eat('y')?;
                self.skip_ws();
                let start = self.pos;
                while self.pos < self.chars.len() && self.chars[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == start {
                    return Err(format!("expected variable index after ∃y at pos {}", self.pos));
                }
                self.eat('.')?;
                let body = self.parse_formula()?;
                Ok(Formula::exists(body))
            }
            Some('(') => {
                // Could be a parenthesized formula `(A ∧ B)` OR a term `(x + y1) = ...`
                let saved = self.pos;
                self.pos += 1;
                if let Ok(inner) = self.parse_formula() {
                    if self.eat(')').is_ok() {
                        // If followed by `=`, `+`, `*`, it was actually a term!
                        if !matches!(self.peek(), Some('=') | Some('+') | Some('*')) {
                            return Ok(inner);
                        }
                    }
                }
                self.pos = saved;
                self.parse_eq()
            }
            _ => self.parse_eq(),
        }
    }

    fn parse_eq(&mut self) -> Result<Formula, String> {
        let lhs = self.parse_add()?;
        self.eat('=')?;
        let rhs = self.parse_add()?;
        Ok(Formula::eq(lhs, rhs))
    }

    fn parse_add(&mut self) -> Result<Term, String> {
        let mut lhs = self.parse_mul()?;
        while self.peek() == Some('+') {
            self.pos += 1;
            let rhs = self.parse_mul()?;
            lhs = Term::add(lhs, rhs);
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Term, String> {
        let mut lhs = self.parse_term_atom()?;
        while self.peek() == Some('*') {
            self.pos += 1;
            let rhs = self.parse_term_atom()?;
            lhs = Term::mul(lhs, rhs);
        }
        Ok(lhs)
    }

    fn parse_term_atom(&mut self) -> Result<Term, String> {
        match self.peek() {
            Some('0') => {
                self.pos += 1;
                Ok(Term::zero())
            }
            Some('x') => {
                self.pos += 1;
                Ok(Term::var(0))
            }
            Some('y') => {
                self.pos += 1;
                let start = self.pos;
                while self.pos < self.chars.len() && self.chars[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos == start {
                    return Err(format!("expected digits after 'y' at pos {}", self.pos));
                }
                let s: String = self.chars[start..self.pos].iter().collect();
                let idx: u8 = s.parse().map_err(|e| format!("bad var index: {}", e))?;
                Ok(Term::var(idx))
            }
            Some('S') => {
                let mut count = 0usize;
                while self.pos < self.chars.len() && self.chars[self.pos] == 'S' {
                    self.pos += 1;
                    count += 1;
                }
                let mut inner = self.parse_term_atom()?;
                for _ in 0..count {
                    inner = Term::succ(inner);
                }
                Ok(inner)
            }
            Some('(') => {
                self.pos += 1;
                let inner = self.parse_add()?;
                self.eat(')')?;
                Ok(inner)
            }
            other => Err(format!(
                "unexpected token {:?} in term at pos {}",
                other, self.pos
            )),
        }
    }
}

impl Formula {
    /// Parse a formula from its standard `Display` representation.
    pub fn parse(s: &str) -> Result<Self, String> {
        let mut p = Parser::new(s);
        let f = p.parse_formula()?;
        p.skip_ws();
        if p.pos != p.chars.len() {
            return Err(format!(
                "trailing characters at pos {}: {:?}",
                p.pos,
                p.chars[p.pos..].iter().collect::<String>()
            ));
        }
        Ok(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ast_sizes() {
        // x = 0 -> 3
        let f3 = Formula::eq(Term::var(0), Term::zero());
        assert_eq!(f3.size(), 3);

        // x = S(0) -> 4
        let f4 = Formula::eq(Term::var(0), Term::numeral(1));
        assert_eq!(f4.size(), 4);

        // ∃y1. x = y1 -> 4
        let fe = Formula::exists(Formula::eq(Term::var(0), Term::var(1)));
        assert_eq!(fe.size(), 4);

        // x + x = S(0) -> 1 + (1 + 1 + 1) + (1 + 1) = 6
        let f6 = Formula::eq(
            Term::add(Term::var(0), Term::var(0)),
            Term::numeral(1),
        );
        assert_eq!(f6.size(), 6);
    }

    #[test]
    fn validity_checks() {
        let valid = Formula::exists(Formula::and(
            Formula::eq(Term::var(0), Term::var(1)),
            Formula::exists(Formula::eq(Term::var(1), Term::var(2))),
        ));
        assert!(valid.is_valid());
        assert!(valid.has_free_var());

        // Var(1) at depth 0 is out of scope
        let invalid = Formula::eq(Term::var(0), Term::var(1));
        assert!(!invalid.is_valid());

        // Var(2) at depth 1 is out of scope
        let invalid_nested = Formula::exists(Formula::eq(Term::var(0), Term::var(2)));
        assert!(!invalid_nested.is_valid());

        // Closed sentence has no free var
        let closed = Formula::eq(Term::zero(), Term::zero());
        assert!(closed.is_valid());
        assert!(!closed.has_free_var());
    }

    #[test]
    fn eval_and_overflow() {
        let t = Term::mul(Term::var(0), Term::succ(Term::var(0)));
        assert_eq!(t.eval(&[5]), Some(30));
        assert_eq!(t.eval(&[u128::MAX]), None);
    }

    #[test]
    fn display_formatting() {
        let f = Formula::exists(Formula::and(
            Formula::eq(Term::var(0), Term::mul(Term::var(1), Term::var(1))),
            Formula::not(Formula::eq(Term::var(1), Term::zero())),
        ));
        assert_eq!(format!("{}", f), "∃y1. (x = y1 * y1 ∧ ¬(y1 = 0))");
        assert_eq!(f.pretty(), "∃y. (x = y^2 ∧ ¬(y = 0))");

        // Associativity parens omitted for * and +, kept when * wraps +
        let y = Term::var(1);
        let y3 = Term::mul(y.clone(), Term::mul(y.clone(), y.clone()));
        assert_eq!(format!("{}", y3), "y1 * y1 * y1");
        assert_eq!(y3.pretty(true), "y^3");

        let n24 = Formula::exists(Formula::eq(
            Term::mul(Term::var(0), Term::succ(Term::succ(Term::succ(Term::succ(y.clone()))))),
            Term::succ(Term::mul(
                y.clone(),
                Term::mul(
                    y.clone(),
                    Term::mul(
                        y.clone(),
                        Term::succ(Term::mul(
                            y.clone(),
                            Term::mul(y.clone(), Term::mul(y.clone(), y.clone())),
                        )),
                    ),
                ),
            )),
        ));
        assert_eq!(
            format!("{}", n24),
            "∃y1. x * SSSSy1 = S(y1 * y1 * y1 * S(y1 * y1 * y1 * y1))"
        );
        assert_eq!(n24.pretty(), "∃y. x * (y + 4) = y^3 * (y^4 + 1) + 1");
    }

    #[test]
    fn substitute_and_eliminate_shifts_inner_binders() {
        // Inside ∃y1. ∃y2. (y2 = y1 + x), eliminating y1 := S(0) yields ∃y1. (y1 = S(0) + x)
        let inner = Formula::exists(Formula::eq(
            Term::var(2),
            Term::add(Term::var(1), Term::var(0)),
        ));
        let eliminated = inner.substitute_and_eliminate(1, &Term::numeral(1));
        assert!(eliminated.is_valid());
        assert_eq!(format!("{}", eliminated), "∃y1. y1 = S0 + x");
        assert_eq!(format!("{}", Term::numeral(4)), "SSSS0");
        assert_eq!(
            format!("{}", Term::succ(Term::add(Term::var(0), Term::zero()))),
            "S(x + 0)"
        );
    }
}
