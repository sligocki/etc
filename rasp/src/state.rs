use std::collections::BTreeMap;
use std::fmt;

/// Register and instruction-counter value type.
///
/// Using `u64` with checked arithmetic keeps simulation fast while still
/// detecting overflow cleanly (so a future `BigUint` fallback can be added).
pub type Value = u64;

/// Upper bound on dense `Vec`-backed register indices.
/// Indices >= `DENSE_LIMIT` are stored sparsely in a `BTreeMap` to avoid OOM
/// when a program addresses very large register indices.
const DENSE_LIMIT: usize = 4096;

/// A RASP program: an initial prefix of register values (all remaining
/// registers start at 0) and a starting instruction counter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Program {
    pub regs: Vec<Value>,
    pub start_ic: Value,
}

impl Program {
    pub fn new(regs: Vec<Value>, start_ic: Value) -> Self {
        Self { regs, start_ic }
    }
}

impl fmt::Display for Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "IC={} [", self.start_ic)?;
        for (i, v) in self.regs.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{v}")?;
        }
        write!(f, "]")
    }
}

/// Runtime state of a RASP machine: an infinite sequence of registers
/// (initially 0 beyond the program prefix) and a separate instruction counter.
#[derive(Clone, Debug)]
pub struct State {
    pub ic: Value,
    dense: Vec<Value>,
    sparse: BTreeMap<Value, Value>,
}

/// Canonical, trimmed snapshot of a `State` used for cycle detection.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StateSnapshot {
    pub ic: Value,
    dense: Vec<Value>,
    sparse: Vec<(Value, Value)>,
}

impl StateSnapshot {
    /// Read register `R[idx]` from the snapshot. Unassigned registers read as `0`.
    #[inline]
    pub fn get(&self, idx: Value) -> Value {
        if idx < self.dense.len() as Value {
            self.dense[idx as usize]
        } else if self.sparse.is_empty() {
            0
        } else {
            self.sparse
                .binary_search_by_key(&idx, |&(k, _)| k)
                .map(|i| self.sparse[i].1)
                .unwrap_or(0)
        }
    }

    /// Smallest index `b` such that every register `R[i]` with `i >= b` is `0`
    /// in this snapshot. Returns `None` only if `R[Value::MAX]` is non-zero.
    #[inline]
    pub fn blank_start(&self) -> Option<Value> {
        if let Some(&(max_k, _)) = self.sparse.last() {
            max_k.checked_add(1)
        } else {
            Some(self.dense.len() as Value)
        }
    }
}

/// Tracks which registers have been read or written since the last cycle
/// detection snapshot.
///
/// Uses `u64` bitmasks for register indices `< 64` (zero allocations on the
/// hot path) and small fallback `Vec`s for indices `>= 64`.
#[derive(Clone, Debug, Default)]
pub struct AccessTracker {
    untracked: bool,
    blank_start: Option<Value>,
    used_blank_read: bool,
    wrote_in_blank: bool,
    read_lo: u64,
    exact_lo: u64,
    nondec_lo: u64,
    written_lo: u64,
    read_hi: Vec<Value>,
    exact_hi: Vec<Value>,
    nondec_hi: Vec<Value>,
    written_hi: Vec<Value>,
}

impl AccessTracker {
    pub fn new(blank_start: Option<Value>) -> Self {
        Self {
            blank_start,
            ..Self::default()
        }
    }

    #[inline]
    pub fn reset(&mut self, blank_start: Option<Value>) {
        self.untracked = false;
        self.blank_start = blank_start;
        self.used_blank_read = false;
        self.wrote_in_blank = false;
        self.read_lo = 0;
        self.exact_lo = 0;
        self.nondec_lo = 0;
        self.written_lo = 0;
        self.read_hi.clear();
        self.exact_hi.clear();
        self.nondec_hi.clear();
        self.written_hi.clear();
    }

    /// Returns true if `idx` lies in the snapshot's untouched all-zero tail.
    #[inline]
    pub fn is_in_blank(&self, idx: Value) -> bool {
        matches!(self.blank_start, Some(b) if idx >= b)
    }

    /// Record that an instruction relied on reading a register in the
    /// snapshot's blank tail via a potentially growing address.
    #[inline]
    pub fn record_blank_read(&mut self) {
        self.used_blank_read = true;
    }

    /// Mark that an instruction with unknown access semantics ran, forcing
    /// fallback to full-state snapshot comparison.
    #[inline]
    pub fn mark_untracked(&mut self) {
        self.untracked = true;
    }

    /// Record a read of register `idx` whose exact value affects control flow
    /// or anti-monotone operations (instruction fetch, `MONUS` subtrahend, or
    /// a `JPOS` branch that was NOT taken).
    #[inline]
    pub fn record_exact_read(&mut self, idx: Value) {
        if idx < 64 {
            let bit = 1u64 << idx;
            self.read_lo |= bit;
            self.exact_lo |= bit;
        } else {
            push_unique(&mut self.read_hi, idx);
            push_unique(&mut self.exact_hi, idx);
        }
    }

    /// Record a read of register `idx` in a monotone position (`ADD` operands,
    /// `MONUS` minuend, or a `JPOS` branch that WAS taken).
    #[inline]
    pub fn record_nondec_read(&mut self, idx: Value) {
        if idx < 64 {
            let bit = 1u64 << idx;
            self.read_lo |= bit;
            self.nondec_lo |= bit;
        } else {
            push_unique(&mut self.read_hi, idx);
            push_unique(&mut self.nondec_hi, idx);
        }
    }

    /// Record a write to register `idx`.
    #[inline]
    pub fn record_write(&mut self, idx: Value) {
        if self.is_in_blank(idx) {
            self.wrote_in_blank = true;
        }
        if idx < 64 {
            self.written_lo |= 1u64 << idx;
        } else {
            push_unique(&mut self.written_hi, idx);
        }
    }

    /// Check whether `state` provably repeats the execution from `snap`:
    /// 1. Exact accessed-register cycle: `IC` matches and every register read
    ///    since `snap` has the exact same value as in `snap`.
    /// 2. Monotone cycle: `IC` matches, no `exact` register was written since
    ///    `snap`, every `nondec` register is `>=` its value in `snap`, and if
    ///    any read relied on the blank tail, nothing in the blank tail was
    ///    written since `snap`.
    #[inline]
    pub fn is_cycle(&self, state: &State, snap: &StateSnapshot) -> bool {
        if state.ic != snap.ic {
            return false;
        }
        if self.untracked {
            return state.matches_snapshot(snap);
        }

        // Case 1: every register read since the snapshot is unchanged.
        if all_equal_lo(self.read_lo, state, snap)
            && self.read_hi.iter().all(|&r| state.get(r) == snap.get(r))
        {
            return true;
        }

        // Case 2: monotone cycle — no exact-dependency register was written,
        // no blank-tail write invalidated a blank-tail read, and all
        // monotone-dependency registers are non-decreasing.
        if self.used_blank_read && self.wrote_in_blank {
            return false;
        }
        if (self.exact_lo & self.written_lo) != 0 {
            return false;
        }
        if !self.exact_hi.is_empty()
            && !self.written_hi.is_empty()
            && self.exact_hi.iter().any(|r| self.written_hi.contains(r))
        {
            return false;
        }

        all_ge_lo(self.nondec_lo, state, snap)
            && self.nondec_hi.iter().all(|&r| state.get(r) >= snap.get(r))
    }
}

#[inline]
fn push_unique(v: &mut Vec<Value>, idx: Value) {
    if !v.contains(&idx) {
        v.push(idx);
    }
}

#[inline]
fn all_equal_lo(mut mask: u64, state: &State, snap: &StateSnapshot) -> bool {
    while mask != 0 {
        let idx = mask.trailing_zeros() as Value;
        if state.get(idx) != snap.get(idx) {
            return false;
        }
        mask &= mask - 1;
    }
    true
}

#[inline]
fn all_ge_lo(mut mask: u64, state: &State, snap: &StateSnapshot) -> bool {
    while mask != 0 {
        let idx = mask.trailing_zeros() as Value;
        if state.get(idx) < snap.get(idx) {
            return false;
        }
        mask &= mask - 1;
    }
    true
}

impl State {
    /// Create a fresh machine state initialized from a `Program`.
    pub fn from_program(program: &Program) -> Self {
        let mut dense = Vec::with_capacity(program.regs.len().min(DENSE_LIMIT));
        let mut sparse = BTreeMap::new();

        for (i, &v) in program.regs.iter().enumerate() {
            if i < DENSE_LIMIT {
                dense.push(v);
            } else if v != 0 {
                sparse.insert(i as Value, v);
            }
        }

        Self {
            ic: program.start_ic,
            dense,
            sparse,
        }
    }

    /// Read register `R[idx]`. Unassigned registers read as `0`.
    #[inline]
    pub fn get(&self, idx: Value) -> Value {
        if idx < self.dense.len() as Value {
            self.dense[idx as usize]
        } else if idx < DENSE_LIMIT as Value {
            0
        } else {
            self.sparse.get(&idx).copied().unwrap_or(0)
        }
    }

    /// Write `val` to register `R[idx]`.
    #[inline]
    pub fn set(&mut self, idx: Value, val: Value) {
        if idx < DENSE_LIMIT as Value {
            let i = idx as usize;
            if i < self.dense.len() {
                self.dense[i] = val;
            } else if val != 0 {
                self.dense.resize(i + 1, 0);
                self.dense[i] = val;
            }
        } else if val == 0 {
            self.sparse.remove(&idx);
        } else {
            self.sparse.insert(idx, val);
        }
    }

    /// Return the trimmed dense prefix slice (without trailing zeros).
    #[inline]
    fn trimmed_dense(&self) -> &[Value] {
        let mut len = self.dense.len();
        while len > 0 && self.dense[len - 1] == 0 {
            len -= 1;
        }
        &self.dense[..len]
    }

    /// Capture a canonical snapshot for cycle detection.
    pub fn snapshot(&self) -> StateSnapshot {
        StateSnapshot {
            ic: self.ic,
            dense: self.trimmed_dense().to_vec(),
            sparse: self.sparse.iter().map(|(&k, &v)| (k, v)).collect(),
        }
    }

    /// Compare this state against a previously captured snapshot without
    /// allocating.
    #[inline]
    pub fn matches_snapshot(&self, snap: &StateSnapshot) -> bool {
        if self.ic != snap.ic {
            return false;
        }
        if self.trimmed_dense() != snap.dense.as_slice() {
            return false;
        }
        if self.sparse.len() != snap.sparse.len() {
            return false;
        }
        self.sparse
            .iter()
            .zip(snap.sparse.iter())
            .all(|((&k1, &v1), &(k2, v2))| k1 == k2 && v1 == v2)
    }

    /// Iterate over all non-zero `(register_index, value)` pairs in ascending order.
    pub fn non_zero_registers(&self) -> Vec<(Value, Value)> {
        let mut out = Vec::new();
        for (i, &v) in self.dense.iter().enumerate() {
            if v != 0 {
                out.push((i as Value, v));
            }
        }
        for (&k, &v) in &self.sparse {
            out.push((k, v));
        }
        out
    }
}

impl fmt::Display for State {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "IC={} regs=[", self.ic)?;
        let dense = self.trimmed_dense();
        for (i, v) in dense.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{v}")?;
        }
        write!(f, "]")?;
        if !self.sparse.is_empty() {
            write!(f, " sparse={{")?;
            for (idx, (&k, &v)) in self.sparse.iter().enumerate() {
                if idx > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "R[{k}]={v}")?;
            }
            write!(f, "}}")?;
        }
        Ok(())
    }
}
