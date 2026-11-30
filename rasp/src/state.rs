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
    ic: Value,
    dense: Vec<Value>,
    sparse: Vec<(Value, Value)>,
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
