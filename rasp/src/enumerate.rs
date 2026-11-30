use std::time::{Duration, Instant};

use rayon::prelude::*;

use crate::opcodes::InstructionSet;
use crate::sim::{SimConfig, SimOutcome, simulate};
use crate::state::{Program, Value};

/// A RASP program domain parameterized by:
/// - `length` (`n`): number of initialized prefix registers
/// - `num_values` (`k`): each initial register takes a value in `0..k`
///
/// Starting instruction counter `start_ic` is enumerated over `0..n`
/// (or `0` when `n == 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domain {
    pub length: usize,
    pub num_values: Value,
}

impl Domain {
    pub fn new(length: usize, num_values: Value) -> Self {
        Self { length, num_values }
    }

    /// Total number of programs in this domain:
    /// - `1` when `length == 0` (the empty program at `IC=0`)
    /// - `length * num_values^length` when `length > 0`
    ///
    /// Returns `None` if the count overflows `u64`.
    pub fn total_programs(&self) -> Option<u64> {
        if self.length == 0 {
            return Some(1);
        }
        if self.num_values == 0 {
            return Some(0);
        }
        let n = u64::try_from(self.length).ok()?;
        let pow = self.num_values.checked_pow(u32::try_from(self.length).ok()?)?;
        pow.checked_mul(n)
    }

    /// Decode a linear index in `0..total_programs()` into `program` in-place.
    pub fn decode_into(&self, idx: u64, program: &mut Program) {
        program.regs.resize(self.length, 0);
        if self.length == 0 {
            program.start_ic = 0;
            return;
        }

        let n = self.length as u64;
        program.start_ic = idx % n;
        let mut rem = idx / n;

        // Decode base-k digits into regs[0..n] (most-significant at index 0
        // so lexicographic order matches index order for a fixed start_ic).
        let k = self.num_values;
        for slot in program.regs.iter_mut().rev() {
            *slot = rem % k;
            rem /= k;
        }
    }

    /// Construct the `Program` corresponding to `idx`.
    pub fn program_from_index(&self, idx: u64) -> Program {
        let mut p = Program::new(Vec::with_capacity(self.length), 0);
        self.decode_into(idx, &mut p);
        p
    }
}

/// Configuration for enumerating a `Domain`.
#[derive(Clone, Copy, Debug)]
pub struct EnumConfig {
    pub domain: Domain,
    pub sim: SimConfig,
    /// Maximum number of holdout (`StepLimit` or `Overflow`) examples to collect.
    pub max_holdouts: usize,
}

/// Aggregated statistics and champion from enumerating a `Domain`.
#[derive(Clone, Debug)]
pub struct EnumResult {
    pub domain: Domain,
    pub total: u64,
    pub halted: u64,
    pub cycles: u64,
    pub step_limit: u64,
    pub overflows: u64,
    pub champion: Option<(Program, u64)>,
    pub champion_ties: u64,
    pub holdouts: Vec<(Program, SimOutcome)>,
    pub elapsed: Duration,
}

#[derive(Default)]
struct PartialResult {
    halted: u64,
    cycles: u64,
    step_limit: u64,
    overflows: u64,
    champion: Option<(Program, u64)>,
    champion_ties: u64,
    holdouts: Vec<(Program, SimOutcome)>,
}

impl PartialResult {
    fn merge(mut self, other: Self, max_holdouts: usize) -> Self {
        self.halted += other.halted;
        self.cycles += other.cycles;
        self.step_limit += other.step_limit;
        self.overflows += other.overflows;

        match (&self.champion, other.champion) {
            (None, Some(c)) => {
                self.champion = Some(c);
                self.champion_ties = other.champion_ties;
            }
            (Some((_, best)), Some((prog, steps))) => {
                if steps > *best {
                    self.champion = Some((prog, steps));
                    self.champion_ties = other.champion_ties;
                } else if steps == *best {
                    self.champion_ties += other.champion_ties;
                }
            }
            (_, None) => {}
        }

        if self.holdouts.len() < max_holdouts {
            let remaining = max_holdouts - self.holdouts.len();
            self.holdouts
                .extend(other.holdouts.into_iter().take(remaining));
        }

        self
    }
}

/// Enumerate all programs in `config.domain` in parallel using `rayon`,
/// returning aggregate statistics, the longest-running halting champion, and
/// a sample of holdout programs.
///
/// Panics if `config.domain.total_programs()` overflows `u64`.
pub fn enumerate_domain<I: InstructionSet>(isa: &I, config: EnumConfig) -> EnumResult {
    let start = Instant::now();
    let total = config
        .domain
        .total_programs()
        .expect("domain size overflows u64");
    let max_holdouts = config.max_holdouts;

    let merged = (0..total)
        .into_par_iter()
        .fold(
            || {
                (
                    PartialResult::default(),
                    Program::new(vec![0; config.domain.length], 0),
                )
            },
            |(mut acc, mut prog), idx| {
                config.domain.decode_into(idx, &mut prog);
                let (outcome, _) = simulate(&prog, isa, config.sim);

                match outcome {
                    SimOutcome::Halted { steps } => {
                        acc.halted += 1;
                        match &acc.champion {
                            None => {
                                acc.champion = Some((prog.clone(), steps));
                                acc.champion_ties = 1;
                            }
                            Some((_, best)) if steps > *best => {
                                acc.champion = Some((prog.clone(), steps));
                                acc.champion_ties = 1;
                            }
                            Some((_, best)) if steps == *best => {
                                acc.champion_ties += 1;
                            }
                            _ => {}
                        }
                    }
                    SimOutcome::Cycle { .. } => {
                        acc.cycles += 1;
                    }
                    SimOutcome::StepLimit { .. } => {
                        acc.step_limit += 1;
                        if acc.holdouts.len() < max_holdouts {
                            acc.holdouts.push((prog.clone(), outcome));
                        }
                    }
                    SimOutcome::Overflow { .. } => {
                        acc.overflows += 1;
                        if acc.holdouts.len() < max_holdouts {
                            acc.holdouts.push((prog.clone(), outcome));
                        }
                    }
                }

                (acc, prog)
            },
        )
        .map(|(acc, _)| acc)
        .reduce(PartialResult::default, |a, b| a.merge(b, max_holdouts));

    EnumResult {
        domain: config.domain,
        total,
        halted: merged.halted,
        cycles: merged.cycles,
        step_limit: merged.step_limit,
        overflows: merged.overflows,
        champion: merged.champion,
        champion_ties: merged.champion_ties,
        holdouts: merged.holdouts,
        elapsed: start.elapsed(),
    }
}
