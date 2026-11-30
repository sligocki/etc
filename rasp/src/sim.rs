use std::fmt;

use crate::opcodes::{InstructionSet, StepAction};
use crate::state::{AccessTracker, Program, State, Value};

/// Configuration for running a RASP simulation.
#[derive(Clone, Copy, Debug)]
pub struct SimConfig {
    /// Maximum number of steps to simulate before returning `StepLimit`.
    pub max_steps: u64,
    /// Enable Brent's cycle detection to stop early on repeating states.
    pub detect_cycles: bool,
}

impl Default for SimConfig {
    fn default() -> Self {
        Self {
            max_steps: 10_000,
            detect_cycles: true,
        }
    }
}

/// Terminal outcome of simulating a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimOutcome {
    /// Program halted cleanly. `steps` includes the final halt step.
    Halted { steps: u64 },
    /// Machine entered a repeating state cycle.
    Cycle { steps: u64, cycle_len: u64 },
    /// Reached `max_steps` without halting or cycling.
    StepLimit { steps: u64 },
    /// Register addition or instruction counter overflowed `Value`.
    Overflow { steps: u64 },
}

impl SimOutcome {
    pub fn steps(&self) -> u64 {
        match *self {
            SimOutcome::Halted { steps }
            | SimOutcome::Cycle { steps, .. }
            | SimOutcome::StepLimit { steps }
            | SimOutcome::Overflow { steps } => steps,
        }
    }

    pub fn is_halted(&self) -> bool {
        matches!(self, SimOutcome::Halted { .. })
    }
}

impl fmt::Display for SimOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SimOutcome::Halted { steps } => write!(f, "Halted in {steps} steps"),
            SimOutcome::Cycle { steps, cycle_len } => {
                write!(f, "Cycle detected at step {steps} (period {cycle_len})")
            }
            SimOutcome::StepLimit { steps } => write!(f, "Step limit reached ({steps} steps)"),
            SimOutcome::Overflow { steps } => write!(f, "Overflow at step {steps}"),
        }
    }
}

/// Information about a single executed step, produced when tracing.
#[derive(Clone, Debug)]
pub struct TraceStep {
    pub step: u64,
    pub ic_before: Value,
    pub op: Value,
    pub x: Value,
    pub y: Value,
    pub action: StepAction,
}

/// Execute a single fetch-advance-execute cycle on `state`:
/// 1. Read `op = R[IC]`, `x = R[IC + 1]`, `y = R[IC + 2]`
/// 2. Update `IC += 3`
/// 3. Execute `op(x, y)` using `isa`
#[inline]
pub fn step<I: InstructionSet>(state: &mut State, isa: &I) -> StepAction {
    let ic = state.ic;
    let Some(ic1) = ic.checked_add(1) else {
        return StepAction::Overflow;
    };
    let Some(ic2) = ic.checked_add(2) else {
        return StepAction::Overflow;
    };
    let Some(next_ic) = ic.checked_add(3) else {
        return StepAction::Overflow;
    };

    let op = state.get(ic);
    let x = state.get(ic1);
    let y = state.get(ic2);
    state.ic = next_ic;

    isa.execute(state, op, x, y)
}

/// Execute a single fetch-advance-execute cycle while recording register
/// accesses in `tracker`.
#[inline]
pub fn step_tracked<I: InstructionSet>(
    state: &mut State,
    isa: &I,
    tracker: &mut AccessTracker,
) -> StepAction {
    let ic = state.ic;
    let Some(ic1) = ic.checked_add(1) else {
        return StepAction::Overflow;
    };
    let Some(ic2) = ic.checked_add(2) else {
        return StepAction::Overflow;
    };
    let Some(next_ic) = ic.checked_add(3) else {
        return StepAction::Overflow;
    };

    tracker.record_exact_read(ic);

    let op = state.get(ic);
    let x = state.get(ic1);
    let y = state.get(ic2);
    state.ic = next_ic;

    isa.execute_tracked(state, ic1, ic2, op, x, y, tracker)
}

/// Simulate `program` to completion (or limit) under `isa` and `config`.
pub fn simulate<I: InstructionSet>(
    program: &Program,
    isa: &I,
    config: SimConfig,
) -> (SimOutcome, State) {
    let mut state = State::from_program(program);
    let outcome = run_state(&mut state, isa, config);
    (outcome, state)
}

/// Run an existing `State` until halt, cycle, overflow, or `config.max_steps`.
pub fn run_state<I: InstructionSet>(
    state: &mut State,
    isa: &I,
    config: SimConfig,
) -> SimOutcome {
    if !config.detect_cycles {
        for step_num in 1..=config.max_steps {
            match step(state, isa) {
                StepAction::Halt => return SimOutcome::Halted { steps: step_num },
                StepAction::Overflow => return SimOutcome::Overflow { steps: step_num },
                StepAction::Continue => {}
            }
        }
        return SimOutcome::StepLimit {
            steps: config.max_steps,
        };
    }

    // Brent's cycle detection with accessed-register and monotone tracking.
    let mut power: u64 = 1;
    let mut lam: u64 = 0;
    let mut snap = state.snapshot();
    let mut tracker = AccessTracker::new(snap.blank_start());

    for step_num in 1..=config.max_steps {
        match step_tracked(state, isa, &mut tracker) {
            StepAction::Halt => return SimOutcome::Halted { steps: step_num },
            StepAction::Overflow => return SimOutcome::Overflow { steps: step_num },
            StepAction::Continue => {
                lam += 1;
                if tracker.is_cycle(state, &snap) {
                    return SimOutcome::Cycle {
                        steps: step_num,
                        cycle_len: lam,
                    };
                }
                if lam == power {
                    snap = state.snapshot();
                    tracker.reset(snap.blank_start());
                    power = power.saturating_mul(2);
                    lam = 0;
                }
            }
        }
    }

    SimOutcome::StepLimit {
        steps: config.max_steps,
    }
}

/// Simulate `program` while invoking `on_step` after every step for tracing.
pub fn simulate_with_trace<I, F>(
    program: &Program,
    isa: &I,
    config: SimConfig,
    mut on_step: F,
) -> (SimOutcome, State)
where
    I: InstructionSet,
    F: FnMut(&TraceStep, &State),
{
    let mut state = State::from_program(program);

    let mut power: u64 = 1;
    let mut lam: u64 = 0;
    let mut saved = if config.detect_cycles {
        let snap = state.snapshot();
        let tracker = AccessTracker::new(snap.blank_start());
        Some((snap, tracker))
    } else {
        None
    };

    for step_num in 1..=config.max_steps {
        let ic_before = state.ic;
        let (op, x, y, action) = match (
            ic_before.checked_add(1),
            ic_before.checked_add(2),
            ic_before.checked_add(3),
        ) {
            (Some(ic1), Some(ic2), Some(next_ic)) => {
                let op = state.get(ic_before);
                let x = state.get(ic1);
                let y = state.get(ic2);
                state.ic = next_ic;
                let action = if let Some((_, ref mut tracker)) = saved {
                    tracker.record_exact_read(ic_before);
                    isa.execute_tracked(&mut state, ic1, ic2, op, x, y, tracker)
                } else {
                    isa.execute(&mut state, op, x, y)
                };
                (op, x, y, action)
            }
            _ => (state.get(ic_before), 0, 0, StepAction::Overflow),
        };

        let trace = TraceStep {
            step: step_num,
            ic_before,
            op,
            x,
            y,
            action,
        };
        on_step(&trace, &state);

        match action {
            StepAction::Halt => return (SimOutcome::Halted { steps: step_num }, state),
            StepAction::Overflow => return (SimOutcome::Overflow { steps: step_num }, state),
            StepAction::Continue => {
                if let Some((ref mut snap, ref mut tracker)) = saved {
                    lam += 1;
                    if tracker.is_cycle(&state, snap) {
                        return (
                            SimOutcome::Cycle {
                                steps: step_num,
                                cycle_len: lam,
                            },
                            state,
                        );
                    }
                    if lam == power {
                        *snap = state.snapshot();
                        tracker.reset(snap.blank_start());
                        power = power.saturating_mul(2);
                        lam = 0;
                    }
                }
            }
        }
    }

    (
        SimOutcome::StepLimit {
            steps: config.max_steps,
        },
        state,
    )
}
