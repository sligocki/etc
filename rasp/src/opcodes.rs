use crate::state::{AccessTracker, State, Value};

/// Outcome of executing a single decoded instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepAction {
    /// Continue execution on the next cycle.
    Continue,
    /// The machine halted cleanly on this step.
    Halt,
    /// An arithmetic or instruction-counter operation overflowed `Value`.
    Overflow,
}

/// Pluggable opcode semantics for a fixed 3-word fetch-advance-execute RASP
/// machine (`op = R[IC], x = R[IC+1], y = R[IC+2]; IC += 3; execute(op, x, y)`).
///
/// Implement this trait to experiment with alternative opcode assignments or
/// instruction semantics without changing the simulator or enumerator.
pub trait InstructionSet: Sync + Send {
    /// Short identifier for this instruction set.
    fn name(&self) -> &'static str;

    /// Default domain alphabet size `k` (e.g., 4 for `{0, 1, 2, 3}`).
    fn default_num_values(&self) -> Value {
        4
    }

    /// Execute `op` with parameters `(x, y)` after `IC` has already been
    /// advanced by 3.
    fn execute(&self, state: &mut State, op: Value, x: Value, y: Value) -> StepAction;

    /// Execute `op(x, y)` while recording register accesses into `tracker` for
    /// accessed-register and monotone cycle detection.
    ///
    /// `ic1` and `ic2` are the register indices from which `x` and `y` were
    /// fetched (`IC + 1` and `IC + 2` before advancing `IC`).
    ///
    /// Custom instruction sets that do not override this method automatically
    /// fall back to exact full-state cycle detection.
    #[inline]
    fn execute_tracked(
        &self,
        state: &mut State,
        ic1: Value,
        ic2: Value,
        op: Value,
        x: Value,
        y: Value,
        tracker: &mut AccessTracker,
    ) -> StepAction {
        let _ = (ic1, ic2);
        tracker.mark_untracked();
        self.execute(state, op, x, y)
    }

    /// Human-readable disassembly of an instruction for trace output.
    fn format_instruction(&self, op: Value, x: Value, y: Value) -> String {
        format!("OP({op}) {x} {y}")
    }
}

/// The standard 4-opcode RASP instruction set:
/// - `0`: `HALT`
/// - `1`: `ADD x y`   — `R[x] += R[y]` (checked for overflow)
/// - `2`: `MONUS x y` — `R[x] = R[x].saturating_sub(R[y])`
/// - `3`: `JPOS x y`  — `if R[x] > 0 { IC = y }`
/// - `>= 4`: `HALT`
#[derive(Clone, Copy, Debug, Default)]
pub struct StandardRasp;

impl InstructionSet for StandardRasp {
    fn name(&self) -> &'static str {
        "standard"
    }

    fn default_num_values(&self) -> Value {
        4
    }

    #[inline]
    fn execute(&self, state: &mut State, op: Value, x: Value, y: Value) -> StepAction {
        match op {
            0 => StepAction::Halt,
            1 => {
                // ADD x y := R[x] += R[y]
                let rx = state.get(x);
                let ry = state.get(y);
                match rx.checked_add(ry) {
                    Some(sum) => {
                        state.set(x, sum);
                        StepAction::Continue
                    }
                    None => StepAction::Overflow,
                }
            }
            2 => {
                // MONUS x y := R[x] -= R[y] (saturated at 0)
                let rx = state.get(x);
                let ry = state.get(y);
                state.set(x, rx.saturating_sub(ry));
                StepAction::Continue
            }
            3 => {
                // JPOS x y := if R[x] > 0 then IC = y
                if state.get(x) > 0 {
                    state.ic = y;
                }
                StepAction::Continue
            }
            _ => StepAction::Halt,
        }
    }

    #[inline]
    fn execute_tracked(
        &self,
        state: &mut State,
        ic1: Value,
        ic2: Value,
        op: Value,
        x: Value,
        y: Value,
        tracker: &mut AccessTracker,
    ) -> StepAction {
        match op {
            0 => StepAction::Halt,
            1 => {
                tracker.record_exact_read(ic1);
                if tracker.is_in_blank(y) {
                    tracker.record_nondec_read(ic2);
                    tracker.record_blank_read();
                } else {
                    tracker.record_exact_read(ic2);
                }
                tracker.record_nondec_read(x);
                tracker.record_nondec_read(y);
                tracker.record_write(x);
                let rx = state.get(x);
                let ry = state.get(y);
                match rx.checked_add(ry) {
                    Some(sum) => {
                        state.set(x, sum);
                        StepAction::Continue
                    }
                    None => StepAction::Overflow,
                }
            }
            2 => {
                tracker.record_exact_read(ic1);
                if tracker.is_in_blank(y) {
                    tracker.record_nondec_read(ic2);
                    tracker.record_blank_read();
                    tracker.record_nondec_read(y);
                } else {
                    tracker.record_exact_read(ic2);
                    tracker.record_exact_read(y);
                }
                tracker.record_nondec_read(x);
                tracker.record_write(x);
                let rx = state.get(x);
                let ry = state.get(y);
                state.set(x, rx.saturating_sub(ry));
                StepAction::Continue
            }
            3 => {
                tracker.record_exact_read(ic2);
                if state.get(x) > 0 {
                    tracker.record_exact_read(ic1);
                    tracker.record_nondec_read(x);
                    state.ic = y;
                } else if tracker.is_in_blank(x) {
                    tracker.record_nondec_read(ic1);
                    tracker.record_blank_read();
                    tracker.record_nondec_read(x);
                } else {
                    tracker.record_exact_read(ic1);
                    tracker.record_exact_read(x);
                }
                StepAction::Continue
            }
            _ => StepAction::Halt,
        }
    }

    fn format_instruction(&self, op: Value, x: Value, y: Value) -> String {
        match op {
            0 => format!("HALT ({x}, {y})"),
            1 => format!("ADD R[{x}], R[{y}]"),
            2 => format!("MONUS R[{x}], R[{y}]"),
            3 => format!("JPOS R[{x}], -> {y}"),
            n => format!("HALT(op={n}, {x}, {y})"),
        }
    }
}
