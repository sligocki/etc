use rasp::{
    Domain, EnumConfig, InstructionSet, Program, SimConfig, SimOutcome, StandardRasp, State,
    StepAction, Value, enumerate_domain, simulate,
};

#[test]
fn immediate_halt_counts_final_step() {
    let p = Program::new(vec![0], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 1 });
    assert_eq!(state.ic, 3);
}

#[test]
fn opcode_ge_4_halts() {
    let p = Program::new(vec![4, 1, 2], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 1 });
    assert_eq!(state.ic, 3);
}

#[test]
fn add_and_monus_semantics() {
    // R[0..9] = [1, 8, 6, 2, 8, 7, 10, 4, 7]
    // Step 1 (IC=0): ADD R[8], R[6] -> R[8] = 7 + 10 = 17, IC = 3
    // Step 2 (IC=3): MONUS R[8], R[7] -> R[8] = 17 - 4 = 13, IC = 6
    // Step 3 (IC=6): op = R[6] = 10 >= 4 -> Halt
    let p = Program::new(vec![1, 8, 6, 2, 8, 7, 10, 4, 7], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 3 });
    assert_eq!(state.get(8), 13);
}

#[test]
fn monus_saturates_at_zero() {
    // MONUS R[1], R[2]: R[1]=1, R[2]=2 -> R[1] = 0
    let p = Program::new(vec![2, 1, 2], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 2 });
    assert_eq!(state.get(1), 0);
}

#[test]
fn self_modifying_countdown_program() {
    // Step 1 (IC=0): ADD R[0], R[0] -> R[0] becomes 2, IC=3
    // Step 2 (IC=3): JPOS R[0], 0   -> R[0]=2 > 0, IC=0
    // Step 3 (IC=0): MONUS R[0], R[0] -> R[0] becomes 0, IC=3
    // Step 4 (IC=3): JPOS R[0], 0   -> R[0]=0, IC=6
    // Step 5 (IC=6): HALT
    let p = Program::new(vec![1, 0, 0, 3, 0, 0], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 5 });
    assert_eq!(state.get(0), 0);
    assert_eq!(state.ic, 9);
}

#[test]
fn cycle_detection_catches_infinite_jump() {
    // JPOS R[0], 0 with R[0] = 3 -> infinite loop of period 1
    let p = Program::new(vec![3, 0, 0], 0);
    let (outcome, _) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(
        outcome,
        SimOutcome::Cycle {
            steps: 1,
            cycle_len: 1
        }
    );
}

#[test]
fn doubling_loop_triggers_overflow_without_cycle_detect() {
    // Step 1 (IC=0): ADD R[6], R[6] (R[6] starts at 1, doubles every loop)
    // Step 2 (IC=3): JPOS R[6], 0
    // With cycle detection disabled, u64 overflows after 64 doublings.
    let p = Program::new(vec![1, 6, 6, 3, 6, 0, 1], 0);
    let (outcome, _) = simulate(
        &p,
        &StandardRasp,
        SimConfig {
            max_steps: 10_000,
            detect_cycles: false,
        },
    );
    assert!(matches!(outcome, SimOutcome::Overflow { .. }));
}

#[test]
fn monotone_cycle_decides_growing_loops() {
    // User's example: IC=3 [0, 0, 0, 1, 0, 0, 1, 0, 3, 3, 0, 3]
    // R[0] grows 0 -> 1 -> 3 -> 7 -> 15 -> ... while code R[3..12] is untouched.
    let p = Program::new(vec![0, 0, 0, 1, 0, 0, 1, 0, 3, 3, 0, 3], 3);
    let (outcome, _) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(
        outcome,
        SimOutcome::Cycle {
            steps: 6,
            cycle_len: 3
        }
    );

    // Pure doubling loop is also caught before overflow.
    let p2 = Program::new(vec![1, 6, 6, 3, 6, 0, 1], 0);
    let (outcome2, _) = simulate(&p2, &StandardRasp, SimConfig::default());
    assert!(matches!(
        outcome2,
        SimOutcome::Cycle { cycle_len: 2, .. }
    ));

    // Growing address reading beyond the non-zero tape (blank tail untouched).
    let p3 = Program::new(vec![1, 0, 1, 1, 2, 3, 3], 2);
    let (outcome3, _) = simulate(&p3, &StandardRasp, SimConfig::default());
    assert_eq!(
        outcome3,
        SimOutcome::Cycle {
            steps: 18,
            cycle_len: 3
        }
    );
}

#[test]
fn countdown_with_growing_accumulator_still_halts() {
    // R[9] counts down 5 -> 4 -> 3 -> 2 -> 1 -> 0 while R[10] grows 0 -> 1 -> 2 -> ...
    // IC=0: ADD R[10], R[11]   (R[10] += 1)
    // IC=3: MONUS R[9], R[11]  (R[9] -= 1)
    // IC=6: JPOS R[9], -> 0
    // R[9]=5, R[10]=0, R[11]=1
    let p = Program::new(vec![1, 10, 11, 2, 9, 11, 3, 9, 0, 5, 0, 1], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 16 });
    assert_eq!(state.get(9), 0);
    assert_eq!(state.get(10), 5);
}

#[test]
fn sparse_high_register_access_does_not_oom() {
    // R[0..3] = [1, 10_000_000, 0] -> R[10_000_000] += R[0] (= 1)
    let p = Program::new(vec![1, 10_000_000, 0], 0);
    let (outcome, state) = simulate(&p, &StandardRasp, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 2 });
    assert_eq!(state.get(10_000_000), 1);
}

#[test]
fn domain_enumeration_small_exact_counts() {
    // n=3, k=4 -> 3 * 4^3 = 192 programs
    let domain = Domain::new(3, 4);
    assert_eq!(domain.total_programs(), Some(192));

    let res = enumerate_domain(
        &StandardRasp,
        EnumConfig {
            domain,
            sim: SimConfig {
                max_steps: 1000,
                detect_cycles: true,
            },
            max_holdouts: 10,
        },
    );

    assert_eq!(res.total, 192);
    assert_eq!(
        res.halted + res.cycles + res.step_limit + res.overflows,
        res.total
    );
    assert!(res.champion.is_some());
}

/// Custom ISA demonstrating swappable opcode semantics:
/// 0=HALT, 1=SET_IMM (R[x] = y), 2=JZ (if R[x] == 0 { IC = y }), _=HALT
struct CustomIsa;

impl InstructionSet for CustomIsa {
    fn name(&self) -> &'static str {
        "custom-test"
    }

    fn execute(&self, state: &mut State, op: Value, x: Value, y: Value) -> StepAction {
        match op {
            1 => {
                state.set(x, y);
                StepAction::Continue
            }
            2 => {
                if state.get(x) == 0 {
                    state.ic = y;
                }
                StepAction::Continue
            }
            _ => StepAction::Halt,
        }
    }
}

#[test]
fn custom_instruction_set_works_with_simulator() {
    // Step 1 (IC=0): SET_IMM R[10] = 42, IC=3
    // Step 2 (IC=3): JZ R[10], 0 -> R[10]=42 != 0, IC=6
    // Step 3 (IC=6): HALT
    let p = Program::new(vec![1, 10, 42, 2, 10, 0], 0);
    let (outcome, state) = simulate(&p, &CustomIsa, SimConfig::default());
    assert_eq!(outcome, SimOutcome::Halted { steps: 3 });
    assert_eq!(state.get(10), 42);
}
