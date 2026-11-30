use clap::Parser;

use rasp::{
    InstructionSet, Program, SimConfig, StandardRasp, Value, simulate, simulate_with_trace,
};

/// Simulate a single RASP program.
#[derive(Parser, Debug)]
#[command(name = "sim", about = "Simulate a single RASP program")]
struct Args {
    /// Initial register values (space- or comma-separated, e.g. `1 0 0 3 0 0` or `1,0,0,3,0,0`).
    #[arg(value_name = "REGS")]
    regs: Vec<String>,

    /// Starting instruction counter (IC).
    #[arg(long, default_value_t = 0)]
    ic: Value,

    /// Maximum number of steps to simulate.
    #[arg(short = 's', long, default_value_t = 10_000)]
    max_steps: u64,

    /// Disable Brent's cycle detection.
    #[arg(long)]
    no_cycle_detect: bool,

    /// Print step-by-step execution trace.
    #[arg(short = 'v', long = "verbose", visible_short_alias = 't', visible_alias = "trace")]
    verbose: bool,
}

fn parse_regs(raw: &[String]) -> Result<Vec<Value>, String> {
    let mut regs = Vec::new();
    for token in raw {
        for part in token.split(|c: char| c == ',' || c.is_whitespace() || c == '[' || c == ']') {
            if part.is_empty() {
                continue;
            }
            let val: Value = part
                .parse()
                .map_err(|_| format!("invalid register value: '{part}'"))?;
            regs.push(val);
        }
    }
    Ok(regs)
}

fn main() {
    let args = Args::parse();
    let regs = match parse_regs(&args.regs) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("Error: {e}");
            std::process::exit(1);
        }
    };

    let program = Program::new(regs, args.ic);
    let isa = StandardRasp;
    let config = SimConfig {
        max_steps: args.max_steps,
        detect_cycles: !args.no_cycle_detect,
    };

    println!("Program: {program} (isa={})", isa.name());

    let (outcome, final_state) = if args.verbose {
        simulate_with_trace(&program, &isa, config, |t, state| {
            let disasm = isa.format_instruction(t.op, t.x, t.y);
            println!(
                "  step {:>6} | IC={:<4} | {:<22} => {state}",
                t.step, t.ic_before, disasm
            );
        })
    } else {
        simulate(&program, &isa, config)
    };

    println!("Outcome: {outcome}");
    println!("Final:   {final_state}");
}
