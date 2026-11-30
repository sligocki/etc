use clap::Parser;

use rasp::{
    InstructionSet, Program, SimConfig, StandardRasp, Value, simulate, simulate_with_trace,
};

/// Simulate a single RASP program.
#[derive(Parser, Debug)]
#[command(name = "sim", about = "Simulate a single RASP program")]
struct Args {
    /// Program registers and optional `IC=<n>` prefix
    /// (e.g. `"IC=0 [1, 1, 0, 1, 1, 1, 3]"`, `1 0 0 3 0 0`, or `1,0,0,3,0,0`).
    #[arg(value_name = "PROGRAM")]
    regs: Vec<String>,

    /// Starting instruction counter (IC). Overrides any `IC=<n>` in the input.
    #[arg(long)]
    ic: Option<Value>,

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

fn parse_input(raw: &[String]) -> Result<(Option<Value>, Vec<Value>), String> {
    let mut parsed_ic = None;
    let mut regs = Vec::new();
    for token in raw {
        for part in token.split(|c: char| c == ',' || c.is_whitespace() || c == '[' || c == ']') {
            if part.is_empty() {
                continue;
            }
            if let Some(ic_str) = part
                .strip_prefix("IC=")
                .or_else(|| part.strip_prefix("ic="))
            {
                let ic_val: Value = ic_str
                    .parse()
                    .map_err(|_| format!("invalid IC value: '{part}'"))?;
                parsed_ic = Some(ic_val);
                continue;
            }
            let val: Value = part
                .parse()
                .map_err(|_| format!("invalid register value: '{part}'"))?;
            regs.push(val);
        }
    }
    Ok((parsed_ic, regs))
}

fn main() {
    let args = Args::parse();
    let (parsed_ic, regs) = match parse_input(&args.regs) {
        Ok(res) => res,
        Err(e) => {
            eprintln!("Error: {e}");
            std::process::exit(1);
        }
    };

    let start_ic = args.ic.or(parsed_ic).unwrap_or(0);
    let program = Program::new(regs, start_ic);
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
