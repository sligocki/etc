use clap::Parser;

use rasp::{Domain, EnumConfig, InstructionSet, SimConfig, StandardRasp, Value, enumerate_domain};

/// Enumerate all RASP programs in a domain (n, k) to find the Busy Beaver champion.
#[derive(Parser, Debug)]
#[command(
    name = "enum",
    about = "Enumerate RASP programs of length n and alphabet size k"
)]
struct Args {
    /// Program length n (number of initialized prefix registers; start IC ranges over 0..n).
    #[arg(short = 'n', long = "length")]
    length: usize,

    /// Number of initial register values k (each initial value is in 0..k).
    #[arg(short = 'k', long = "values")]
    num_values: Option<Value>,

    /// Maximum number of steps to simulate per program.
    #[arg(short = 's', long, default_value_t = 10_000)]
    max_steps: u64,

    /// Disable Brent's cycle detection.
    #[arg(long)]
    no_cycle_detect: bool,

    /// Maximum number of holdout (StepLimit/Overflow) programs to display.
    #[arg(long, default_value_t = 10)]
    holdouts: usize,
}

fn main() {
    let args = Args::parse();
    let isa = StandardRasp;
    let k = args.num_values.unwrap_or_else(|| isa.default_num_values());
    let domain = Domain::new(args.length, k);

    let Some(total) = domain.total_programs() else {
        eprintln!(
            "Error: domain (n={}, k={}) exceeds u64 program count",
            domain.length, domain.num_values
        );
        std::process::exit(1);
    };

    println!(
        "Enumerating RASP domain (n={}, k={}, isa={}): {} total programs (max_steps={}, cycle_detect={})",
        domain.length,
        domain.num_values,
        isa.name(),
        total,
        args.max_steps,
        !args.no_cycle_detect,
    );

    let config = EnumConfig {
        domain,
        sim: SimConfig {
            max_steps: args.max_steps,
            detect_cycles: !args.no_cycle_detect,
        },
        max_holdouts: args.holdouts,
    };

    let res = enumerate_domain(&isa, config);
    let secs = res.elapsed.as_secs_f64();
    let rate = if secs > 0.0 {
        (res.total as f64) / secs
    } else {
        0.0
    };

    println!();
    println!("Results ({:.3}s, {:.0} programs/sec):", secs, rate);
    println!("  Total:      {}", res.total);
    println!("  Halted:     {}", res.halted);
    println!("  Cycles:     {}", res.cycles);
    println!("  StepLimit:  {}", res.step_limit);
    println!("  Overflows:  {}", res.overflows);

    match &res.champion {
        Some((prog, steps)) => {
            println!();
            println!(
                "Champion: {steps} steps ({} tying program{})",
                res.champion_ties,
                if res.champion_ties == 1 { "" } else { "s" }
            );
            println!("  {prog}");
        }
        None => {
            println!();
            println!("Champion: none (no halting programs found)");
        }
    }

    if !res.holdouts.is_empty() {
        println!();
        println!(
            "Holdouts (showing {} of {}):",
            res.holdouts.len(),
            res.step_limit + res.overflows
        );
        for (prog, outcome) in &res.holdouts {
            println!("  {prog} -> {outcome}");
        }
    }
}
