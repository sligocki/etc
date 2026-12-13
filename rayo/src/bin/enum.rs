//! CLI binary for enumerating all first-order arithmetic formulas of a given
//! AST size `n`, running the decider on each, and reporting statistics and
//! the champion (largest uniquely definable `k ∈ N`).

use std::env;
use std::process;
use std::sync::mpsc;
use std::thread;
use std::time::Instant;

use rayo::decider::{decide, DeciderConfig, Decision, NotUniqueReason};
use rayo::enumerate::{enumerate_formulas, EnumConfig};
use rayo::formula::Formula;

struct CliArgs {
    sizes: Vec<usize>,
    enum_config: EnumConfig,
    decider_config: DeciderConfig,
    show_holdouts: usize,
    threads: usize,
}

#[derive(Default)]
struct Stats {
    total: u64,
    unique: u64,
    not_unique_multiple: u64,
    not_unique_unsat: u64,
    not_unique_infinite: u64,
    not_unique_no_free_var: u64,
    not_unique_smt: u64,
    holdouts: u64,
    champion: Option<(u128, Formula)>,
    sample_holdouts: Vec<Formula>,
}

impl Stats {
    fn not_unique_total(&self) -> u64 {
        self.not_unique_multiple
            + self.not_unique_unsat
            + self.not_unique_infinite
            + self.not_unique_no_free_var
            + self.not_unique_smt
    }

    fn record(&mut self, f: Formula, decision: Decision, max_sample_holdouts: usize) {
        self.total += 1;
        match decision {
            Decision::Unique(k) => {
                self.unique += 1;
                let is_better = match &self.champion {
                    None => true,
                    Some((best_k, _)) => k > *best_k,
                };
                if is_better {
                    self.champion = Some((k, f));
                }
            }
            Decision::NotUnique(reason) => match reason {
                NotUniqueReason::MultipleSolutions(_, _) => self.not_unique_multiple += 1,
                NotUniqueReason::Unsatisfiable => self.not_unique_unsat += 1,
                NotUniqueReason::InfinitelyMany => self.not_unique_infinite += 1,
                NotUniqueReason::NoFreeVar => self.not_unique_no_free_var += 1,
                NotUniqueReason::SmtNotUnique => self.not_unique_smt += 1,
            },
            Decision::Holdout => {
                self.holdouts += 1;
                if self.sample_holdouts.len() < max_sample_holdouts {
                    self.sample_holdouts.push(f);
                }
            }
        }
    }

    fn merge(&mut self, other: Stats, max_sample_holdouts: usize) {
        self.total += other.total;
        self.unique += other.unique;
        self.not_unique_multiple += other.not_unique_multiple;
        self.not_unique_unsat += other.not_unique_unsat;
        self.not_unique_infinite += other.not_unique_infinite;
        self.not_unique_no_free_var += other.not_unique_no_free_var;
        self.not_unique_smt += other.not_unique_smt;
        self.holdouts += other.holdouts;
        if let Some((k, f)) = other.champion {
            let is_better = match &self.champion {
                None => true,
                Some((best_k, _)) => k > *best_k,
            };
            if is_better {
                self.champion = Some((k, f));
            }
        }
        for h in other.sample_holdouts {
            if self.sample_holdouts.len() >= max_sample_holdouts {
                break;
            }
            self.sample_holdouts.push(h);
        }
    }
}

fn print_usage() {
    eprintln!(
        "Usage: enum <size> [options]\n\
         \n\
         Arguments:\n\
           <size>                AST size n to enumerate (e.g. 6)\n\
         \n\
         Options:\n\
           --up-to <N>           Enumerate each size from 3 up to N\n\
           --raw                 Disable syntactic symmetry breaking\n\
           --include-closed      Include formulas without free variable x\n\
           --witness-limit <N>   Max k tested in witness search (default: 64)\n\
           --z3                  Enable Z3 SMT solver fallback for holdouts\n\
           --z3-path <PATH>      Path to Z3 binary (default: z3)\n\
           --z3-timeout <ms>     Per-formula Z3 timeout in ms (default: 500)\n\
           --show-holdouts <N>   Print up to N sample holdout formulas (default: 0)\n\
           --threads <N>         Number of worker threads (default: available cores)\n\
           -h, --help            Show this help message"
    );
}

fn parse_args() -> CliArgs {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }

    let mut single_size: Option<usize> = None;
    let mut up_to: Option<usize> = None;
    let mut enum_config = EnumConfig::default();
    let mut decider_config = DeciderConfig::default();
    let mut show_holdouts: usize = 0;
    let mut threads: usize = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                process::exit(0);
            }
            "--up-to" => {
                i += 1;
                up_to = Some(parse_usize(&args, i, "--up-to"));
            }
            "--raw" => {
                enum_config.prune_redundant = false;
            }
            "--include-closed" => {
                enum_config.require_free_var = false;
            }
            "--witness-limit" => {
                i += 1;
                decider_config.witness_limit = parse_u128(&args, i, "--witness-limit");
            }
            "--z3" => {
                decider_config.use_z3 = true;
            }
            "--z3-path" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing value for --z3-path");
                    process::exit(1);
                }
                decider_config.z3_path = args[i].clone();
            }
            "--z3-timeout" => {
                i += 1;
                decider_config.z3_timeout_ms = parse_u64(&args, i, "--z3-timeout");
            }
            "--show-holdouts" => {
                i += 1;
                show_holdouts = parse_usize(&args, i, "--show-holdouts");
            }
            "--threads" => {
                i += 1;
                threads = parse_usize(&args, i, "--threads").max(1);
            }
            other if !other.starts_with('-') => {
                if single_size.is_some() {
                    eprintln!("Unexpected extra argument: {}", other);
                    process::exit(1);
                }
                single_size = Some(other.parse::<usize>().unwrap_or_else(|_| {
                    eprintln!("Invalid size: {}", other);
                    process::exit(1);
                }));
            }
            other => {
                eprintln!("Unknown option: {}", other);
                print_usage();
                process::exit(1);
            }
        }
        i += 1;
    }

    let sizes = match (single_size, up_to) {
        (Some(s), None) => vec![s],
        (None, Some(max_s)) => (3..=max_s).collect(),
        (Some(_), Some(_)) => {
            eprintln!("Specify either <size> or --up-to <N>, not both.");
            process::exit(1);
        }
        (None, None) => {
            eprintln!("Please specify <size> or --up-to <N>.");
            print_usage();
            process::exit(1);
        }
    };

    CliArgs {
        sizes,
        enum_config,
        decider_config,
        show_holdouts,
        threads,
    }
}

fn parse_usize(args: &[String], idx: usize, flag: &str) -> usize {
    args.get(idx)
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| {
            eprintln!("Invalid or missing integer for {}", flag);
            process::exit(1);
        })
}

fn parse_u64(args: &[String], idx: usize, flag: &str) -> u64 {
    args.get(idx)
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or_else(|| {
            eprintln!("Invalid or missing integer for {}", flag);
            process::exit(1);
        })
}

fn parse_u128(args: &[String], idx: usize, flag: &str) -> u128 {
    args.get(idx)
        .and_then(|s| s.parse::<u128>().ok())
        .unwrap_or_else(|| {
            eprintln!("Invalid or missing integer for {}", flag);
            process::exit(1);
        })
}

fn run_size(
    size: usize,
    enum_config: EnumConfig,
    decider_config: &DeciderConfig,
    show_holdouts: usize,
    threads: usize,
) -> Stats {
    if threads <= 1 {
        let mut stats = Stats::default();
        enumerate_formulas(size, enum_config, |f| {
            let decision = decide(&f, decider_config);
            stats.record(f, decision, show_holdouts);
        });
        return stats;
    }

    const BATCH_SIZE: usize = 512;
    let mut total_stats = Stats::default();

    thread::scope(|scope| {
        let mut senders = Vec::with_capacity(threads);
        let mut handles = Vec::with_capacity(threads);

        for _ in 0..threads {
            let (tx, rx) = mpsc::sync_channel::<Vec<Formula>>(4);
            senders.push(tx);
            let handle = scope.spawn(move || {
                let mut local = Stats::default();
                while let Ok(batch) = rx.recv() {
                    for f in batch {
                        let decision = decide(&f, decider_config);
                        local.record(f, decision, show_holdouts);
                    }
                }
                local
            });
            handles.push(handle);
        }

        let mut batch = Vec::with_capacity(BATCH_SIZE);
        let mut next_worker = 0usize;

        enumerate_formulas(size, enum_config, |f| {
            batch.push(f);
            if batch.len() >= BATCH_SIZE {
                let to_send = std::mem::replace(&mut batch, Vec::with_capacity(BATCH_SIZE));
                let _ = senders[next_worker].send(to_send);
                next_worker = (next_worker + 1) % threads;
            }
        });

        if !batch.is_empty() {
            let _ = senders[next_worker].send(batch);
        }

        drop(senders);

        for handle in handles {
            let local = handle.join().expect("worker thread panicked");
            total_stats.merge(local, show_holdouts);
        }
    });

    total_stats
}

fn pct(part: u64, total: u64) -> f64 {
    if total == 0 {
        0.0
    } else {
        (part as f64) * 100.0 / (total as f64)
    }
}

struct SizeRow {
    size: usize,
    total: u64,
    unique: u64,
    not_unique: u64,
    holdouts: u64,
    champion_k: String,
    champion_formula: String,
    elapsed_secs: f64,
}

fn print_summary_table(rows: &[SizeRow]) {
    if rows.is_empty() {
        return;
    }

    let formatted: Vec<[String; 8]> = rows
        .iter()
        .map(|r| {
            [
                r.size.to_string(),
                r.total.to_string(),
                format!("{} ({:.2}%)", r.unique, pct(r.unique, r.total)),
                format!("{} ({:.2}%)", r.not_unique, pct(r.not_unique, r.total)),
                format!("{} ({:.2}%)", r.holdouts, pct(r.holdouts, r.total)),
                r.champion_k.clone(),
                r.champion_formula.clone(),
                format!("{:.3}s", r.elapsed_secs),
            ]
        })
        .collect();

    let headers = [
        "n",
        "Total",
        "Unique",
        "Not Unique",
        "Holdouts",
        "Champion k",
        "Champion Formula",
        "Time",
    ];

    let mut widths = [0usize; 8];
    for (col, h) in headers.iter().enumerate() {
        widths[col] = h.chars().count();
    }
    for row in &formatted {
        for (col, cell) in row.iter().enumerate() {
            widths[col] = widths[col].max(cell.chars().count());
        }
    }

    println!("=== Summary ===");
    println!(
        "| {:>w0$} | {:>w1$} | {:>w2$} | {:>w3$} | {:>w4$} | {:>w5$} | {:<w6$} | {:>w7$} |",
        headers[0],
        headers[1],
        headers[2],
        headers[3],
        headers[4],
        headers[5],
        headers[6],
        headers[7],
        w0 = widths[0],
        w1 = widths[1],
        w2 = widths[2],
        w3 = widths[3],
        w4 = widths[4],
        w5 = widths[5],
        w6 = widths[6],
        w7 = widths[7],
    );
    println!(
        "|-{:-<w0$}-|-{:-<w1$}-|-{:-<w2$}-|-{:-<w3$}-|-{:-<w4$}-|-{:-<w5$}-|-{:-<w6$}-|-{:-<w7$}-|",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        w0 = widths[0],
        w1 = widths[1],
        w2 = widths[2],
        w3 = widths[3],
        w4 = widths[4],
        w5 = widths[5],
        w6 = widths[6],
        w7 = widths[7],
    );
    for row in &formatted {
        println!(
            "| {:>w0$} | {:>w1$} | {:>w2$} | {:>w3$} | {:>w4$} | {:>w5$} | {:<w6$} | {:>w7$} |",
            row[0],
            row[1],
            row[2],
            row[3],
            row[4],
            row[5],
            row[6],
            row[7],
            w0 = widths[0],
            w1 = widths[1],
            w2 = widths[2],
            w3 = widths[3],
            w4 = widths[4],
            w5 = widths[5],
            w6 = widths[6],
            w7 = widths[7],
        );
    }
}

fn main() {
    let cli = parse_args();
    let mut rows = Vec::with_capacity(cli.sizes.len());

    for size in cli.sizes {
        let start = Instant::now();
        let stats = run_size(
            size,
            cli.enum_config,
            &cli.decider_config,
            cli.show_holdouts,
            cli.threads,
        );
        let elapsed = start.elapsed();

        let not_unique = stats.not_unique_total();

        println!("=== Rayo_FOA(n = {}) ===", size);
        println!(
            "Config: pruned={}, require_free_var={}, witness_limit={}, z3={}, threads={}",
            cli.enum_config.prune_redundant,
            cli.enum_config.require_free_var,
            cli.decider_config.witness_limit,
            cli.decider_config.use_z3,
            cli.threads
        );
        println!("Total formulas: {}", stats.total);
        println!(
            "  Unique solution:      {:>10} ({:6.2}%)",
            stats.unique,
            pct(stats.unique, stats.total)
        );
        println!(
            "  Not unique (proven):  {:>10} ({:6.2}%)",
            not_unique,
            pct(not_unique, stats.total)
        );
        if not_unique > 0 {
            println!("    - Multiple solutions: {:>8}", stats.not_unique_multiple);
            println!("    - Unsatisfiable:      {:>8}", stats.not_unique_unsat);
            println!("    - Infinitely many:    {:>8}", stats.not_unique_infinite);
            if stats.not_unique_no_free_var > 0 {
                println!(
                    "    - No free variable:   {:>8}",
                    stats.not_unique_no_free_var
                );
            }
            if stats.not_unique_smt > 0 {
                println!("    - SMT not unique:     {:>8}", stats.not_unique_smt);
            }
        }
        println!(
            "  Holdouts (unknown):   {:>10} ({:6.2}%)",
            stats.holdouts,
            pct(stats.holdouts, stats.total)
        );

        let (champion_k, champion_formula) = match &stats.champion {
            Some((k, formula)) => {
                let f_str = formula.to_string();
                println!("Champion (max unique k): {}", k);
                println!("  Formula: {}", f_str);
                (k.to_string(), f_str)
            }
            None => {
                println!("Champion (max unique k): none found");
                ("-".to_string(), "-".to_string())
            }
        };

        if !stats.sample_holdouts.is_empty() {
            println!("Sample holdouts ({}):", stats.sample_holdouts.len());
            for h in &stats.sample_holdouts {
                println!("  {}", h);
            }
        }

        println!("Elapsed: {:.3}s\n", elapsed.as_secs_f64());

        rows.push(SizeRow {
            size,
            total: stats.total,
            unique: stats.unique,
            not_unique,
            holdouts: stats.holdouts,
            champion_k,
            champion_formula,
            elapsed_secs: elapsed.as_secs_f64(),
        });
    }

    print_summary_table(&rows);
}
