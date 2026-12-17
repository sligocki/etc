//! CLI binary for enumerating all first-order arithmetic formulas of a given
//! AST size `n`, running the decider on each, and reporting statistics and
//! the champion (largest uniquely definable `k ∈ N`).

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::process;
use std::thread;
use std::time::Instant;

use num_bigint::BigUint;

use rayo::decider::{
    decide, decide_external, print_profile_table, record_sage_profile, DeciderConfig, Decision,
    NotUniqueReason,
};
use rayo::enumerate::{enumerate_formulas, par_fold_formulas, EnumConfig, EnumMode};
use rayo::formula::Formula;
use rayo::sage_solver::{decide_batch_with_sage, extract_sage_candidate, SageCandidate};

struct CliArgs {
    sizes: Vec<usize>,
    enum_config: EnumConfig,
    decider_config: DeciderConfig,
    show_holdouts: usize,
    write_holdouts: Option<String>,
    pretty: bool,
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
    /// Holdouts where no satisfying witness was found.
    holdouts_no_witness: u64,
    /// Holdouts where a single witness `k` was found, counted by `k`.
    /// Partitioned into Dominated (`k < champ`) vs Potential Champions (`k >= champ`)
    /// once the size's champion is known.
    witness_counts: BTreeMap<BigUint, u64>,
    champion: Option<(BigUint, Formula)>,
    max_witness_holdout: Option<(BigUint, Formula)>,
    sample_holdouts: Vec<Formula>,
    sample_witness_holdouts: BTreeMap<BigUint, Vec<Formula>>,
    deferred_sage: Vec<(Formula, SageCandidate)>,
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
            Decision::HoldoutWithWitness(k) => {
                *self.witness_counts.entry(k.clone()).or_insert(0) += 1;
                let is_better = match &self.max_witness_holdout {
                    None => true,
                    Some((best_k, _)) => k > *best_k,
                };
                if is_better {
                    self.max_witness_holdout = Some((k.clone(), f.clone()));
                }
                if max_sample_holdouts > 0 {
                    let bucket = self.sample_witness_holdouts.entry(k).or_default();
                    if bucket.len() < max_sample_holdouts {
                        bucket.push(f);
                    }
                }
            }
            Decision::Holdout => {
                self.holdouts_no_witness += 1;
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
        self.holdouts_no_witness += other.holdouts_no_witness;
        for (k, count) in other.witness_counts {
            *self.witness_counts.entry(k).or_insert(0) += count;
        }
        if let Some((k, f)) = other.champion {
            let is_better = match &self.champion {
                None => true,
                Some((best_k, _)) => k > *best_k,
            };
            if is_better {
                self.champion = Some((k, f));
            }
        }
        if let Some((k, f)) = other.max_witness_holdout {
            let is_better = match &self.max_witness_holdout {
                None => true,
                Some((best_k, _)) => k > *best_k,
            };
            if is_better {
                self.max_witness_holdout = Some((k, f));
            }
        }
        for h in other.sample_holdouts {
            if self.sample_holdouts.len() >= max_sample_holdouts {
                break;
            }
            self.sample_holdouts.push(h);
        }
        if max_sample_holdouts > 0 {
            for (k, list) in other.sample_witness_holdouts {
                let bucket = self.sample_witness_holdouts.entry(k).or_default();
                for f in list {
                    if bucket.len() >= max_sample_holdouts {
                        break;
                    }
                    bucket.push(f);
                }
            }
        }
        self.deferred_sage.extend(other.deferred_sage);
    }

    /// Partition single-witness holdouts into `(dominated, potential_champions)`
    /// relative to the proven champion `champ_k`.
    fn split_witness_holdouts(&self) -> (u64, u64) {
        let mut dominated = 0u64;
        let mut potential = 0u64;
        let champ_k = self.champion.as_ref().map(|(k, _)| k);
        for (k, &count) in &self.witness_counts {
            match champ_k {
                Some(c) if k < c => dominated += count,
                _ => potential += count,
            }
        }
        (dominated, potential)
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
           --poly2               Restrict search to ∃y1. P(x, y1) = Q(x, y1)\n\
           --poly2-lin-x         Restrict search to ∃y1. P(x, y1) = Q(x, y1) linear in x\n\
           --raw                 Disable syntactic symmetry breaking\n\
           --include-closed      Include formulas without free variable x\n\
           --witness-limit <N>   Max k tested in witness search (default: 4)\n\
           --z3                  Enable Z3 SMT solver fallback for holdouts\n\
           --z3-path <PATH>      Path to Z3 binary (default: z3)\n\
           --z3-timeout <ms>     Per-formula Z3 timeout in ms (default: 500)\n\
           --vampire             Enable Vampire theorem prover fallback for holdouts\n\
           --vampire-path <PATH> Path to Vampire binary (default: vampire)\n\
           --vampire-timeout <m> Per-formula Vampire timeout in ms (default: 500)\n\
           --sage                Enable batched SageMath elliptic-curve solver for holdouts\n\
           --sage-path <PATH>    Path to SageMath binary (default: sage)\n\
           --show-holdouts <N>   Print up to N sample holdout formulas (default: 0)\n\
           --write-holdouts <P>  Write all holdout formulas (one per line) to file P\n\
           --pretty              Format formulas in compact math notation (y^k, y + k)\n\
           --threads <N>         Number of worker threads (default: available cores)\n\
           --profile             Print per-stage decider call/solve/CPU breakdown\n\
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
    let mut write_holdouts: Option<String> = None;
    let mut pretty = false;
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
            "--poly2" => {
                enum_config.mode = EnumMode::Poly2;
            }
            "--poly2-lin-x" => {
                enum_config.mode = EnumMode::Poly2LinX;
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
            "--vampire" => {
                decider_config.use_vampire = true;
            }
            "--vampire-path" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing value for --vampire-path");
                    process::exit(1);
                }
                decider_config.vampire_path = args[i].clone();
            }
            "--vampire-timeout" => {
                i += 1;
                decider_config.vampire_timeout_ms = parse_u64(&args, i, "--vampire-timeout");
            }
            "--sage" => {
                decider_config.use_sage = true;
            }
            "--sage-path" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing value for --sage-path");
                    process::exit(1);
                }
                decider_config.sage_path = args[i].clone();
            }
            "--show-holdouts" => {
                i += 1;
                show_holdouts = parse_usize(&args, i, "--show-holdouts");
            }
            "--write-holdouts" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing value for --write-holdouts");
                    process::exit(1);
                }
                write_holdouts = Some(args[i].clone());
            }
            "--pretty" => {
                pretty = true;
            }
            "--profile" => {
                decider_config.profile = true;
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
        write_holdouts,
        pretty,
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

fn decide_and_record_or_defer(
    stats: &mut Stats,
    f: Formula,
    decider_config: &DeciderConfig,
    rust_only_config: &DeciderConfig,
    show_holdouts: usize,
) {
    if decider_config.use_sage {
        if let Some(cand) = extract_sage_candidate(&f) {
            let decision = decide(&f, rust_only_config);
            if matches!(decision, Decision::Holdout) {
                stats.deferred_sage.push((f, cand));
                return;
            }
            if matches!(decision, Decision::HoldoutWithWitness(_))
                && (decider_config.use_z3 || decider_config.use_vampire)
            {
                let w = match decision {
                    Decision::HoldoutWithWitness(k) => Some(k),
                    _ => None,
                };
                let ext = decide_external(&f, w, decider_config);
                stats.record(f, ext, show_holdouts);
                return;
            }
            stats.record(f, decision, show_holdouts);
            return;
        }
    }
    let decision = decide(&f, decider_config);
    stats.record(f, decision, show_holdouts);
}

fn run_size(
    size: usize,
    enum_config: EnumConfig,
    decider_config: &DeciderConfig,
    show_holdouts: usize,
    threads: usize,
) -> Stats {
    let mut rust_only_config = decider_config.clone();
    rust_only_config.use_z3 = false;
    rust_only_config.use_vampire = false;

    let pool = if threads > 1 {
        Some(
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .expect("failed to build rayon thread pool"),
        )
    } else {
        None
    };

    let mut stats = if let Some(ref pool) = pool {
        pool.install(|| {
            par_fold_formulas(
                size,
                enum_config,
                Stats::default,
                |stats, f| {
                    decide_and_record_or_defer(
                        stats,
                        f,
                        decider_config,
                        &rust_only_config,
                        show_holdouts,
                    );
                },
                |mut a, b| {
                    a.merge(b, show_holdouts);
                    a
                },
            )
        })
    } else {
        let mut stats = Stats::default();
        enumerate_formulas(size, enum_config, |f| {
            decide_and_record_or_defer(
                &mut stats,
                f,
                decider_config,
                &rust_only_config,
                show_holdouts,
            );
        });
        stats
    };

    if decider_config.use_sage && !stats.deferred_sage.is_empty() {
        let deferred = std::mem::take(&mut stats.deferred_sage);
        let cands: Vec<SageCandidate> = deferred.iter().map(|(_, c)| c.clone()).collect();
        let sage_start = Instant::now();
        let results = decide_batch_with_sage(&cands, &decider_config.sage_path);
        let sage_elapsed = sage_start.elapsed();
        let mut sage_decided = 0u64;
        let mut post_sage_external: Vec<Formula> = Vec::new();
        for ((f, _), maybe_dec) in deferred.into_iter().zip(results) {
            match maybe_dec {
                Some(dec) if matches!(dec, Decision::Unique(_) | Decision::NotUnique(_)) => {
                    sage_decided += 1;
                    stats.record(f, dec, show_holdouts);
                }
                Some(dec) => stats.record(f, dec, show_holdouts),
                None => {
                    if decider_config.use_z3 || decider_config.use_vampire {
                        post_sage_external.push(f);
                    } else {
                        stats.record(f, Decision::Holdout, show_holdouts);
                    }
                }
            }
        }
        if decider_config.profile {
            record_sage_profile(cands.len() as u64, sage_decided, sage_elapsed);
        }

        if !post_sage_external.is_empty() {
            let ext_decisions: Vec<(Formula, Decision)> = if let Some(ref pool) = pool {
                use rayon::prelude::*;
                pool.install(|| {
                    post_sage_external
                        .into_par_iter()
                        .map(|f| {
                            let d = decide_external(&f, None, decider_config);
                            (f, d)
                        })
                        .collect()
                })
            } else {
                post_sage_external
                    .into_iter()
                    .map(|f| {
                        let d = decide_external(&f, None, decider_config);
                        (f, d)
                    })
                    .collect()
            };
            for (f, dec) in ext_decisions {
                stats.record(f, dec, show_holdouts);
            }
        }
    }

    stats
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
    dominated: u64,
    potential: u64,
    holdouts: u64,
    champion_k: String,
    champion_formula: String,
    max_potential_k: String,
    elapsed_secs: f64,
}

fn print_summary_table(rows: &[SizeRow]) {
    if rows.is_empty() {
        return;
    }

    let formatted: Vec<[String; 11]> = rows
        .iter()
        .map(|r| {
            [
                r.size.to_string(),
                r.total.to_string(),
                format!("{} ({:.2}%)", r.unique, pct(r.unique, r.total)),
                format!("{} ({:.2}%)", r.not_unique, pct(r.not_unique, r.total)),
                format!("{} ({:.2}%)", r.dominated, pct(r.dominated, r.total)),
                format!("{} ({:.2}%)", r.potential, pct(r.potential, r.total)),
                format!("{} ({:.2}%)", r.holdouts, pct(r.holdouts, r.total)),
                r.champion_k.clone(),
                r.champion_formula.clone(),
                r.max_potential_k.clone(),
                format!("{:.3}s", r.elapsed_secs),
            ]
        })
        .collect();

    let headers = [
        "n",
        "Total",
        "Unique",
        "Not Unique",
        "Dominated",
        "Potential",
        "Holdouts",
        "Champ k",
        "Champion Formula",
        "Max Pot.",
        "Time",
    ];

    let mut widths = [0usize; 11];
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
        "| {:>w0$} | {:>w1$} | {:>w2$} | {:>w3$} | {:>w4$} | {:>w5$} | {:>w6$} | {:>w7$} | {:<w8$} | {:>w9$} | {:>w10$} |",
        headers[0],
        headers[1],
        headers[2],
        headers[3],
        headers[4],
        headers[5],
        headers[6],
        headers[7],
        headers[8],
        headers[9],
        headers[10],
        w0 = widths[0],
        w1 = widths[1],
        w2 = widths[2],
        w3 = widths[3],
        w4 = widths[4],
        w5 = widths[5],
        w6 = widths[6],
        w7 = widths[7],
        w8 = widths[8],
        w9 = widths[9],
        w10 = widths[10],
    );
    println!(
        "|-{:-<w0$}-|-{:-<w1$}-|-{:-<w2$}-|-{:-<w3$}-|-{:-<w4$}-|-{:-<w5$}-|-{:-<w6$}-|-{:-<w7$}-|-{:-<w8$}-|-{:-<w9$}-|-{:-<w10$}-|",
        "",
        "",
        "",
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
        w8 = widths[8],
        w9 = widths[9],
        w10 = widths[10],
    );
    for row in &formatted {
        println!(
            "| {:>w0$} | {:>w1$} | {:>w2$} | {:>w3$} | {:>w4$} | {:>w5$} | {:>w6$} | {:>w7$} | {:<w8$} | {:>w9$} | {:>w10$} |",
            row[0],
            row[1],
            row[2],
            row[3],
            row[4],
            row[5],
            row[6],
            row[7],
            row[8],
            row[9],
            row[10],
            w0 = widths[0],
            w1 = widths[1],
            w2 = widths[2],
            w3 = widths[3],
            w4 = widths[4],
            w5 = widths[5],
            w6 = widths[6],
            w7 = widths[7],
            w8 = widths[8],
            w9 = widths[9],
            w10 = widths[10],
        );
    }
}

fn fmt_formula(f: &Formula, pretty: bool) -> String {
    if pretty {
        f.pretty()
    } else {
        f.to_string()
    }
}

fn main() {
    let cli = parse_args();
    let mut rows = Vec::with_capacity(cli.sizes.len());

    let mut holdouts_writer = cli.write_holdouts.as_ref().map(|path| {
        let file = File::create(path).unwrap_or_else(|e| {
            eprintln!("Failed to create holdouts file {}: {}", path, e);
            process::exit(1);
        });
        BufWriter::new(file)
    });
    let mut total_written = 0usize;

    for size in cli.sizes {
        let start = Instant::now();
        let collect_limit = if holdouts_writer.is_some() {
            usize::MAX
        } else {
            cli.show_holdouts
        };
        let stats = run_size(
            size,
            cli.enum_config,
            &cli.decider_config,
            collect_limit,
            cli.threads,
        );
        let elapsed = start.elapsed();

        if let Some(ref mut w) = holdouts_writer {
            if !stats.sample_holdouts.is_empty() {
                writeln!(w, "# size = {}", size).expect("failed to write header");
                for h in &stats.sample_holdouts {
                    writeln!(w, "{}", h).expect("failed to write holdout");
                }
                w.flush().expect("failed to flush holdouts file");
                total_written += stats.sample_holdouts.len();
            }
        }

        let not_unique = stats.not_unique_total();
        let (dominated, potential) = stats.split_witness_holdouts();
        let holdouts = stats.holdouts_no_witness;

        println!("=== Rayo_FOA(n = {}) ===", size);
        println!(
            "Config: mode={}, pruned={}, require_free_var={}, witness_limit={}, z3={}, vampire={}, sage={}, threads={}",
            cli.enum_config.mode.as_str(),
            cli.enum_config.prune_redundant,
            cli.enum_config.require_free_var,
            cli.decider_config.witness_limit,
            cli.decider_config.use_z3,
            cli.decider_config.use_vampire,
            cli.decider_config.use_sage,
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
            "  Dominated (k < champ):{:>10} ({:6.2}%)",
            dominated,
            pct(dominated, stats.total)
        );
        println!(
            "  Potential champions:  {:>10} ({:6.2}%)",
            potential,
            pct(potential, stats.total)
        );
        println!(
            "  Holdouts (no witness):{:>10} ({:6.2}%)",
            holdouts,
            pct(holdouts, stats.total)
        );

        let (champion_k, champion_formula) = match &stats.champion {
            Some((k, formula)) => {
                let f_str = fmt_formula(formula, cli.pretty);
                println!("Champion (max unique k): {}", k);
                println!("  Formula: {}", f_str);
                (k.to_string(), f_str)
            }
            None => {
                println!("Champion (max unique k): none found");
                ("-".to_string(), "-".to_string())
            }
        };

        let max_potential_k = if potential > 0 {
            if let Some((k, formula)) = &stats.max_witness_holdout {
                println!("Max potential champion (unproven unique): {}", k);
                println!("  Formula: {}", fmt_formula(formula, cli.pretty));
                k.to_string()
            } else {
                "-".to_string()
            }
        } else {
            "-".to_string()
        };

        if cli.show_holdouts > 0 && potential > 0 {
            let champ_val = stats.champion.as_ref().map(|(k, _)| k);
            let mut shown = 0usize;
            for (k, list) in stats.sample_witness_holdouts.iter().rev() {
                if let Some(c) = champ_val {
                    if k < c {
                        break;
                    }
                }
                for f in list {
                    if shown == 0 {
                        println!("Sample potential champions:");
                    }
                    println!("  [k={}] {}", k, fmt_formula(f, cli.pretty));
                    shown += 1;
                    if shown >= cli.show_holdouts {
                        break;
                    }
                }
                if shown >= cli.show_holdouts {
                    break;
                }
            }
        }

        if cli.show_holdouts > 0 && !stats.sample_holdouts.is_empty() {
            let n = cli.show_holdouts.min(stats.sample_holdouts.len());
            println!("Sample holdouts (no witness, {}):", n);
            for h in stats.sample_holdouts.iter().take(n) {
                println!("  {}", fmt_formula(h, cli.pretty));
            }
        }

        println!("Elapsed: {:.3}s\n", elapsed.as_secs_f64());

        rows.push(SizeRow {
            size,
            total: stats.total,
            unique: stats.unique,
            not_unique,
            dominated,
            potential,
            holdouts,
            champion_k,
            champion_formula,
            max_potential_k,
            elapsed_secs: elapsed.as_secs_f64(),
        });
    }

    print_summary_table(&rows);
    if cli.decider_config.profile {
        print_profile_table();
    }
    if let Some(ref path) = cli.write_holdouts {
        eprintln!("Wrote {} total holdouts to {}", total_written, path);
    }
}
