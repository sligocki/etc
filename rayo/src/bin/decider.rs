//! CLI binary for running deciders on a file of holdout formulas (one per line).
//!
//! Enables fast iteration on decider logic (e.g. `--sage`, `--z3`, or pure-Rust
//! rules) without re-running full enumeration.

use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::process;
use std::thread;
use std::time::Instant;

use num_bigint::BigUint;
use rayon::prelude::*;

use rayo::decider::{
    decide, decide_external, print_profile_table, record_sage_profile, DeciderConfig, Decision,
    MayoEvidence, NotUniqueReason,
};
use rayo::formula::Formula;
use rayo::sage_solver::{decide_batch_with_sage, extract_sage_candidate, SageCandidate};
use rayo::vampire_solver::{vampire_stats, HIST_LABELS};

fn print_usage() {
    eprintln!(
        "Usage: decider <input-file> [options]\n\
         \n\
         Arguments:\n\
         <input-file>          File with one formula per line (from `enum --write-holdouts`)\n\
         \n\
         Options:\n\
         --z3                  Enable Z3 SMT solver fallback\n\
         --z3-path <PATH>      Path to Z3 binary (default: z3)\n\
         --z3-timeout <ms>     Per-formula Z3 timeout in ms (default: 500)\n\
         --vampire             Enable Vampire theorem prover fallback\n\
         --vampire-path <PATH> Path to Vampire binary (default: vampire)\n\
         --vampire-timeout <m> Per-formula Vampire timeout in ms (default: 500)\n\
         --sage                Enable batched SageMath solver\n\
         --sage-path <PATH>    Path to SageMath binary (default: sage)\n\
         --witness-limit <N>   Max k tested in witness search (default: 64)\n\
         --show-holdouts <N>   Print up to N remaining holdouts (default: 0)\n\
         --rayo-holdouts <P>   Write remaining Rayo holdouts (one per line) to file P\n\
         --mayo-holdouts <P>   Write remaining Mayo holdouts (one per line) to file P\n\
         --threads <N>         Number of worker threads (default: available cores)\n\
         --profile             Print per-stage decider call/solve/CPU breakdown\n\
         -h, --help            Show this help message"
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }

    let mut input_path: Option<String> = None;
    let mut config = DeciderConfig {
        witness_limit: 64,
        ..DeciderConfig::default()
    };
    let mut show_holdouts: usize = 0;
    let mut rayo_holdouts: Option<String> = None;
    let mut mayo_holdouts: Option<String> = None;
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
            "--z3" => config.use_z3 = true,
            "--z3-path" => {
                i += 1;
                config.z3_path = args.get(i).cloned().unwrap_or_else(|| process::exit(1));
            }
            "--z3-timeout" => {
                i += 1;
                config.z3_timeout_ms = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or_else(|| process::exit(1));
            }
            "--vampire" => config.use_vampire = true,
            "--vampire-path" => {
                i += 1;
                config.vampire_path = args.get(i).cloned().unwrap_or_else(|| process::exit(1));
            }
            "--vampire-timeout" => {
                i += 1;
                config.vampire_timeout_ms = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or_else(|| process::exit(1));
            }
            "--sage" => config.use_sage = true,
            "--sage-path" => {
                i += 1;
                config.sage_path = args.get(i).cloned().unwrap_or_else(|| process::exit(1));
            }
            "--witness-limit" => {
                i += 1;
                config.witness_limit = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or_else(|| process::exit(1));
            }
            "--show-holdouts" => {
                i += 1;
                show_holdouts = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or_else(|| process::exit(1));
            }
            "--rayo-holdouts" | "--write-holdouts" => {
                i += 1;
                rayo_holdouts = Some(args.get(i).cloned().unwrap_or_else(|| process::exit(1)));
            }
            "--mayo-holdouts" => {
                i += 1;
                mayo_holdouts = Some(args.get(i).cloned().unwrap_or_else(|| process::exit(1)));
            }
            "--threads" => {
                i += 1;
                threads = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or_else(|| process::exit(1));
            }
            "--profile" => config.profile = true,
            arg if arg.starts_with('-') => {
                eprintln!("Unknown option: {}", arg);
                process::exit(1);
            }
            arg => {
                if input_path.is_some() {
                    eprintln!("Unexpected extra argument: {}", arg);
                    process::exit(1);
                }
                input_path = Some(arg.to_string());
            }
        }
        i += 1;
    }

    let path = input_path.unwrap_or_else(|| {
        eprintln!("Missing <input-file>.");
        print_usage();
        process::exit(1);
    });

    let start = Instant::now();
    let file = File::open(&path).unwrap_or_else(|e| {
        eprintln!("Failed to open {}: {}", path, e);
        process::exit(1);
    });

    let mut formulas = Vec::new();
    let mut parse_errors = 0usize;
    for (lineno, line) in BufReader::new(file).lines().enumerate() {
        let line = line.expect("failed to read line");
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') {
            continue;
        }
        match Formula::parse(s) {
            Ok(f) => formulas.push(f),
            Err(e) => {
                eprintln!("Parse error on line {}: {} ({})", lineno + 1, s, e);
                parse_errors += 1;
            }
        }
    }

    if parse_errors > 0 {
        eprintln!("Warning: {} lines failed to parse.", parse_errors);
    }

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .expect("failed to build rayon thread pool");

    // Phase 1: Pure-Rust stages (skip Z3/Vampire if Sage is enabled so Sage runs first)
    let mut phase1_cfg = config.clone();
    if config.use_sage {
        phase1_cfg.use_z3 = false;
        phase1_cfg.use_vampire = false;
    }

    let mut decisions: Vec<(Formula, Decision)> = pool.install(|| {
        formulas
            .into_par_iter()
            .map(|f| {
                let d = decide(&f, &phase1_cfg);
                (f, d)
            })
            .collect()
    });

    // Phase 2: Batched SageMath (runs before Z3/Vampire)
    if config.use_sage {
        let mut sage_indices = Vec::new();
        let mut sage_cands: Vec<SageCandidate> = Vec::new();
        for (idx, (f, d)) in decisions.iter().enumerate() {
            if matches!(d, Decision::Holdout) {
                if let Some(c) = extract_sage_candidate(f) {
                    sage_indices.push(idx);
                    sage_cands.push(c);
                }
            }
        }
        if !sage_cands.is_empty() {
            let sage_start = Instant::now();
            let results = decide_batch_with_sage(&sage_cands, &config.sage_path);
            let sage_elapsed = sage_start.elapsed();
            let mut sage_decided = 0u64;
            for (idx, maybe_dec) in sage_indices.into_iter().zip(results) {
                if let Some(dec) = maybe_dec {
                    if matches!(dec, Decision::Unique(_) | Decision::NotUnique(_)) {
                        sage_decided += 1;
                    }
                    decisions[idx].1 = dec;
                }
            }
            if config.profile {
                record_sage_profile(sage_cands.len() as u64, sage_decided, sage_elapsed);
            }
        }

        // Phase 3: Z3 / Vampire on formulas still unresolved after Sage
        if config.use_z3 || config.use_vampire {
            let unresolved: Vec<(usize, Formula, Option<BigUint>)> = decisions
                .iter()
                .enumerate()
                .filter_map(|(idx, (f, d))| match d {
                    Decision::Holdout => Some((idx, f.clone(), None)),
                    Decision::HoldoutWithWitness(k) => Some((idx, f.clone(), Some(k.clone()))),
                    _ => None,
                })
                .collect();
            let ext_results: Vec<(usize, Decision)> = pool.install(|| {
                unresolved
                    .into_par_iter()
                    .map(|(idx, f, w)| (idx, decide_external(&f, w, &config)))
                    .collect()
            });
            for (idx, dec) in ext_results {
                decisions[idx].1 = dec;
            }
        }
    }

    let mut unique = 0u64;
    let mut multiple = 0u64;
    let mut unsat = 0u64;
    let mut infinite = 0u64;
    let mut no_free = 0u64;
    let mut smt_nu = 0u64;
    let mut pruned_nu = 0u64;
    let mut witness_holdouts = 0u64;
    let mut remaining_holdouts: Vec<Formula> = Vec::new();
    let mut max_unique: Option<(BigUint, Formula)> = None;
    let mut mayo_eliminated = 0u64;
    let mut mayo_exact = 0u64;
    let mut mayo_upper = 0u64;
    let mut mayo_remaining_holdouts: Vec<Formula> = Vec::new();
    let mut max_mayo_exact: Option<(BigUint, Formula)> = None;

    let total = decisions.len() as u64;
    for (f, d) in decisions {
        match d.mayo_evidence() {
            MayoEvidence::Eliminated => mayo_eliminated += 1,
            MayoEvidence::ExactMin(k) => {
                mayo_exact += 1;
                if max_mayo_exact.as_ref().map_or(true, |(best, _)| k > *best) {
                    max_mayo_exact = Some((k, f.clone()));
                }
            }
            MayoEvidence::UpperBound(_) => mayo_upper += 1,
            MayoEvidence::Unknown => mayo_remaining_holdouts.push(f.clone()),
        }
        match d {
            Decision::Unique(k) => {
                unique += 1;
                if max_unique.as_ref().map_or(true, |(best, _)| k > *best) {
                    max_unique = Some((k, f));
                }
            }
            Decision::NotUnique(r) => match r {
                NotUniqueReason::MultipleSolutions(_, _, _) => multiple += 1,
                NotUniqueReason::Unsatisfiable => unsat += 1,
                NotUniqueReason::InfinitelyMany(_) => infinite += 1,
                NotUniqueReason::NoFreeVar => no_free += 1,
                NotUniqueReason::SmtNotUnique(_) => smt_nu += 1,
                NotUniqueReason::PrunedXNumeral => pruned_nu += 1,
            },
            Decision::HoldoutWithWitness(_) => witness_holdouts += 1,
            Decision::Holdout => remaining_holdouts.push(f),
        }
    }

    let elapsed = start.elapsed();
    let resolved = total - (remaining_holdouts.len() as u64) - witness_holdouts;
    let pct = |n: u64| if total == 0 { 0.0 } else { (n as f64) * 100.0 / (total as f64) };

    println!("=== Decider on {} ===", path);
    println!(
        "Config: witness_limit={}, z3={}, vampire={}, sage={}, threads={}",
        config.witness_limit, config.use_z3, config.use_vampire, config.use_sage, threads
    );
    println!("Input formulas:        {:>8}", total);
    println!("  Resolved:            {:>8} ({:6.2}%)", resolved, pct(resolved));
    println!("    - Unique:          {:>8}", unique);
    println!("    - Unsatisfiable:   {:>8}", unsat);
    println!("    - Multiple sols:   {:>8}", multiple);
    println!("    - Infinitely many: {:>8}", infinite);
    if no_free > 0 {
        println!("    - No free var:     {:>8}", no_free);
    }
    if smt_nu > 0 {
        println!("    - SMT not unique:  {:>8}", smt_nu);
    }
    if pruned_nu > 0 {
        println!("    - Pruned x = S*0:  {:>8}", pruned_nu);
    }
    if witness_holdouts > 0 {
        println!("  Holdout w/ witness:  {:>8}", witness_holdouts);
    }
    println!(
        "  Remaining holdouts:  {:>8} ({:6.2}%)",
        remaining_holdouts.len(),
        pct(remaining_holdouts.len() as u64)
    );
    if let Some((k, f)) = max_unique {
        println!("Max unique k found: {} ({})", k, f);
    }
    println!(
        "Mayo_FOA: exact={}, eliminated={}, upper_bound={}, holdouts={}",
        mayo_exact,
        mayo_eliminated,
        mayo_upper,
        mayo_remaining_holdouts.len()
    );
    if let Some((k, f)) = max_mayo_exact {
        println!("Max Mayo exact min found: {} ({})", k, f);
    }
    println!("Elapsed: {:.3}s", elapsed.as_secs_f64());

    if config.use_vampire {
        let stats = vampire_stats();
        println!(
            "Vampire unresolved breakdown: internal_timeout={}, external_timeout={}, gave_up_early={}",
            stats.internal_timeouts, stats.external_timeouts, stats.gave_up_early
        );
        let hist_parts: Vec<String> = HIST_LABELS
            .iter()
            .zip(stats.solve_time_hist.iter())
            .map(|(label, &cnt)| format!("{}={}", label, cnt))
            .collect();
        println!("Vampire solved wall-clock histogram: {}", hist_parts.join(", "));
        if !stats.fast_examples.is_empty() {
            println!("Vampire fast solved examples (<50ms):");
            for (ms, label, f) in &stats.fast_examples {
                println!("  [{:>4}ms {:<9}] {}", ms, label, f);
            }
        }
        if !stats.slow_examples.is_empty() {
            println!("Vampire slow solved examples (>=500ms):");
            for (ms, label, f) in &stats.slow_examples {
                println!("  [{:>4}ms {:<9}] {}", ms, label, f);
            }
        }
        if !stats.strategies.is_empty() {
            println!("Vampire winning strategies ({} distinct):", stats.strategies.len());
            for (strategy, count) in stats.strategies {
                println!("  {:>5}  {}", count, strategy);
            }
        }
    }
    if config.profile {
        print_profile_table();
    }

    if show_holdouts > 0 && !remaining_holdouts.is_empty() {
        let n = show_holdouts.min(remaining_holdouts.len());
        println!("Sample remaining holdouts ({}):", n);
        for h in remaining_holdouts.iter().take(n) {
            println!("  {}", h);
        }
    }

    if let Some(ref out_path) = rayo_holdouts {
        let f = File::create(out_path).unwrap_or_else(|e| {
            eprintln!("Failed to create {}: {}", out_path, e);
            process::exit(1);
        });
        let mut w = BufWriter::new(f);
        for h in &remaining_holdouts {
            writeln!(w, "{}", h).expect("failed to write holdout");
        }
        w.flush().expect("failed to flush");
        eprintln!("Wrote {} remaining Rayo holdouts to {}", remaining_holdouts.len(), out_path);
    }
    if let Some(ref out_path) = mayo_holdouts {
        let f = File::create(out_path).unwrap_or_else(|e| {
            eprintln!("Failed to create {}: {}", out_path, e);
            process::exit(1);
        });
        let mut w = BufWriter::new(f);
        for h in &mayo_remaining_holdouts {
            writeln!(w, "{}", h).expect("failed to write Mayo holdout");
        }
        w.flush().expect("failed to flush");
        eprintln!(
            "Wrote {} remaining Mayo holdouts to {}",
            mayo_remaining_holdouts.len(),
            out_path
        );
    }
}
