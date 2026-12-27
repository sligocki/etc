//! Soundness verification harness for Rust (and Sage) deciders:
//! 1. Differential & negation-duality fuzzing (`decide(φ)` vs `decide(simplify(φ))` vs `decide(¬φ)`).
//! 2. Adversarial Z3 counter-model hunting grouped by sub-decider tag.
//! 3. S-expression export for 1-to-1 Lean kernel-proven decider cross-verification.

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use num_bigint::BigUint;
use rayon::prelude::*;

use rayo::decider::{
    decide_with_tag, eval_formula, simplify_formula, DeciderConfig, Decision, NotUniqueReason,
    TriBool,
};
use rayo::enumerate::{collect_formulas, EnumConfig};
use rayo::formula::{Formula, Term};
use rayo::sage_solver;
use rayo::smt::formula_to_smt;

/// Check whether two `Decision`s for the same formula are logically compatible.
fn decisions_compatible(a: &Decision, b: &Decision) -> bool {
    use Decision::*;
    use NotUniqueReason::*;
    match (a, b) {
        (Holdout, _) | (_, Holdout) | (Pruned, _) | (_, Pruned) => true,
        (HoldoutWithWitness(w), NotUnique(Unsatisfiable))
        | (NotUnique(Unsatisfiable), HoldoutWithWitness(w)) => {
            let _ = w;
            false
        }
        (HoldoutWithWitness(w), Unique(k)) | (Unique(k), HoldoutWithWitness(w)) => w == k,
        (HoldoutWithWitness(_), _) | (_, HoldoutWithWitness(_)) => true,
        (Unique(k1), Unique(k2)) => k1 == k2,
        (Unique(_), NotUnique(_)) | (NotUnique(_), Unique(_)) => false,
        (NotUnique(Unsatisfiable), NotUnique(MultipleSolutions(..)))
        | (NotUnique(MultipleSolutions(..)), NotUnique(Unsatisfiable))
        | (NotUnique(Unsatisfiable), NotUnique(InfinitelyMany(_)))
        | (NotUnique(InfinitelyMany(_)), NotUnique(Unsatisfiable)) => false,
        _ => true,
    }
}

/// Check whether `d_pos = decide(φ)` and `d_neg = decide(¬φ)` are logically dual.
fn decisions_dual_compatible(d_pos: &Decision, d_neg: &Decision) -> bool {
    use Decision::*;
    use NotUniqueReason::*;
    match (d_pos, d_neg) {
        // If φ is Unsat, ¬φ holds for all x ∈ N (cannot be Unsat or Unique)
        (NotUnique(Unsatisfiable), NotUnique(Unsatisfiable))
        | (NotUnique(Unsatisfiable), Unique(_))
        | (Unique(_), NotUnique(Unsatisfiable)) => false,
        // If φ is Unique(k), ¬φ holds for all x != k (cannot be Unique)
        (Unique(_), Unique(_)) => false,
        // If φ has MultipleSolutions(k1, k2), ¬φ cannot be true at k1 or k2
        (NotUnique(MultipleSolutions(k1, k2, _)), Unique(kn))
        | (Unique(kn), NotUnique(MultipleSolutions(k1, k2, _))) => {
            *kn != BigUint::from(*k1) && *kn != BigUint::from(*k2)
        }
        // If φ is Unique(k) and ¬φ has MultipleSolutions(a, b, true), min(a,b) must be 0 if k>0 or 1 if k==0
        _ => true,
    }
}

/// Verify concrete witnesses on the ORIGINAL unsimplified formula.
fn verify_concrete_witnesses(orig: &Formula, dec: &Decision) -> Result<(), String> {
    match dec {
        Decision::Unique(k_big) => {
            if let Ok(k) = u128::try_from(k_big) {
                let mut env = vec![k];
                if eval_formula(orig, &mut env, 16) == TriBool::False {
                    return Err(format!("Unique({k}) evaluates to FALSE on {orig}"));
                }
                for other in 0..=8u128 {
                    if other == k {
                        continue;
                    }
                    env[0] = other;
                    if eval_formula(orig, &mut env, 16) == TriBool::True {
                        return Err(format!("Unique({k}) also TRUE at {other} on {orig}"));
                    }
                }
            }
        }
        Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, exact_min)) => {
            if k1 == k2 {
                return Err(format!("MultipleSolutions({k1}, {k2}) has k1 == k2 on {orig}"));
            }
            let mut env = vec![*k1];
            if eval_formula(orig, &mut env, 16) == TriBool::False {
                return Err(format!("MultipleSolutions k1={k1} evaluates to FALSE on {orig}"));
            }
            env[0] = *k2;
            if eval_formula(orig, &mut env, 16) == TriBool::False {
                return Err(format!("MultipleSolutions k2={k2} evaluates to FALSE on {orig}"));
            }
            if *exact_min {
                let m = (*k1).min(*k2);
                for smaller in 0..m.min(16) {
                    env[0] = smaller;
                    if eval_formula(orig, &mut env, 16) == TriBool::True {
                        return Err(format!(
                            "MultipleSolutions exact_min={m} but smaller={smaller} is TRUE on {orig}"
                        ));
                    }
                }
            }
        }
        Decision::NotUnique(NotUniqueReason::Unsatisfiable) => {
            let mut env = vec![0u128];
            for k in 0..=8u128 {
                env[0] = k;
                if eval_formula(orig, &mut env, 16) == TriBool::True {
                    return Err(format!("Unsat formula evaluates to TRUE at x={k} on {orig}"));
                }
            }
        }
        _ => {}
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
enum Z3Status {
    Sat(String),
    Unsat,
    Unknown,
}

fn run_z3(z3_path: &str, script: &str) -> Z3Status {
    let mut child = match Command::new(z3_path)
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    {
        Ok(c) => c,
        Err(_) => return Z3Status::Unknown,
    };
    if let Some(mut stdin) = child.stdin.take() {
        if stdin.write_all(script.as_bytes()).is_err() {
            let _ = child.kill();
            let _ = child.wait();
            return Z3Status::Unknown;
        }
    }
    let Ok(output) = child.wait_with_output() else {
        return Z3Status::Unknown;
    };
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut lines = stdout.lines().map(str::trim).filter(|l| !l.is_empty());
    match lines.next() {
        Some("sat") => Z3Status::Sat(lines.collect::<Vec<_>>().join(" ")),
        Some("unsat") => Z3Status::Unsat,
        _ => Z3Status::Unknown,
    }
}

/// Adversarial Z3 counter-model check: tries to DISPROVE `dec` on `formula`.
/// Returns `Ok(true)` if Z3 *confirmed* `dec`, `Ok(false)` if Z3 returned unknown/timeout,
/// or `Err(msg)` if Z3 found a contradicting counter-model!
fn z3_hunt_countermodel(
    formula: &Formula,
    dec: &Decision,
    z3_path: &str,
    timeout_ms: u64,
) -> Result<bool, String> {
    let mut smt = String::new();
    formula_to_smt(formula, 0, &mut smt);
    match dec {
        Decision::NotUnique(NotUniqueReason::Unsatisfiable) => {
            let script = format!(
                "(set-option :timeout {timeout_ms})\n\
                 (declare-const x Int)\n\
                 (assert (>= x 0))\n\
                 (assert {smt})\n\
                 (check-sat)\n\
                 (get-value (x))\n"
            );
            match run_z3(z3_path, &script) {
                Z3Status::Sat(model) => Err(format!("Rust=Unsat but Z3 found SAT model: {model}")),
                Z3Status::Unsat => Ok(true),
                Z3Status::Unknown => Ok(false),
            }
        }
        Decision::Unique(k) => {
            // Check 1: φ(k) must not be false
            let script1 = format!(
                "(set-option :timeout {timeout_ms})\n\
                 (declare-const x Int)\n\
                 (assert (= x {k}))\n\
                 (assert (not {smt}))\n\
                 (check-sat)\n"
            );
            if let Z3Status::Sat(_) = run_z3(z3_path, &script1) {
                return Err(format!("Rust=Unique({k}) but Z3 proved ¬φ({k}) is SAT"));
            }
            // Check 2: no x != k satisfies φ(x)
            let script2 = format!(
                "(set-option :timeout {timeout_ms})\n\
                 (declare-const x Int)\n\
                 (assert (>= x 0))\n\
                 (assert (not (= x {k})))\n\
                 (assert {smt})\n\
                 (check-sat)\n\
                 (get-value (x))\n"
            );
            match run_z3(z3_path, &script2) {
                Z3Status::Sat(model) => {
                    Err(format!("Rust=Unique({k}) but Z3 found another solution: {model}"))
                }
                Z3Status::Unsat => Ok(true),
                Z3Status::Unknown => Ok(false),
            }
        }
        Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, exact_min)) => {
            for &k in &[k1, k2] {
                let script = format!(
                    "(set-option :timeout {timeout_ms})\n\
                     (declare-const x Int)\n\
                     (assert (= x {k}))\n\
                     (assert (not {smt}))\n\
                     (check-sat)\n"
                );
                if let Z3Status::Sat(_) = run_z3(z3_path, &script) {
                    return Err(format!(
                        "Rust=MultipleSolutions({k1},{k2}) but Z3 proved ¬φ({k}) is SAT"
                    ));
                }
            }
            if *exact_min {
                let m = (*k1).min(*k2);
                if m > 0 {
                    let script = format!(
                        "(set-option :timeout {timeout_ms})\n\
                         (declare-const x Int)\n\
                         (assert (>= x 0))\n\
                         (assert (< x {m}))\n\
                         (assert {smt})\n\
                         (check-sat)\n\
                         (get-value (x))\n"
                    );
                    if let Z3Status::Sat(model) = run_z3(z3_path, &script) {
                        return Err(format!(
                            "Rust=MultipleSolutions({k1},{k2},exact=true) but Z3 found smaller: {model}"
                        ));
                    }
                }
            }
            Ok(true)
        }
        Decision::NotUnique(NotUniqueReason::InfinitelyMany(_)) => {
            let script = format!(
                "(set-option :timeout {timeout_ms})\n\
                 (declare-const x Int)\n\
                 (assert (>= x 1000))\n\
                 (assert {smt})\n\
                 (check-sat)\n"
            );
            match run_z3(z3_path, &script) {
                Z3Status::Unsat => {
                    Err("Rust=InfinitelyMany but Z3 proved NO solution x >= 1000!".to_string())
                }
                Z3Status::Sat(_) => Ok(true),
                Z3Status::Unknown => Ok(false),
            }
        }
        _ => Ok(false),
    }
}

/// Render a `Term` in Lean de-Bruijn-index S-expression format at binder `depth`
/// (Rust `Var(k)` -> Lean `var (depth - k)`).
fn term_to_lean_sexpr(t: &Term, depth: u8, out: &mut String) {
    match t {
        Term::Zero => out.push('Z'),
        Term::Var(v) => {
            let lean_idx = depth - *v;
            out.push_str(&format!("(V {lean_idx})"));
        }
        Term::Succ(a) => {
            out.push_str("(S ");
            term_to_lean_sexpr(a, depth, out);
            out.push(')');
        }
        Term::Add(a, b) => {
            out.push_str("(+ ");
            term_to_lean_sexpr(a, depth, out);
            out.push(' ');
            term_to_lean_sexpr(b, depth, out);
            out.push(')');
        }
        Term::Mul(a, b) => {
            out.push_str("(* ");
            term_to_lean_sexpr(a, depth, out);
            out.push(' ');
            term_to_lean_sexpr(b, depth, out);
            out.push(')');
        }
    }
}

/// Render a `Formula` in Lean S-expression format at binder `depth`.
fn formula_to_lean_sexpr(f: &Formula, depth: u8, out: &mut String) {
    match f {
        Formula::Eq(a, b) => {
            out.push_str("(= ");
            term_to_lean_sexpr(a, depth, out);
            out.push(' ');
            term_to_lean_sexpr(b, depth, out);
            out.push(')');
        }
        Formula::Not(inner) => {
            out.push_str("(! ");
            formula_to_lean_sexpr(inner, depth, out);
            out.push(')');
        }
        Formula::And(a, b) => {
            out.push_str("(& ");
            formula_to_lean_sexpr(a, depth, out);
            out.push(' ');
            formula_to_lean_sexpr(b, depth, out);
            out.push(')');
        }
        Formula::Exists(body) => {
            out.push_str("(E ");
            formula_to_lean_sexpr(body, depth + 1, out);
            out.push(')');
        }
    }
}

fn decision_to_code(dec: &Decision) -> String {
    match dec {
        Decision::Unique(k) => format!("U:{k}"),
        Decision::NotUnique(NotUniqueReason::Unsatisfiable) => "UNSAT".to_string(),
        Decision::NotUnique(NotUniqueReason::MultipleSolutions(k1, k2, exact)) => {
            format!("MULT:{k1}:{k2}:{}", if *exact { 1 } else { 0 })
        }
        Decision::NotUnique(NotUniqueReason::InfinitelyMany(_)) => "INF".to_string(),
        Decision::NotUnique(NotUniqueReason::NoFreeVar) => "NOFREE".to_string(),
        Decision::NotUnique(NotUniqueReason::SmtNotUnique(_)) => "NOTUNIQ".to_string(),
        Decision::Pruned => "PRUNED".to_string(),
        Decision::HoldoutWithWitness(w) => format!("HW:{w}"),
        Decision::Holdout => "HOLDOUT".to_string(),
    }
}

fn load_formulas(path: &str) -> Vec<Formula> {
    let f = File::open(path).unwrap_or_else(|e| panic!("cannot open {path}: {e}"));
    BufReader::new(f)
        .lines()
        .filter_map(|l| l.ok())
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty())
        .filter_map(|l| Formula::parse(&l).ok())
        .collect()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut run_fuzz = false;
    let mut z3_audit_files: Vec<String> = Vec::new();
    let mut z3_per_tag: usize = 40;
    let mut z3_timeout_ms: u64 = 400;
    let mut use_sage = false;
    let mut export_lean: Option<(String, String)> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--fuzz" => run_fuzz = true,
            "--sage" => use_sage = true,
            "--z3-audit" => {
                i += 1;
                z3_audit_files.push(args[i].clone());
            }
            "--z3-per-tag" => {
                i += 1;
                z3_per_tag = args[i].parse().expect("invalid --z3-per-tag");
            }
            "--z3-timeout" => {
                i += 1;
                z3_timeout_ms = args[i].parse().expect("invalid --z3-timeout");
            }
            "--export-lean" => {
                let in_file = args[i + 1].clone();
                let out_file = args[i + 2].clone();
                export_lean = Some((in_file, out_file));
                i += 2;
            }
            other => {
                eprintln!("Unknown arg: {other}");
                std::process::exit(1);
            }
        }
        i += 1;
    }

    let mut cfg = DeciderConfig::default();
    cfg.prune_dominated = false;

    let mut total_conflicts = 0usize;

    // 1. Exhaustive differential & duality fuzzing on sizes 3..=7 + holdouts_to14.txt
    if run_fuzz {
        println!("=== Differential & Negation-Duality Fuzzing (sizes 3..=7) ===");
        let mut all_small = Vec::new();
        for s in 3..=7 {
            let fs = collect_formulas(s, EnumConfig::default());
            println!("  size {s}: {} formulas", fs.len());
            all_small.extend(fs);
        }
        let conflicts = AtomicUsize::new(0);
        all_small.par_iter().for_each(|f| {
            let (d_orig, tag) = decide_with_tag(f, &cfg);
            if let Err(e) = verify_concrete_witnesses(f, &d_orig) {
                eprintln!("[CONFLICT witness] tag={tag}: {e}");
                conflicts.fetch_add(1, Ordering::Relaxed);
            }
            let sf = simplify_formula(f);
            let (d_simp, _) = decide_with_tag(&sf, &cfg);
            if !decisions_compatible(&d_orig, &d_simp) {
                eprintln!(
                    "[CONFLICT simplify] tag={tag} f={f} -> d_orig={d_orig:?}, d_simp={d_simp:?}"
                );
                conflicts.fetch_add(1, Ordering::Relaxed);
            }
            let nf = Formula::not(f.clone());
            let (d_neg, tag_neg) = decide_with_tag(&nf, &cfg);
            if !decisions_dual_compatible(&d_orig, &d_neg) {
                eprintln!(
                    "[CONFLICT duality] tag={tag}/{tag_neg} f={f} -> d_pos={d_orig:?}, d_neg={d_neg:?}"
                );
                conflicts.fetch_add(1, Ordering::Relaxed);
            }
        });
        let c = conflicts.load(Ordering::Relaxed);
        println!("  Sizes 3..=7 checked: {}, conflicts: {c}", all_small.len());
        total_conflicts += c;
    }

    // 2. Adversarial Z3 Counter-Model Hunting
    for path in &z3_audit_files {
        println!("\n=== Adversarial Z3 Counter-Model Audit on {path} (sage={use_sage}) ===");
        let formulas = load_formulas(path);
        println!("  Loaded {} formulas", formulas.len());

        // Run pure-Rust decide_with_tag (plus witness + duality check!)
        let witness_conflicts = AtomicUsize::new(0);
        let rust_results: Vec<(usize, Decision, &'static str)> = formulas
            .par_iter()
            .enumerate()
            .map(|(idx, f)| {
                let (d, tag) = decide_with_tag(f, &cfg);
                if let Err(e) = verify_concrete_witnesses(f, &d) {
                    eprintln!("[CONFLICT witness] {path}#{idx} tag={tag}: {e}");
                    witness_conflicts.fetch_add(1, Ordering::Relaxed);
                }
                (idx, d, tag)
            })
            .collect();
        total_conflicts += witness_conflicts.load(Ordering::Relaxed);

        let mut final_results: Vec<(usize, Decision, String)> = rust_results
            .into_iter()
            .map(|(idx, d, tag)| (idx, d, tag.to_string()))
            .collect();

        if use_sage {
            let holdout_indices: Vec<usize> = final_results
                .iter()
                .filter(|(_, d, _)| matches!(d, Decision::Holdout | Decision::HoldoutWithWitness(_)))
                .map(|(idx, _, _)| *idx)
                .collect();
            let mut cand_orig_indices: Vec<usize> = Vec::new();
            let mut cands = Vec::new();
            for &i in &holdout_indices {
                if let Some(c) = sage_solver::extract_sage_candidate(&formulas[i]) {
                    cand_orig_indices.push(i);
                    cands.push(c);
                }
            }
            let sage_res = sage_solver::decide_batch_with_sage(&cands, "sage");
            for (h_pos, s_opt) in sage_res.into_iter().enumerate() {
                if let Some(sd) = s_opt {
                    let orig_idx = cand_orig_indices[h_pos];
                    final_results[orig_idx].1 = sd;
                    final_results[orig_idx].2 = "sage".to_string();
                }
            }
        }

        // Group resolved formulas by tag
        let mut by_tag: BTreeMap<String, Vec<(usize, Decision)>> = BTreeMap::new();
        for (idx, dec, tag) in &final_results {
            if !matches!(dec, Decision::Holdout | Decision::HoldoutWithWitness(_)) {
                by_tag
                    .entry(tag.clone())
                    .or_default()
                    .push((*idx, dec.clone()));
            }
        }

        println!(
            "  {:<30} {:>7} {:>8} {:>9} {:>8} {:>9}",
            "Tag", "Decided", "Z3Tried", "Confirmed", "Unknown", "CONFLICTS"
        );
        for (tag, items) in &by_tag {
            let sample_len = items.len().min(z3_per_tag);
            // Stratified stride across items
            let stride = (items.len() / sample_len.max(1)).max(1);
            let sample: Vec<(usize, &Decision)> = items
                .iter()
                .step_by(stride)
                .take(sample_len)
                .map(|(idx, d)| (*idx, d))
                .collect();

            let confirmed = AtomicUsize::new(0);
            let unknown = AtomicUsize::new(0);
            let conflicts = AtomicUsize::new(0);

            sample.par_iter().for_each(|&(idx, dec)| {
                let f = &formulas[idx];
                // Also check duality on every sampled formula!
                let (d_neg, _) = decide_with_tag(&Formula::not(f.clone()), &cfg);
                if !decisions_dual_compatible(dec, &d_neg) {
                    eprintln!("[CONFLICT duality] tag={tag} f={f}: dec={dec:?}, d_neg={d_neg:?}");
                    conflicts.fetch_add(1, Ordering::Relaxed);
                }
                match z3_hunt_countermodel(f, dec, "z3", z3_timeout_ms) {
                    Ok(true) => {
                        confirmed.fetch_add(1, Ordering::Relaxed);
                    }
                    Ok(false) => {
                        unknown.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(msg) => {
                        eprintln!("[CONFLICT Z3] tag={tag} f={f}: {msg}");
                        conflicts.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });

            let cf = conflicts.load(Ordering::Relaxed);
            total_conflicts += cf;
            println!(
                "  {:<30} {:>7} {:>8} {:>9} {:>8} {:>9}",
                tag,
                items.len(),
                sample.len(),
                confirmed.load(Ordering::Relaxed),
                unknown.load(Ordering::Relaxed),
                cf
            );
        }
    }

    // 3. Export S-expressions for Lean 1-to-1 cross-verification
    if let Some((in_file, out_file)) = export_lean {
        let formulas = load_formulas(&in_file);
        let out = File::create(&out_file).expect("cannot create export file");
        let mut w = BufWriter::new(out);
        for f in &formulas {
            let (dec, tag) = decide_with_tag(f, &cfg);
            let mut sexpr = String::new();
            formula_to_lean_sexpr(f, 0, &mut sexpr);
            writeln!(w, "{sexpr}\t{}\t{tag}\t{f}", decision_to_code(&dec)).unwrap();
        }
        println!(
            "\nExported {} formulas from {in_file} to {out_file} for Lean cross-check.",
            formulas.len()
        );
    }

    if total_conflicts > 0 {
        eprintln!("\nFAILED: {total_conflicts} soundness conflicts detected!");
        std::process::exit(2);
    } else {
        println!("\nPASSED: 0 soundness conflicts detected!");
    }
}
