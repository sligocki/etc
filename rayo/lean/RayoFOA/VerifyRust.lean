import RayoFOA.Deciders.Size15Extra

/-!
# Rust ↔ Lean 1-to-1 Cross-Verification CLI

Reads TSV files exported by `verify_deciders --export-lean <in> <out.tsv>`
(columns: `sexpr \t rust_code \t rust_tag \t pretty`), runs Lean's kernel-proven
deciders (`ds14Fast` + `ds15Extra`) on every formula, asserts **0 logical conflicts**
between Rust's `Decision` and Lean's kernel-proven `Verdict`, and prints a
1-to-1 per-tag comparison table.
-/

namespace RayoFOA.VerifyRust

/-! ## S-Expression Parser for `Term d` and `Formula d` -/

private inductive Tok where
  | lparen
  | rparen
  | atom (s : String)
  deriving Repr, BEq

private def tokenize (s : String) : List Tok :=
  let rec go (cs : List Char) (cur : List Char) (acc : List Tok) : List Tok :=
    let flush :=
      if cur.isEmpty then acc
      else Tok.atom (String.ofList cur.reverse) :: acc
    match cs with
    | [] => flush.reverse
    | '(' :: rest => go rest [] (.lparen :: flush)
    | ')' :: rest => go rest [] (.rparen :: flush)
    | c :: rest =>
      if c.isWhitespace then go rest [] flush
      else go rest (c :: cur) acc
  go s.toList [] []

private partial def parseTerm (d : Nat) : List Tok → Option (Term d × List Tok)
  | .atom "Z" :: rest => some (.zero, rest)
  | .atom "0" :: rest => some (.zero, rest)
  | .lparen :: .atom "V" :: .atom idxStr :: .rparen :: rest =>
    match idxStr.toNat? with
    | some idx =>
      if h : idx < d + 1 then some (.var ⟨idx, h⟩, rest) else none
    | none => none
  | .lparen :: .atom "S" :: rest => do
    let (t, rest') ← parseTerm d rest
    match rest' with
    | .rparen :: rest'' => some (.succ t, rest'')
    | _ => none
  | .lparen :: .atom "+" :: rest => do
    let (a, rest1) ← parseTerm d rest
    let (b, rest2) ← parseTerm d rest1
    match rest2 with
    | .rparen :: rest3 => some (.add a b, rest3)
    | _ => none
  | .lparen :: .atom "*" :: rest => do
    let (a, rest1) ← parseTerm d rest
    let (b, rest2) ← parseTerm d rest1
    match rest2 with
    | .rparen :: rest3 => some (.mul a b, rest3)
    | _ => none
  | _ => none

private partial def parseFormula (d : Nat) : List Tok → Option (Formula d × List Tok)
  | .lparen :: .atom "=" :: rest => do
    let (a, rest1) ← parseTerm d rest
    let (b, rest2) ← parseTerm d rest1
    match rest2 with
    | .rparen :: rest3 => some (.eq a b, rest3)
    | _ => none
  | .lparen :: .atom "!" :: rest => do
    let (f, rest1) ← parseFormula d rest
    match rest1 with
    | .rparen :: rest2 => some (.not f, rest2)
    | _ => none
  | .lparen :: .atom "&" :: rest => do
    let (a, rest1) ← parseFormula d rest
    let (b, rest2) ← parseFormula d rest1
    match rest2 with
    | .rparen :: rest3 => some (.and a b, rest3)
    | _ => none
  | .lparen :: .atom "E" :: rest => do
    let (f, rest1) ← parseFormula (d + 1) rest
    match rest1 with
    | .rparen :: rest2 => some (.ex f, rest2)
    | _ => none
  | _ => none

def parseFormula0 (s : String) : Option (Formula 0) :=
  match parseFormula 0 (tokenize s) with
  | some (f, []) => some f
  | _ => none

/-! ## Rust Decision Code & Soundness Conflict Checker -/

private inductive RustDec where
  | unsat
  | unique (k : Nat)
  | mult (k1 k2 : Nat)
  | inf
  | notUnique
  | holdout
  deriving Repr

private def parseRustDec (s : String) : Option RustDec :=
  if s == "UNSAT" then some .unsat
  else if s == "INF" then some .inf
  else if s == "NOFREE" || s == "NOTUNIQ" || s == "PRUNED" then some .notUnique
  else if s == "HOLDOUT" || s.startsWith "HW:" then some .holdout
  else if s.startsWith "U:" then
    (s.drop 2).toString.toNat?.map .unique
  else if s.startsWith "MULT:" then
    match (s.drop 5).toString.splitOn ":" with
    | a :: b :: _ => do
      let k1 ← a.toNat?
      let k2 ← b.toNat?
      some (.mult k1 k2)
    | _ => none
  else none

private def RustDec.isDecided : RustDec → Bool
  | .holdout => false
  | _ => true

/-- Returns `some msg` if Rust's decision logically contradicts Lean's kernel-proven `Verdict`. -/
private def checkConflict (r : RustDec) (v : Verdict) : Option String :=
  match v, r with
  | .unknown, _ => none
  | _, .holdout => none
  | .unsat, .unique k => some s!"Lean=unsat vs Rust=Unique({k})"
  | .unsat, .mult k1 k2 => some s!"Lean=unsat vs Rust=Mult({k1},{k2})"
  | .unsat, .inf => some "Lean=unsat vs Rust=Inf"
  | .unsat, .unsat => none
  | .unsat, .notUnique => none
  | .constSat, .unique k => some s!"Lean=constSat vs Rust=Unique({k})"
  | .constSat, _ => none
  | .witness w, .unsat => some s!"Lean=witness({w}) vs Rust=Unsat"
  | .witness w, .unique k =>
    if w == k then none else some s!"Lean=witness({w}) vs Rust=Unique({k})"
  | .witness _, _ => none
  | .allLe b, .unique k =>
    if k ≤ b then none else some s!"Lean=allLe({b}) vs Rust=Unique({k})"
  | .allLe b, .inf => some s!"Lean=allLe({b}) vs Rust=Inf"
  | .allLe b, .mult k1 k2 =>
    if k1 ≤ b && k2 ≤ b then none else some s!"Lean=allLe({b}) vs Rust=Mult({k1},{k2})"
  | .allLe _, _ => none
  | .notUnique (some w), .unsat => some s!"Lean=notUnique(some {w}) vs Rust=Unsat"
  | .notUnique (some w), .unique k => some s!"Lean=notUnique(some {w}) vs Rust=Unique({k})"
  | .notUnique none, .unique k => some s!"Lean=notUnique(none) vs Rust=Unique({k})"
  | .notUnique _, _ => none

/-! ## Per-Decider Runner -/

private def runLeanAll (φ : Formula 0) : Verdict × String :=
  let named15 : List (String × Decider) :=
    [ ("qrFactor", qrFactorDecider)
    , ("monotoneSandwich", monotoneSandwichDecider)
    , ("exForallExLinear", exForallExLinearDecider)
    , ("fourQuantOvershootMod", fourQuantOvershootModDecider)
    , ("exSubstXConj", exSubstXConjDecider) ]
  let rec tryNamed : List (String × Decider) → Option (Verdict × String)
    | [] => none
    | (name, d) :: rest =>
      let v := d.run φ
      if v != .unknown then some (v, name) else tryNamed rest
  match tryNamed named15 with
  | some res => res
  | none =>
    let v := runPipeline (ds14Fast 128) .rayo 128 φ
    if v != .unknown then (v, "ds14Fast") else (.unknown, "holdout")

private structure TagStats where
  both : Nat := 0
  rustOnly : Nat := 0
  leanOnly : Nat := 0
  bothHoldout : Nat := 0
  conflicts : Nat := 0

private def addMap (m : List (String × Nat)) (k : String) : List (String × Nat) :=
  match m with
  | [] => [(k, 1)]
  | (k', v) :: rest => if k == k' then (k', v + 1) :: rest else (k', v) :: addMap rest k

private def updateTag (m : List (String × TagStats)) (k : String) (f : TagStats → TagStats) :
    List (String × TagStats) :=
  match m with
  | [] => [(k, f {})]
  | (k', s) :: rest => if k == k' then (k', f s) :: rest else (k', s) :: updateTag rest k f

private def padRight (s : String) (n : Nat) : String :=
  if s.length >= n then s else s ++ String.ofList (List.replicate (n - s.length) ' ')

private def padLeft (s : String) (n : Nat) : String :=
  if s.length >= n then s else String.ofList (List.replicate (n - s.length) ' ') ++ s

def verifyFile (path : System.FilePath) : IO UInt32 := do
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (fun l => !l.isEmpty)
  IO.println s!"=== Lean 1-to-1 Cross-Verification on {path} ({lines.length} formulas) ==="
  let mut parsed : Nat := 0
  let mut parseErrors : Nat := 0
  let mut totalBoth : Nat := 0
  let mut totalRustOnly : Nat := 0
  let mut totalLeanOnly : Nat := 0
  let mut totalBothHoldout : Nat := 0
  let mut totalConflicts : Nat := 0
  let mut byRustTag : List (String × TagStats) := []
  let mut byLeanTag : List (String × Nat) := []
  let mut idx : Nat := 0
  for line in lines do
    let parts := line.splitOn "\t"
    match parts with
    | [sexpr, rcode, rtag, pretty] =>
      match parseFormula0 sexpr, parseRustDec rcode with
      | some φ, some rdec =>
        parsed := parsed + 1
        let (lver, ltag) := runLeanAll φ
        let rDec := rdec.isDecided
        let lDec := lver != Verdict.unknown
        if lDec then
          byLeanTag := addMap byLeanTag ltag
        let conflictOpt := checkConflict rdec lver
        if let some msg := conflictOpt then
          totalConflicts := totalConflicts + 1
          IO.eprintln s!"[CONFLICT] #{idx} rust_tag={rtag} lean_tag={ltag}: {msg} | {pretty}"
        match rDec, lDec with
        | true, true =>
          totalBoth := totalBoth + 1
          byRustTag := updateTag byRustTag rtag (fun s =>
            { s with both := s.both + 1, conflicts := s.conflicts + (if conflictOpt.isSome then 1 else 0) })
        | true, false =>
          totalRustOnly := totalRustOnly + 1
          byRustTag := updateTag byRustTag rtag (fun s => { s with rustOnly := s.rustOnly + 1 })
        | false, true =>
          totalLeanOnly := totalLeanOnly + 1
          byRustTag := updateTag byRustTag rtag (fun s => { s with leanOnly := s.leanOnly + 1 })
        | false, false =>
          totalBothHoldout := totalBothHoldout + 1
          byRustTag := updateTag byRustTag rtag (fun s => { s with bothHoldout := s.bothHoldout + 1 })
      | _, _ =>
        parseErrors := parseErrors + 1
        IO.eprintln s!"[PARSE ERROR] line #{idx}: {sexpr}"
    | _ =>
      parseErrors := parseErrors + 1
    idx := idx + 1
  IO.println s!"  Parsed: {parsed}, parse errors: {parseErrors}"
  IO.println s!"  Both decided: {totalBoth} | Rust only: {totalRustOnly} | Lean only: {totalLeanOnly} | Both holdout: {totalBothHoldout}"
  IO.println s!"  LOGICAL CONFLICTS: {totalConflicts}"
  IO.println "\n  Per-Rust-Tag Comparison:"
  IO.println s!"  {padRight "RustTag" 30} {padLeft "Both" 6} {padLeft "RustOnly" 9} {padLeft "LeanOnly" 9} {padLeft "Holdout" 8} {padLeft "Conflicts" 10}"
  for (t, s) in byRustTag do
    IO.println s!"  {padRight t 30} {padLeft (toString s.both) 6} {padLeft (toString s.rustOnly) 9} {padLeft (toString s.leanOnly) 9} {padLeft (toString s.bothHoldout) 8} {padLeft (toString s.conflicts) 10}"
  IO.println "\n  Lean Decider Hits (Size15Extra + ds14Fast):"
  for (t, cnt) in byLeanTag do
    IO.println s!"    {padRight t 26} {cnt}"
  if totalConflicts > 0 || parseErrors > 0 then return 1 else return 0

end RayoFOA.VerifyRust

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "Usage: verify_rust <export.tsv> [<export2.tsv> ...]"
    return 1
  | files =>
    let mut exitCode : UInt32 := 0
    for f in files do
      let rc ← RayoFOA.VerifyRust.verifyFile f
      if rc != 0 then exitCode := rc
    return exitCode
