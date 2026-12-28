import RayoFOA.DFSEnum
import RayoFOA.Deciders.Full

open RayoFOA

def flatRepr {α : Type} [Repr α] (a : α) : String :=
  (toString (repr a)).replace "\n" " "

def runRoot (k : Nat) (r : PFormula 0) : Nat × List (Formula 0) :=
  let ds := dsFull k
  let rec go (st : SearchState) (n : Nat) (fuel : Nat) : Nat × List (Formula 0) :=
    match fuel with
    | 0 => (n, st.holdouts)
    | fuel' + 1 =>
      match st.pending with
      | [] => (n, st.holdouts)
      | _ => go (st.step ds .both k) (n + 1) fuel'
  go (SearchState.init r) 0 50000000

def expandBig (roots : List (PFormula 0)) : List (String × PFormula 0) := Id.run do
  let mut out : List (String × PFormula 0) := []
  for (r, i) in roots.zipIdx do
    match r with
    | .not (.ex (.hole _ _)) =>
      for (sr, j) in (PFormula.expandFormulaOnly r).zipIdx do
        match sr with
        | .not (.ex (.ex (.hole _ _))) =>
          for (ssr, m) in (PFormula.expandFormulaOnly sr).zipIdx do
            out := out ++ [(s!"r{i}_{j}_{m}", ssr)]
        | _ => out := out ++ [(s!"r{i}_{j}", sr)]
    | .ex (.not (.hole _ _)) =>
      for (sr, j) in (PFormula.expandFormulaOnly r).zipIdx do
        match sr with
        | .ex (.not (.ex (.hole _ _))) =>
          for (ssr, m) in (PFormula.expandFormulaOnly sr).zipIdx do
            out := out ++ [(s!"r{i}_{j}_{m}", ssr)]
        | _ => out := out ++ [(s!"r{i}_{j}", sr)]
    | .ex (.ex (.hole _ _)) =>
      for (sr, j) in (PFormula.expandFormulaOnly r).zipIdx do
        match sr with
        | .ex (.ex (.ex (.hole _ _))) =>
          for (ssr, m) in (PFormula.expandFormulaOnly sr).zipIdx do
            out := out ++ [(s!"r{i}_{j}_{m}", ssr)]
        | _ => out := out ++ [(s!"r{i}_{j}", sr)]
    | _ => out := out ++ [(s!"r{i}", r)]
  return out

def main (args : List String) : IO Unit := do
  let dumpPath := args.head?
  let k := 2978
  let roots := splitByPrefix 2 [.hole 15 .any]
  let tasks := expandBig roots
  IO.println s!"Profiling Size 15 (k = {k}) across {tasks.length} sub-roots in parallel..."
  let t0 ← IO.monoMsNow
  let spawned := tasks.map fun (name, r) =>
    (name, r, Task.spawn fun () => runRoot k r)
  let mut totalSteps := 0
  let mut totalHos := 0
  let mut allHos : List (String × Formula 0) := []
  for (name, r, tk) in spawned do
    let (steps, hos) := tk.get
    totalSteps := totalSteps + steps
    totalHos := totalHos + hos.length
    if hos.length > 0 || steps > 200000 then
      let rs := flatRepr r
      let shortR := if rs.length > 75 then toString (rs.take 75) ++ "..." else rs
      IO.println s!"  {name}: steps={steps}, holdouts={hos.length} | {shortR}"
    for f in hos do
      allHos := allHos ++ [(name, f)]
  let t1 ← IO.monoMsNow
  IO.println s!"=== SIZE 15 TOTAL: steps={totalSteps}, holdouts={totalHos}, elapsed={(t1 - t0)} ms ==="
  if let some p := dumpPath then
    let mut buf := ""
    for (name, f) in allHos do
      buf := buf ++ s!"{name}\t{repr f.hierClass}\t{flatRepr f}\n"
    IO.FS.writeFile p buf
    IO.println s!"Wrote {allHos.length} holdouts to {p}"
