import RayoFOA.Proofs.Size14.Chunk4a1

/-!
# Shared Decider Lists for Size 14 `Chunk8a` (`ex(ex(eq))`)

Uses a closure-free pure-`Nat` evaluator `evalT2` (`fastEx2Dec`) to find small
witnesses `x, y1, y2 ∈ {0, 1, 2}` FIRST without `extendEnv` or `Term.subst`
overhead, placing `fastExWitnessDecider` and `pnfDecider` LAST so they only run
on the tiny set of survivors.
-/

namespace RayoFOA

def evalT2 (y2 y1 x : Nat) : Term 2 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y2
  | .var ⟨1, _⟩ => y1
  | .var ⟨2, _⟩ => x
  | .succ t => evalT2 y2 y1 x t + 1
  | .add a b => evalT2 y2 y1 x a + evalT2 y2 y1 x b
  | .mul a b => evalT2 y2 y1 x a * evalT2 y2 y1 x b

theorem evalT2_eq (y2 y1 x : Nat) (t : Term 2) :
    evalT2 y2 y1 x t = t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  | succ t ih => simp [evalT2, Term.eval, ih]
  | add a b iha ihb => simp [evalT2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT2, Term.eval, iha, ihb]

private def checkEq2 (a b : Term 2) (x y1 y2 : Nat) : Bool :=
  evalT2 y2 y1 x a == evalT2 y2 y1 x b

private theorem checkEq2_sound (a b : Term 2) (x y1 y2 : Nat)
    (h : checkEq2 a b x y1 y2 = true) :
    Sat (.ex (.ex (.eq a b))) x := by
  simp only [checkEq2, beq_iff_eq, evalT2_eq] at h
  exact ⟨y1, y2, h⟩

private def satAtEx2 (a b : Term 2) (x : Nat) : Bool :=
  checkEq2 a b x 0 0 || checkEq2 a b x 1 1 || checkEq2 a b x 0 1 || checkEq2 a b x 1 0 ||
  checkEq2 a b x 2 2 || checkEq2 a b x 0 2 || checkEq2 a b x 2 0 || checkEq2 a b x 1 2 ||
  checkEq2 a b x 2 1

private theorem satAtEx2_sound (a b : Term 2) (x : Nat) (h : satAtEx2 a b x = true) :
    Sat (.ex (.ex (.eq a b))) x := by
  unfold satAtEx2 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact checkEq2_sound a b x _ _ h

private def verdictFastEx2 : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) =>
    if satAtEx2 a b 0 then .witness 0
    else if satAtEx2 a b 1 then .witness 1
    else if satAtEx2 a b 2 then .witness 2
    else .unknown
  | _ => .unknown

private theorem verdictFastEx2_sound (φ : Formula 0) : (verdictFastEx2 φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [verdictFastEx2]
    split
    · rename_i h; exact satAtEx2_sound a b 0 h
    · split
      · rename_i h; exact satAtEx2_sound a b 1 h
      · split
        · rename_i h; exact satAtEx2_sound a b 2 h
        · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) =>
    trivial

def fastEx2Dec : Decider := ⟨verdictFastEx2, verdictFastEx2_sound⟩

def ds14_exExEq_1 : List Decider :=
  [ fastEx2Dec, fastExWitnessDecider, evalExactDecider 3 12 67, pnfDecider ]

def ds14_exExEq_2 : List Decider :=
  [ fastEx2Dec, mulFactorDivDecider, unitSuccDecider, exExPosDecider
  , exExPosXSplitDecider, fastExWitnessDecider, pnfDecider ]

def ds14_exExEq_3 : List Decider :=
  [ fastEx2Dec, mulFactorDivDecider, exExPosDecider, exExPosXSplitDecider
  , quadSandwichDecider, multiVarModDecider, fastExWitnessDecider, pnfDecider ]

def ds14_exExEq_4 : List Decider :=
  [ fastEx2Dec, mulFactorDivDecider, exExPosDecider, exExPosXSplitDecider
  , exSuccDivSelfDecider, multiVarModDecider, fastExWitnessDecider, pnfDecider ]

def ds14_exExEq_5 : List Decider :=
  [ fastEx2Dec, mulFactorDivDecider, exExPosDecider
  , multiVarModDecider, fastExWitnessDecider, pnfDecider ]

end RayoFOA
