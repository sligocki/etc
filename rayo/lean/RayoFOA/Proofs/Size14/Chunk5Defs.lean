import RayoFOA.Proofs.Size14.Chunk4a1
import RayoFOA.Proofs.Size14.ConstructorSplit

/-!
# Shared Decider Lists for Size 14 `Chunk5` (`ex(eq)`)

Uses a closure-free pure-`Nat` evaluator `evalT1` (`fastEx1Dec`) to find small
witnesses `x, y ∈ {0..4}` FIRST without `extendEnv` or `Term.subst` overhead,
placing `fastExWitnessDecider`, `diophDecider 67`, and `pnfDecider` LAST.
-/

namespace RayoFOA

def evalT1 (y x : Nat) : Term 1 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y
  | .var ⟨1, _⟩ => x
  | .succ t => evalT1 y x t + 1
  | .add a b => evalT1 y x a + evalT1 y x b
  | .mul a b => evalT1 y x a * evalT1 y x b

theorem evalT1_eq (y x : Nat) (t : Term 1) :
    evalT1 y x t = t.eval (extendEnv y (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
  | succ t ih => simp [evalT1, Term.eval, ih]
  | add a b iha ihb => simp [evalT1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT1, Term.eval, iha, ihb]

private def checkEq1 (a b : Term 1) (x y : Nat) : Bool :=
  evalT1 y x a == evalT1 y x b

private theorem checkEq1_sound (a b : Term 1) (x y : Nat)
    (h : checkEq1 a b x y = true) :
    Sat (.ex (.eq a b)) x := by
  simp only [checkEq1, beq_iff_eq, evalT1_eq] at h
  exact ⟨y, h⟩

private def satAtEx1 (a b : Term 1) (x : Nat) : Bool :=
  checkEq1 a b x 0 || checkEq1 a b x 1 || checkEq1 a b x 2 ||
  checkEq1 a b x 3 || checkEq1 a b x 4

private theorem satAtEx1_sound (a b : Term 1) (x : Nat) (h : satAtEx1 a b x = true) :
    Sat (.ex (.eq a b)) x := by
  unfold satAtEx1 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h <;>
    exact checkEq1_sound a b x _ h

private def verdictFastEx1 : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if satAtEx1 a b 0 then .witness 0
    else if satAtEx1 a b 1 then .witness 1
    else if satAtEx1 a b 2 then .witness 2
    else if satAtEx1 a b 3 then .witness 3
    else if satAtEx1 a b 4 then .witness 4
    else .unknown
  | _ => .unknown

private theorem verdictFastEx1_sound (φ : Formula 0) : (verdictFastEx1 φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictFastEx1]
    split
    · rename_i h; exact satAtEx1_sound a b 0 h
    · split
      · rename_i h; exact satAtEx1_sound a b 1 h
      · split
        · rename_i h; exact satAtEx1_sound a b 2 h
        · split
          · rename_i h; exact satAtEx1_sound a b 3 h
          · split
            · rename_i h; exact satAtEx1_sound a b 4 h
            · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) =>
    trivial

def fastEx1Dec : Decider := ⟨verdictFastEx1, verdictFastEx1_sound⟩

private def termGeVar1 (i : Fin 2) : Term 1 → Bool
  | .zero => false
  | .var j => j == i
  | .succ t => termGeVar1 i t
  | .add a b => termGeVar1 i a || termGeVar1 i b
  | .mul a b => (termGeVar1 i a && termGe1 b) || (termGeVar1 i b && termGe1 a)
where
  termGe1 : Term 1 → Bool
    | .succ _ => true
    | .add a b => termGe1 a || termGe1 b
    | .mul a b => termGe1 a && termGe1 b
    | _ => false

private theorem termGe1_sound (t : Term 1) (h : termGeVar1.termGe1 t = true) (env : Fin 2 → Nat) :
    1 ≤ t.eval env := by
  induction t with
  | zero | var _ => simp [termGeVar1.termGe1] at h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [termGeVar1.termGe1, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar1.termGe1, Bool.and_eq_true] at h
    simp only [Term.eval]
    exact Nat.mul_le_mul (iha h.1) (ihb h.2)

private theorem termGeVar1_sound (i : Fin 2) (t : Term 1) (h : termGeVar1 i t = true)
    (env : Fin 2 → Nat) : env i ≤ t.eval env := by
  induction t with
  | zero => simp [termGeVar1] at h
  | var j =>
    simp only [termGeVar1, beq_iff_eq] at h
    subst h; exact Nat.le_refl _
  | succ u ih =>
    simp only [termGeVar1] at h
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVar1, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar1, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha; have h2 := termGe1_sound b hb env
      calc env i = env i * 1 := (Nat.mul_one _).symm
        _ ≤ a.eval env * b.eval env := Nat.mul_le_mul h1 h2
    · have h1 := ihb hb; have h2 := termGe1_sound a ha env
      calc env i = 1 * env i := (Nat.one_mul _).symm
        _ ≤ a.eval env * b.eval env := Nat.mul_le_mul h2 h1

private def verdictEx1Mono : Formula 0 → Verdict
  | .ex (.eq (.var i) (.succ t)) =>
    if termGeVar1 i t then .unsat else .unknown
  | .ex (.eq (.succ t) (.var i)) =>
    if termGeVar1 i t then .unsat else .unknown
  | _ => .unknown

private theorem verdictEx1Mono_sound (φ : Formula 0) : (verdictEx1Mono φ).Holds φ := by
  match φ with
  | .ex (.eq (.var i) (.succ t)) =>
    simp only [verdictEx1Mono]
    split
    · rename_i h
      intro x ⟨y, heq⟩
      simp only [Formula.eval, Term.eval] at heq
      have := termGeVar1_sound i t h (extendEnv y (fun _ => x))
      omega
    · trivial
  | .ex (.eq (.succ t) (.var i)) =>
    simp only [verdictEx1Mono]
    split
    · rename_i h
      intro x ⟨y, heq⟩
      simp only [Formula.eval, Term.eval] at heq
      have := termGeVar1_sound i t h (extendEnv y (fun _ => x))
      omega
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.not _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.eq .zero _) | .ex (.eq (.add _ _) _) | .ex (.eq (.mul _ _) _)
  | .ex (.eq (.var _) .zero) | .ex (.eq (.var _) (.var _))
  | .ex (.eq (.var _) (.add _ _)) | .ex (.eq (.var _) (.mul _ _))
  | .ex (.eq (.succ _) .zero) | .ex (.eq (.succ _) (.succ _))
  | .ex (.eq (.succ _) (.add _ _)) | .ex (.eq (.succ _) (.mul _ _)) =>
    trivial

def ex1MonoDec : Decider := ⟨verdictEx1Mono, verdictEx1Mono_sound⟩

def ds14_c5_1 : List Decider :=
  [ fastEx1Dec, ex1MonoDec, exLinY1WitnessDecider 67, fastExWitnessDecider, pnfDecider ]

def ds14_c5_2 : List Decider :=
  [ fastEx1Dec, ex1MonoDec, bivDivRefuteDecider, exLinY1WitnessDecider 67, bivModExtDecider
  , unitSuccDecider, exBivBoundDecider 67, fastExWitnessDecider, diophDecider 67, pnfDecider ]

def ds14_c5_36 : List Decider :=
  [ fastEx1Dec, ex1MonoDec, bivDivRefuteDecider, exLinY1WitnessDecider 67, bivModExtDecider
  , unitSuccDecider, exBivBoundDecider 67, quadSandwichDecider, conicDiscDecider
  , fastExWitnessDecider, diophDecider 67, evalExactDecider 3 12 67, pnfDecider ]

end RayoFOA
