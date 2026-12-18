import RayoFOA.Defs
import RayoFOA.Deciders.Verdict

/-!
# Decider 1: Free Variable Absence (`FreeVar`)

If the top-level free variable `x` (`Fin.last d` at binder depth `d`) does not
occur in `φ`, then `φ.eval` is independent of `x`, so `Sat φ m ↔ Sat φ (m + 1)`.
Hence `φ` can never have a unique solution.
-/

namespace RayoFOA

/-- Returns `true` iff `Fin.last d` (the top-level free variable `x`) occurs in `t`. -/
def Term.usesFreeVar {d : Nat} : Term d → Bool
  | .zero    => false
  | .var i   => i.val == d
  | .succ t  => t.usesFreeVar
  | .add a b => a.usesFreeVar || b.usesFreeVar
  | .mul a b => a.usesFreeVar || b.usesFreeVar

/-- Returns `true` iff `Fin.last d` (the top-level free variable `x`) occurs in `φ`. -/
def Formula.usesFreeVar {d : Nat} : Formula d → Bool
  | .eq a b  => a.usesFreeVar || b.usesFreeVar
  | .not f   => f.usesFreeVar
  | .and a b => a.usesFreeVar || b.usesFreeVar
  | .ex f    => f.usesFreeVar

/-- Two environments at depth `d` agree on all bound variables (`i.val < d`). -/
def AgreeBound {d : Nat} (env1 env2 : Fin (d + 1) → Nat) : Prop :=
  ∀ i : Fin (d + 1), i.val < d → env1 i = env2 i

private theorem extendEnv_agreeBound {d : Nat} (v : Nat)
    {env1 env2 : Fin (d + 1) → Nat} (h : AgreeBound env1 env2) :
    AgreeBound (extendEnv v env1) (extendEnv v env2) := by
  intro ⟨idx, hlt⟩ hlt_d
  cases idx with
  | zero => rfl
  | succ j =>
    simp [extendEnv]
    exact h ⟨j, Nat.lt_of_succ_lt_succ hlt⟩ (Nat.lt_of_succ_lt_succ hlt_d)

theorem Term.eval_eq_of_not_usesFreeVar {d : Nat} (t : Term d)
    {env1 env2 : Fin (d + 1) → Nat} (h_agree : AgreeBound env1 env2)
    (h_no : t.usesFreeVar = false) :
    t.eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp [Term.usesFreeVar] at h_no
    have hlt : i.val < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h_no
    exact h_agree i hlt
  | succ t ih =>
    simp [Term.eval, ih h_no]
  | add a b iha ihb =>
    simp [Term.usesFreeVar, Bool.or_eq_false_iff] at h_no
    simp [Term.eval, iha h_no.1, ihb h_no.2]
  | mul a b iha ihb =>
    simp [Term.usesFreeVar, Bool.or_eq_false_iff] at h_no
    simp [Term.eval, iha h_no.1, ihb h_no.2]

theorem Formula.eval_iff_of_not_usesFreeVar {d : Nat} (φ : Formula d)
    {env1 env2 : Fin (d + 1) → Nat} (h_agree : AgreeBound env1 env2)
    (h_no : φ.usesFreeVar = false) :
    φ.eval env1 ↔ φ.eval env2 := by
  induction φ with
  | eq a b =>
    simp [Formula.usesFreeVar, Bool.or_eq_false_iff] at h_no
    simp [Formula.eval, a.eval_eq_of_not_usesFreeVar h_agree h_no.1,
          b.eval_eq_of_not_usesFreeVar h_agree h_no.2]
  | not f ih =>
    simp [Formula.eval, ih h_agree h_no]
  | and a b iha ihb =>
    simp [Formula.usesFreeVar, Bool.or_eq_false_iff] at h_no
    simp [Formula.eval, iha h_agree h_no.1, ihb h_agree h_no.2]
  | ex f ih =>
    simp only [Formula.eval]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (ih (extendEnv_agreeBound v h_agree) h_no).mp hv⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, (ih (extendEnv_agreeBound v h_agree) h_no).mpr hv⟩

/-- Decider: returns `true` if `φ` does not use the free variable `x`. -/
def decideNoFreeVar (φ : Formula 0) : Bool :=
  !φ.usesFreeVar

theorem decideNoFreeVar_sound (φ : Formula 0) (h : decideNoFreeVar φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  simp [decideNoFreeVar] at h
  intro m ⟨hm, huniq⟩
  have h_agree : AgreeBound (d := 0) (fun _ => m) (fun _ => m + 1) := by
    intro i hi; omega
  have hiff := φ.eval_iff_of_not_usesFreeVar h_agree h
  have hm1 : Sat φ (m + 1) := hiff.mp hm
  have heq : m + 1 = m := huniq (m + 1) hm1
  omega

/-- Verdict decider: if `φ` does not use `x`, it is constant in `x` (`constSat`). -/
def verdictNoFreeVar (φ : Formula 0) : Verdict :=
  if !φ.usesFreeVar then .constSat else .unknown

theorem verdictNoFreeVar_sound (φ : Formula 0) : (verdictNoFreeVar φ).Holds φ := by
  unfold verdictNoFreeVar
  cases hf : φ.usesFreeVar with
  | true => simp [Verdict.Holds, Verdict.HoldsP]
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Verdict.Holds, Verdict.HoldsP]
    intro m
    have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
      intro i hi; exfalso; omega
    exact Formula.eval_iff_of_not_usesFreeVar φ hagree hf

def freeVarDecider : Decider := ⟨verdictNoFreeVar, verdictNoFreeVar_sound⟩

end RayoFOA
