import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Bound12

/-!
# Additional Proven-Sound Pruning Rules (`PrunedEnum2`)

Builds on top of `PrunedEnum` without modifying it (keeping `Size3..Size11` cached).
Adds 4 high-leverage pruning rules proved sound for `boundedUnique k`:
1. Trivial existential equality: `∃y. y = t` or `∃y. t = y` (where `y ∉ t`) → always true (`0 = 0`, size 3).
2. Size-1 binding equality: `∃y. (y = t ∧ Q)` (where `t` is `0` or a variable, `y ∉ t`) → `Q[y := t]` (strictly smaller).
3. Scope tightening: `∃y. (A ∧ B)` where `y ∉ A` or `y ∉ B` → `A ∧ ∃y. B` or `(∃y. A) ∧ B` (same size, strictly smaller in `Formula.cmp`).
4. Consecutive existential canonicalization: `∃y1. ∃y2. g` where `swap01 g < g` in `Formula.cmp` → `∃y1. ∃y2. swap01 g` (same size, strictly smaller in `Formula.cmp`).
-/

namespace RayoFOA

/-! ## Variable swapping `k ↔ k+1` -/

def Term.swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) : Term d → Term d
  | .zero => .zero
  | .var i =>
    if i.val == k then .var ⟨k + 1, hk⟩
    else if i.val == k + 1 then .var ⟨k, by omega⟩
    else .var i
  | .succ t => .succ (t.swapAt k hk)
  | .add a b => .add (a.swapAt k hk) (b.swapAt k hk)
  | .mul a b => .mul (a.swapAt k hk) (b.swapAt k hk)

def Formula.swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) : Formula d → Formula d
  | .eq a b => .eq (a.swapAt k hk) (b.swapAt k hk)
  | .not f => .not (f.swapAt k hk)
  | .and a b => .and (a.swapAt k hk) (b.swapAt k hk)
  | .ex f => .ex (f.swapAt (k + 1) (by omega))

def swapEnv {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i =>
    if i.val == k then env ⟨k + 1, hk⟩
    else if i.val == k + 1 then env ⟨k, by omega⟩
    else env i

theorem Term.eval_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d)
    (env : Fin (d + 1) → Nat) :
    (t.swapAt k hk).eval env = t.eval (swapEnv k hk env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.swapAt]
    by_cases h1 : (i.val == k) = true
    · simp [h1, Term.eval, swapEnv]
    · by_cases h2 : (i.val == k + 1) = true
      · simp [h1, h2, Term.eval, swapEnv]
      · simp [h1, h2, Term.eval, swapEnv]
  | succ t ih => simp [Term.swapAt, Term.eval, ih]
  | add a b iha ihb => simp [Term.swapAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.eval, iha, ihb]

private theorem extendEnv_swapEnv {d : Nat} (k : Nat) (hk : k + 1 < d + 1)
    (v : Nat) (env : Fin (d + 1) → Nat) :
    extendEnv v (swapEnv k hk env) = swapEnv (k + 1) (by omega) (extendEnv v env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [extendEnv, swapEnv]
  | succ j =>
    simp only [extendEnv, swapEnv]
    by_cases h1 : j = k
    · subst h1; simp
    · by_cases h2 : j = k + 1
      · subst h2; simp
      · simp [h1, h2]

theorem Formula.eval_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d)
    (env : Fin (d + 1) → Nat) :
    (f.swapAt k hk).eval env ↔ f.eval (swapEnv k hk env) := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.eval, Term.eval_swapAt]
  | not f ih => simp [Formula.swapAt, Formula.eval, ih]
  | and a b iha ihb => simp [Formula.swapAt, Formula.eval, iha, ihb]
  | ex f ih =>
    simp only [Formula.swapAt, Formula.eval]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [extendEnv_swapEnv]
      exact (ih (k + 1) (by omega) (extendEnv v env)).mp hv
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [extendEnv_swapEnv] at hv
      exact (ih (k + 1) (by omega) (extendEnv v env)).mpr hv

theorem Formula.eval_ex_ex_swap01 {d : Nat} (g : Formula (d + 2)) (env : Fin (d + 1) → Nat) :
    (Formula.ex (Formula.ex (g.swapAt 0 (by omega)))).eval env ↔
    (Formula.ex (Formula.ex g)).eval env := by
  have henv : ∀ v1 v2, swapEnv 0 (by omega) (extendEnv v2 (extendEnv v1 env)) =
      extendEnv v1 (extendEnv v2 env) := by
    intro v1 v2
    funext ⟨i, hi⟩
    match i with
    | 0 => simp [extendEnv, swapEnv]
    | 1 => simp [extendEnv, swapEnv]
    | i + 2 => simp [extendEnv, swapEnv]
  simp only [Formula.eval]
  constructor
  · rintro ⟨v1, v2, h⟩
    rw [Formula.eval_swapAt, henv] at h
    exact ⟨v2, v1, h⟩
  · rintro ⟨v1, v2, h⟩
    refine ⟨v2, v1, ?_⟩
    rw [Formula.eval_swapAt, henv]
    exact h

theorem Term.size_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).size = t.size := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ t ih => simp [Term.swapAt, Term.size, ih]
  | add a b iha ihb => simp [Term.swapAt, Term.size, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.size, iha, ihb]

theorem Formula.size_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).size = f.size := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.size, Term.size_swapAt]
  | not f ih => simp [Formula.swapAt, Formula.size, ih]
  | and a b iha ihb => simp [Formula.swapAt, Formula.size, iha, ihb]
  | ex f ih => simp [Formula.swapAt, Formula.size, ih]

/-! ## Pruning predicate `hasPrunable` -/

def Term.isSize1 {d : Nat} : Term d → Bool
  | .zero | .var _ => true
  | _ => false

def Term.isVar0 {d : Nat} : Term (d + 1) → Bool
  | .var ⟨0, _⟩ => true
  | _ => false

def Formula.isTrivialExEq {d : Nat} : Formula (d + 1) → Bool
  | .eq a b =>
    (a.isVar0 && !b.usesVarAt 0) ||
    (b.isVar0 && !a.usesVarAt 0)
  | _ => false

def Formula.isSize1Var0Eq {d : Nat} : Formula (d + 1) → Bool
  | .eq a b =>
    (a.isVar0 && b.isSize1 && !b.usesVarAt 0) ||
    (b.isVar0 && a.isSize1 && !a.usesVarAt 0)
  | _ => false

/-- Returns `true` if `f` contains a prunable subformula (trivial `∃y. y = t`,
    size-1 binding `∃y. (y = t ∧ Q)`, un-tightened `∃y. (A ∧ B)`, or
    non-canonical `∃y1. ∃y2. g` with `swap01 g < g`). -/
def Formula.hasPrunable : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasPrunable
  | _, .and a b => a.hasPrunable || b.hasPrunable
  | _, .ex f =>
    if f.isTrivialExEq then true
    else match f with
    | .and a b =>
      if !a.usesVarAt 0 || !b.usesVarAt 0 then true
      else if a.isSize1Var0Eq || b.isSize1Var0Eq then true
      else f.hasPrunable
    | .ex g =>
      if (g.swapAt 0 (by omega)).cmp g == .lt then true
      else f.hasPrunable
    | _ => f.hasPrunable

/-- Pruned enumeration v2: filters `enumPrunedExact n` by `!hasPrunable`. -/
def enumPruned2Exact (n : Nat) : List (Formula 0) :=
  (enumPrunedExact n).filter (fun f => !f.hasPrunable)

end RayoFOA
