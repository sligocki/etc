import RayoFOA.Proofs.Size14.Chunk7b1
import RayoFOA.Proofs.Size14.Chunk7b2
import RayoFOA.Proofs.Size14.Chunk7b3

/-!
# Size 14 Chunk 7b Proofs: `ex(not(and))` & `ex(not(ex(and|not|ex)))` (46/46 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

theorem s14_exNotAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exNotAnd .both 67 (s14WrapEx (s14WrapNot (s14AndsAt 1 11 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exNotAnd_5_eq] at h
  simp only [s14_exNotAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, x, by simp only [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound14_of_unsat fun _ ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

theorem s14_exNotExAnd_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exNotExAnd .both 67 (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 2 10 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exNotExAnd_4_eq] at h
  simp only [s14_exNotExAnd_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_witness 2 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, h1, ⟨y3, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; subst h1; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨2, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, h1, ⟨y3, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; subst h1; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨y1 + x * x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨y1 + x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, y1 + 1, by omega⟩⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · refine bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, h1, ⟨y3, h2⟩⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match y2, y3 with
    | 0, _ | _, 0 => omega
    | 1, _ => exact h1 rfl
    | k + 2, m + 1 => have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (show 2 ≤ k + 2 by omega); omega
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨x + y1 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨x + y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, x + 1, by omega⟩⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · refine bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, h1, ⟨y3, h2⟩⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match y2, y3 with
    | 0, _ | _, 0 => omega
    | 1, _ => exact h1 rfl
    | k + 2, m + 1 => have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (show 2 ≤ k + 2 by omega); omega

theorem s14_exNotExAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exNotExAnd .both 67 (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 2 10 5))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exNotExAnd_5_eq] at h
  simp only [s14_exNotExAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨y1 + x, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, y1 + x + 1, by omega⟩⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨y1 * x, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, y1 * x + 1, by omega⟩⟩

theorem s14_exNotExNot_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exNotExNot .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14WrapNot (enumPrunedFormulas 2 9)))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exNotExNot_eq] at h
  simp only [s14_exNotExNot_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `∃y1. ∀y2. ∃y3. y1+1 = x*(y3+y2)`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => h ⟨y1 + 2, fun ⟨y3, heq⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    cases x with
    | zero => omega
    | succ k => have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show y1 + 2 ≤ y3 + (y1 + 2) by omega); omega
  · exact bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound14_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound14_of_unsat fun _ ⟨_, h⟩ => h ⟨2, fun ⟨_, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h2; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨0, fun ⟨y2, hno⟩ => hno ⟨rfl, y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩

theorem s14_exNotExEx_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exNotExEx .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14WrapEx (enumPrunedFormulas 3 9)))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exNotExEx_eq] at h
  simp only [s14_exNotExEx_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y3+y1 = x+y3*y2`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    by_cases hle : x ≤ y1
    · exact h ⟨y1 - x + 1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact h ⟨0, x - y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y3+x = y1+y3*y2`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    by_cases hle : y1 ≤ x
    · exact h ⟨x - y1 + 1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact h ⟨0, y1 - x, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y2+y1 = x+y3*y2`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    by_cases hle : x ≤ y1
    · exact h ⟨1, y1 - x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact h ⟨x - y1, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y2+x = y1+y3*y2`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    by_cases hle : y1 ≤ x
    · exact h ⟨1, x - y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact h ⟨y1 - x, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y1+x = y3*(y3+y2)`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    cases hsum : y1 + x with
    | zero => exact h ⟨0, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    | succ k => exact h ⟨k, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y1+x = y2*(y3+y2)`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    cases hsum : y1 + x with
    | zero => exact h ⟨0, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    | succ k => exact h ⟨1, k, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y1*x = y3*(y3+y2)`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    cases hprod : y1 * x with
    | zero => exact h ⟨0, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    | succ k => exact h ⟨k, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- `y1*x = y2*(y3+y2)`
    refine bound14_of_unsat fun x ⟨y1, h⟩ => ?_
    cases hprod : y1 * x with
    | zero => exact h ⟨0, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    | succ k => exact h ⟨1, k, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

end RayoFOA
