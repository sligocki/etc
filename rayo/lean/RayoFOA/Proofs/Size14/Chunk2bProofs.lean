import RayoFOA.Proofs.Size14.Chunk2b

/-!
# Size 14 Chunk 2b Proofs: `not(ex(and))` (40/40 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

theorem s14_notExAnd_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExAnd .both 67 (s14WrapNot (s14WrapEx (s14AndsAt 1 11 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExAnd_4_eq] at h
  simp only [s14_notExAnd_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [0] `¬∃y1.(0≠y1 ∧ y1+1=x+3)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [1] `¬∃y1.(0≠y1 ∧ y1*x=x*x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
    | succ k => exact h ⟨k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [2] `¬∃y1.(y1≠x ∧ y1+1=x+3)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [3] `¬∃y1.(y1≠x ∧ y1+y1=y1*y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [4] `¬∃y1.(y1≠x ∧ y1≠y1*x+1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩
  · -- [5] `¬∃y1.(y1≠x ∧ ¬∃y2.y1=y2+2)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, fun ⟨y2, hy2⟩ => by omega⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, fun ⟨y2, hy2⟩ => by omega⟩⟩
  · -- [6] `¬∃y1.(y1≠x ∧ ¬∃y2.y1=y2+y2)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨3, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, fun ⟨y2, hy2⟩ => by omega⟩⟩
    · exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, fun ⟨y2, hy2⟩ => by omega⟩⟩
  · -- [7] `¬∃y1.(y1≠x ∧ ¬∃y2.y1=y2*y2)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 2
    · subst hx; exact h ⟨3, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, fun ⟨y, hy⟩ => by match y with | 0 | 1 | 2 => omega | k + 3 => have := Nat.mul_le_mul (show 3 ≤ k + 3 by omega) (show 3 ≤ k + 3 by omega); omega⟩⟩
    · exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, fun ⟨y, hy⟩ => by match y with | 0 | 1 => omega | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega⟩⟩
  · -- [8] `¬∃y1.(y1≠x ∧ ∃y2.y1=y2*y2+1)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, rfl⟩⟩
    · exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, 0, rfl⟩⟩
  · -- [9] `¬∃y1.(y1≠x ∧ ∃y2.y1=y2*(y2+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, rfl⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 0, rfl⟩⟩
  · -- [10] `¬∃y1.(y1≠x ∧ ∃y2.x=y2*(y1+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 0, rfl⟩⟩
    | succ k => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, k + 1, by omega⟩⟩
  · -- [11] `¬∃y1.(y1≠x ∧ ∃y2.1=y2+y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 0, rfl⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, rfl⟩⟩
  · -- [12] `¬∃y1.(y1≠x ∧ ∃y2.y2+1=y1+y1)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 3, rfl⟩⟩
    · exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, 1, rfl⟩⟩
  · -- [13] `¬∃y1.(y1≠x ∧ ∃y2.y2+1=y1*y1)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 3, rfl⟩⟩
    · exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, 0, rfl⟩⟩
  · -- [14] `¬∃y1.(y1≠x ∧ ∃y2.y2+1=y1+x)`
    exact bound14_of_unsat fun x h => h ⟨x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, x + x, by omega⟩⟩
  · -- [15] `¬∃y1.(y1≠x ∧ ∃y2.y1+1=y2*y2)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨3, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 2, rfl⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, rfl⟩⟩
  · -- [16] `¬∃y1.(y1≠x ∧ ∃y2.y1+1=y2*y1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, hne, ⟨y2, heq⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    match y1, y2 with
    | 0, _ => omega
    | 1, _ => exact hne rfl
    | k + 2, 0 => omega
    | k + 2, 1 => omega
    | k + 2, m + 2 =>
      have := Nat.mul_le_mul (show 2 ≤ m + 2 by omega) (show k + 2 ≤ k + 2 by omega); omega
  · -- [17] `¬∃y1.(y1≠x ∧ ∃y2.y2≠y2*y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, by omega⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, by omega⟩⟩
  · -- [18] `¬∃y1.(y1≠x ∧ ∃y2.y2≠y1*x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, by omega⟩⟩
    | succ _ => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, by omega⟩⟩

theorem s14_notExAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExAnd .both 67 (s14WrapNot (s14WrapEx (s14AndsAt 1 11 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExAnd_5_eq] at h
  simp only [s14_notExAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [0] `¬∃y1.(y1=y1*y1 ∧ ∃y2.y1=y2+x)` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, heq, ⟨y2, hadd⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq hadd
    match y1 with
    | 0 | 1 => omega
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show k + 2 ≤ k + 2 by omega); omega
  · -- [1] `¬∃y1.(x=y1*x ∧ ¬∃y2.y1=y2+1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, heq, hno⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq hno
    cases y1 with
    | zero => omega
    | succ k => exact hno ⟨k, rfl⟩
  · -- [2] `¬∃y1.(x=y1*x ∧ ∃y2.x=y2+y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, 0, rfl⟩⟩
    | succ k => exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, k, by omega⟩⟩
  · -- [3] `¬∃y1.(y1+1=x+1 ∧ ¬∃y2.y1=y2+1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, heq, hno⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq hno
    exact hno ⟨0, by omega⟩
  · -- [4] `¬∃y1.(y1+1=x+1 ∧ ∃y2.y1=y2*y2)` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, heq, ⟨y2, hsq⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq hsq
    match y2 with
    | 0 | 1 => omega
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
  · -- [5] `¬∃y1.(y1≠1 ∧ ∃y2.y1=y2+x)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 2, by omega⟩⟩
  · -- [6] `¬∃y1.(x≠y1+1 ∧ ¬∃y2.y1=y2+1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, hne, hno⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne hno
    cases y1 with
    | zero => exact hne rfl
    | succ k => exact hno ⟨k, rfl⟩
  · -- [7] `¬∃y1.(x≠y1+1 ∧ ∃y2.y1=y2+y2)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, rfl⟩⟩
    · exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨hx, 0, rfl⟩⟩
  · -- [8] `¬∃y1.(x≠y1+1 ∧ ∃y2.y1=y2*y2)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 1, rfl⟩⟩
    · exact h ⟨0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨hx, 0, rfl⟩⟩
  · -- [9] `¬∃y1.(∃y2.y1=y2+1 ∧ 0=y1*(x+1))` -> witness `x = 0`
    refine bound14_of_witness 0 (by omega) ?_
    rintro ⟨y1, ⟨y2, hy1⟩, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 heq; omega
  · -- [10] `¬∃y1.(∃y2.y1=y2+1 ∧ y1=y1*(x+1))` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, ⟨y2, hy1⟩, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 heq; omega
  · -- [11] `¬∃y1.(∃y2.y1=y2+1 ∧ x=x*(y1+1))` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, ⟨y2, hy1⟩, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 heq; omega
  · -- [12] `¬∃y1.(∃y2.y1=y2+1 ∧ x+1=y1+x)`
    exact bound14_of_unsat fun x h => h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨0, rfl⟩, by omega⟩⟩
  · -- [13] `¬∃y1.(∃y2.y1=y2+1 ∧ y1≠x+x)`
    exact bound14_of_unsat fun x h => h ⟨x + x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨x + x, rfl⟩, by omega⟩⟩
  · -- [14] `¬∃y1.(∃y2.y1=y2+1 ∧ y1≠x*x)`
    exact bound14_of_unsat fun x h => h ⟨x * x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨x * x, rfl⟩, by omega⟩⟩
  · -- [15] `¬∃y1.(∃y2.y1=y2+1 ∧ ∃y2.y1=y2+x)`
    exact bound14_of_unsat fun x h => h ⟨x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨x, rfl⟩, 1, by omega⟩⟩
  · -- [16] `¬∃y1.(∃y2.y1=y2+1 ∧ ∃y2.y1=y2*x)` -> witness `x = 0`
    refine bound14_of_witness 0 (by omega) ?_
    rintro ⟨y1, ⟨y2, hy1⟩, ⟨y3, hmul⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hmul; omega
  · -- [17] `¬∃y1.(∃y2.y1=y2+1 ∧ ∃y2.x=y2+y1)` -> witness `x = 0`
    refine bound14_of_witness 0 (by omega) ?_
    rintro ⟨y1, ⟨y2, hy1⟩, ⟨y3, hadd⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hadd; omega
  · -- [18] `¬∃y1.(∃y2.y2≠y1 ∧ x+1=y1+x)`
    exact bound14_of_unsat fun x h => h ⟨1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨0, by omega⟩, by omega⟩⟩
  · -- [19] `¬∃y1.(∃y2.y2≠y1 ∧ y1≠x+x)`
    exact bound14_of_unsat fun x h => h ⟨x + x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨0, by omega⟩, by omega⟩⟩
  · -- [20] `¬∃y1.(∃y2.y2≠y1 ∧ y1≠x*x)`
    exact bound14_of_unsat fun x h => h ⟨x * x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨⟨0, by omega⟩, by omega⟩⟩

end RayoFOA
