import RayoFOA.Proofs.Size14.Chunk4b

/-!
# Size 14 Chunk 4b Proofs: `not(ex(ex(and|not|ex)))` (49/49 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

theorem s14_notExExAnd_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapEx (s14AndsAt 2 10 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExAnd_4_eq] at h
  simp only [s14_notExExAnd_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [0] `¬∃y1.∃y2.(y2=y1+1 ∧ ∃y3.y2=y3+x)`
    exact bound14_of_unsat fun x h => h ⟨x, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, 1, by omega⟩⟩
  · -- [1] `¬∃y1.∃y2.(y1=y2+1 ∧ y2≠x²)`
    exact bound14_of_unsat fun x h => h ⟨x * x + 2, x * x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · -- [2] `¬∃y1.∃y2.(y1=y2+1 ∧ x≠y2+y2)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · -- [3] `¬∃y1.∃y2.(y1=y2+1 ∧ x≠y2*y2)`
    exact bound14_of_unsat fun x h => h ⟨x + 3, x + 2, by
      simp only [Formula.eval, Term.eval, extendEnv]
      refine ⟨trivial, fun heq => ?_⟩
      have := Nat.mul_le_mul (show 2 ≤ x + 2 by omega) (Nat.le_refl (x + 2)); omega⟩
  · -- [4] `¬∃y1.∃y2.(y1=y2+1 ∧ x≠y2*y1)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, x + 1, by
      simp only [Formula.eval, Term.eval, extendEnv]
      refine ⟨trivial, fun heq => ?_⟩
      have := Nat.mul_le_mul (Nat.le_refl (x + 1)) (show 2 ≤ x + 2 by omega); omega⟩
  · -- [5] `¬∃y1.∃y2.(y1=y2+1 ∧ y2+1≠x+1)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · -- [6] `¬∃y1.∃y2.(0≠y2 ∧ x=y1*(y2+1))` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    cases y1 with
    | zero => omega
    | succ k => have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show 2 ≤ y2 + 1 by omega); omega
  · -- [7] `¬∃y1.∃y2.(y2≠y1 ∧ x+1=y2*y1)` -> witness `x = 0`
    refine bound14_of_witness 0 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    match y1, y2 with
    | 0, _ | _, 0 => omega
    | 1, 1 => exact hne rfl
    | k + 2, m + 1 => have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (show 2 ≤ k + 2 by omega); omega
    | k + 1, m + 2 => have := Nat.mul_le_mul (show 2 ≤ m + 2 by omega) (show 1 ≤ k + 1 by omega); omega
  · -- [8] `¬∃y1.∃y2.(y2≠x ∧ y2=y2*y1+1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    cases y1 with
    | zero => omega
    | succ k => have := Nat.mul_le_mul (Nat.le_refl y2) (show 1 ≤ k + 1 by omega); simp only [Nat.mul_one] at this; omega
  · -- [9] `¬∃y1.∃y2.(y2≠x ∧ y2=y1*(y2+1))` -> witness `x = 0`
    refine bound14_of_witness 0 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    cases y1 with
    | zero => omega
    | succ k => have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (Nat.le_refl (y2 + 1)); simp only [Nat.one_mul] at this; omega
  · -- [10]..[15] `¬∃y1.∃y2.(y2≠x ∧ y1=...)`
    exact bound14_of_unsat fun x h => h ⟨x + 4, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) + (x + 1) + 1, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) * (x + 1) + 1, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) + x + 1, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) * (x + 2), x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) * (x + 1), x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [16] `¬∃y1.∃y2.(y2≠x ∧ 1=y2+y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
    | succ _ => exact h ⟨1, 0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [17] `¬∃y1.∃y2.(y2≠x ∧ 1=y2*y1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    match y1, y2 with
    | 0, _ | _, 0 => omega
    | 1, 1 => exact hne rfl
    | k + 2, m + 1 => have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (show 2 ≤ k + 2 by omega); omega
    | k + 1, m + 2 => have := Nat.mul_le_mul (show 2 ≤ m + 2 by omega) (show 1 ≤ k + 1 by omega); omega
  · -- [18] `¬∃y1.∃y2.(y2≠x ∧ y2+1=y2*y1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    match y2, y1 with
    | 0, _ | _, 0 | _, 1 => omega
    | 1, _ => exact hne rfl
    | k + 2, m + 2 => have := Nat.mul_le_mul (Nat.le_refl (k + 2)) (show 2 ≤ m + 2 by omega); omega
  · -- [19] `¬∃y1.∃y2.(y2≠x ∧ y2+1=y1+y1)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨2, 3, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
    · exact h ⟨1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, trivial⟩⟩
  · -- [20] `¬∃y1.∃y2.(y2≠x ∧ y2+1=y1*y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨2, 3, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
    | succ _ => exact h ⟨1, 0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [21] `¬∃y1.∃y2.(y2≠x ∧ y1+1=y2+2)`
    exact bound14_of_unsat fun x h => h ⟨x + 2, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · -- [22] `¬∃y1.∃y2.(y2≠x ∧ y1+1=y2+y2)`
    exact bound14_of_unsat fun x h => h ⟨x + x + 1, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩
  · -- [23] `¬∃y1.∃y2.(y2≠x ∧ y1+1=y2*y2)`
    refine bound14_of_unsat fun x h => ?_
    by_cases hx : x = 1
    · subst hx; exact h ⟨3, 2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
    · exact h ⟨0, 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨Ne.symm hx, trivial⟩⟩
  · -- [24] `¬∃y1.∃y2.(y2≠x ∧ y1+1=y2*y1)` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, y2, hne, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hne heq
    match y1, y2 with
    | 0, _ | _, 0 | _, 1 => omega
    | 1, _ => omega
    | k + 2, m + 2 => have := Nat.mul_le_mul (show 2 ≤ m + 2 by omega) (Nat.le_refl (k + 2)); omega
  · -- [25] `¬∃y1.∃y2.(y2≠x ∧ y1+1=y2+x)`
    exact bound14_of_unsat fun x h => h ⟨x + x, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩
  · -- [26] `¬∃y1.∃y2.(y2≠x ∧ y1≠y2*y1)`
    exact bound14_of_unsat fun x h => h ⟨1, x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩

theorem s14_notExExAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapEx (s14AndsAt 2 10 5))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExAnd_5_eq] at h
  simp only [s14_notExExAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  · -- [0] `¬∃y1.∃y2.(y2=y2*x ∧ x=y2*y1)` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, y2, h1, h2⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have : y2 = 0 := by omega
    subst this; omega
  · -- [1] `¬∃y1.∃y2.(y2=y1+x ∧ y2=x*x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, trivial⟩⟩
    | succ k =>
      exact h ⟨k * (k + 1), (k + 1) * (k + 1), by
        simp only [Formula.eval, Term.eval, extendEnv]
        exact ⟨by rw [Nat.add_mul, Nat.one_mul], trivial⟩⟩
  · -- [2] `¬∃y1.∃y2.(y2=y1+x ∧ y2≠1)`
    exact bound14_of_unsat fun x h => h ⟨2, x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩
  · -- [3] `¬∃y1.∃y2.(y2=y1+x ∧ ∃y3.y2=y3+1)`
    exact bound14_of_unsat fun x h => h ⟨1, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, x, rfl⟩⟩
  · -- [4]..[9] `¬∃y1.∃y2.(y1=... ∧ ...)`
    exact bound14_of_unsat fun x h => h ⟨x + 3, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) + (x + 1), x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) * (x + 1), x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) + x, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) + x, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, x, rfl⟩⟩
  · exact bound14_of_unsat fun x h => h ⟨(x + 1) * x, x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, by omega⟩⟩
  · -- [10] `¬∃y1.∃y2.(x=y2+y1 ∧ x=y2*y1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, y2, h1, h2⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match y1, y2 with
    | 0, _ | _, 0 => omega
    | _ + 1, _ + 1 => omega
  · -- [11] `¬∃y1.∃y2.(x=y2+y1 ∧ x=y2*x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, trivial⟩⟩
    | succ k => exact h ⟨k, 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, by omega⟩⟩
  · -- [12] `¬∃y1.∃y2.(x=y2+y1 ∧ ∃y3.y2=y3+1)` -> witness `x = 0`
    refine bound14_of_witness 0 (by omega) ?_
    rintro ⟨y1, y2, h1, ⟨y3, h2⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- [13] `¬∃y1.∃y2.(x=y2*y1 ∧ y2+1=y1+1)` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, y2, h1, h2⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have : y2 = y1 := by omega
    subst this
    match y2 with
    | 0 | 1 => omega
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
  · -- [14] `¬∃y1.∃y2.(x=y2*y1 ∧ y2≠1)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) ?_
    rintro ⟨y1, y2, h1, h2⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match y1, y2 with
    | 0, _ | _, 0 => omega
    | _, 1 => exact h2 rfl
    | k + 1, m + 2 => have := Nat.mul_le_mul (show 2 ≤ m + 2 by omega) (show 1 ≤ k + 1 by omega); omega

theorem s14_notExExNot_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExNot .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14WrapNot (enumPrunedFormulas 2 9)))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExNot_eq] at h
  simp only [s14_notExExNot_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [0] `∀y1.∀y2. y2+y1 = y1+(y2+x)` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; omega)
  · -- [1] `∀y1.∀y2. y2+y1 = y1+(y2*x)` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; omega)
  · -- [2] `∀y1.∀y2. y2*y1 = y1*(y2+x)` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.add_zero, Nat.mul_comm])
  · -- [3] `∀y1.∀y2. y2*y1 = y1*(y2*x)` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_one, Nat.mul_comm])
  · -- [4] `∀y1.∀y2. ∃y3. y3+x ≠ y2*y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [5] `∀y1.∀y2. ∃y3. y3*x ≠ y2*y1` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [6] `∀y1.∀y2. ∃y3. ¬(y3=y2 ∧ y1=x)` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩

end RayoFOA
