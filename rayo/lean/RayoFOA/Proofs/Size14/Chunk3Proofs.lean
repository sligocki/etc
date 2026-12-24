import RayoFOA.Proofs.Size14.Chunk3b

/-!
# Size 14 Chunk 3 Proofs: `not(ex(not(...)))` (30/30 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

theorem s14_notExNotAnd_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExNotAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14AndsAt 1 10 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExNotAnd_4_eq] at h
  simp only [s14_notExNotAnd_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [0] `∀y1. x=1 ∧ ∃y2. y1=y2+y2`
    exact bound14_of_unsat fun _ h => h ⟨1, fun ⟨_, ⟨y2, hy2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · -- [1] `∀y1. x=1 ∧ ∃y2. y1=y2*y2`
    refine bound14_of_unsat fun _ h => h ⟨2, fun ⟨_, ⟨y2, hy2⟩⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    match y2 with
    | 0 | 1 => omega
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
  · -- [2] `∀y1. x=1 ∧ ∃y2. y1=y2+x`
    exact bound14_of_unsat fun _ h => h ⟨0, fun ⟨hx, ⟨y2, hy2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hx hy2; omega⟩
  · -- [3] `∀y1. x=1 ∧ ∃y2. x=y2*y1`
    exact bound14_of_unsat fun _ h => h ⟨0, fun ⟨hx, ⟨y2, hy2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hx hy2; omega⟩
  · -- [4] `∀y1. 0≠x ∧ ∃y2. y1=y2+y2`
    exact bound14_of_unsat fun _ h => h ⟨1, fun ⟨_, ⟨y2, hy2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · -- [5] `∀y1. 0≠x ∧ ∃y2. y1=y2*y2`
    refine bound14_of_unsat fun _ h => h ⟨2, fun ⟨_, ⟨y2, hy2⟩⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    match y2 with
    | 0 | 1 => omega
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
  · -- [6] `∀y1. 0≠x ∧ ∃y2. y1=y2+x`
    exact bound14_of_unsat fun _ h => h ⟨0, fun ⟨hx, ⟨y2, hy2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hx hy2; omega⟩
  · -- [7] `∀y1. 0≠x ∧ ∃y2. x=y2*y1`
    exact bound14_of_unsat fun _ h => h ⟨0, fun ⟨hx, ⟨y2, hy2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hx hy2; omega⟩

theorem s14_notExNotAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExNotAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14AndsAt 1 10 5))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExNotAnd_5_eq] at h
  simp only [s14_notExNotAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · -- [0] `∀y1. 0=y1*x ∧ ∃y2. x=y2+1`
    exact bound14_of_unsat fun _ h => h ⟨1, fun ⟨h1, ⟨y2, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · -- [1] `∀y1. 0=y1*x ∧ ∃y2. y2≠y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨rfl, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [2] `∀y1. y1=y1*y1 ∧ ∃y2. x=y2+1`
    exact bound14_of_unsat fun _ h => h ⟨2, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
  · -- [3] `∀y1. y1=y1*y1 ∧ ∃y2. y2≠x`
    exact bound14_of_unsat fun _ h => h ⟨2, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
  · -- [4] `∀y1. y1=y1*x ∧ ∃y2. y2≠y1` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, hno⟩ => hno ⟨by simp only [Formula.eval, Term.eval, extendEnv]; omega, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [5] `∀y1. x=2 ∧ ∃y2. y2≠y1` -> witness `x = 2`
    exact bound14_of_witness 2 (by omega) fun ⟨y1, hno⟩ => hno ⟨rfl, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [6] `∀y1. x=x*x ∧ ∃y2. y2≠y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨rfl, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [7] `∀y1. 0≠x+1 ∧ ∃y2. y2≠y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨by simp only [Formula.eval, Term.eval, extendEnv]; omega, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [8] `∀y1. x≠1 ∧ ∃y2. y2≠y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨by simp only [Formula.eval, Term.eval, extendEnv]; omega, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [9] `∀y1. x≠y1+1 ∧ ∃y2. x=y2+1`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, fun ⟨_, ⟨y2, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h2; omega⟩
    | succ k => exact h ⟨k, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; exact h1 trivial⟩
  · -- [10] `∀y1. x≠y1+1 ∧ ∃y2. y2≠y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨by simp only [Formula.eval, Term.eval, extendEnv]; omega, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [11] `∀y1. x≠x+1 ∧ ∃y2. y2≠y1` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨by simp only [Formula.eval, Term.eval, extendEnv]; omega, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [12] `∀y1. (∃y2. x=y2+1) ∧ (∃y2. y2≠y1)` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, hno⟩ => hno ⟨⟨0, rfl⟩, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [13] `∀y1. (∃y2. y2≠y1) ∧ (∃y2. y2≠x)` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

theorem s14_notExNotEx_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExNotEx .both 67
      (s14WrapNot (s14WrapEx (s14WrapNot (s14WrapEx (enumPrunedFormulas 2 9)))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExNotEx_eq] at h
  simp only [s14_notExNotEx_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- [0] `∀y1. ∃y2. y2+3 = x*(y1+1)` -> witness `x = 3`
    exact bound14_of_witness 3 (by omega) fun ⟨y1, hno⟩ => hno ⟨3 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [1] `∀y1. ∃y2. y2*(y1+1) = y1*(x+1)` -> UNSAT via `y1 = x+1`
    refine bound14_of_unsat fun x h => h ⟨x + 1, fun ⟨y2, heq⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h1 : (x + 2) ∣ (x + 1) * (x + 1) := ⟨y2, by rw [← heq, Nat.mul_comm]⟩
    have h2 : (x + 2) ∣ (x + 1) * (x + 1) + (x + 1) := ⟨x + 1, by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega⟩
    have h3 : (x + 2) ∣ (x + 1) := (Nat.dvd_add_right h1).mp h2
    have h4 := Nat.le_of_dvd (by omega) h3; omega
  · -- [2] `∀y1. ∃y2. ¬∃y3. x = y1*(y3+y2)` -> witness `x = 1`
    refine bound14_of_witness 1 (by omega) fun ⟨y1, hno⟩ => hno ⟨2, fun ⟨y3, heq⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    cases y1 with
    | zero => simp at heq
    | succ k =>
      have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show 2 ≤ y3 + 2 by omega); omega
  · -- [3] `∀y1. ∃y2. ¬(y2=y1 ∧ y1≠x)` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨y1 + 1, fun ⟨heq, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; omega⟩
  · -- [4] `∀y1. ∃y2. ∃y3. y1 ≠ y3*(y2*x)` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, hno⟩ => hno ⟨1, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [5] `∀y1. ∃y2. ∃y3. y1 ≠ x*(y3*y2)` -> witness `x = 1`
    exact bound14_of_witness 1 (by omega) fun ⟨y1, hno⟩ => hno ⟨1, y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- [6] `∀y1. ∃y2. y2=y1+1 ∧ y2=x+1` -> UNSAT
    exact bound14_of_unsat fun x h => h ⟨x + 1, fun ⟨_, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · -- [7] `∀y1. ∃y2. y2=y1+1 ∧ x=y2+1` -> UNSAT
    exact bound14_of_unsat fun x h => h ⟨x, fun ⟨_, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · -- [8] `∀y1. ∃y2. x=y2+1 ∧ y2≠y1` -> UNSAT
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, fun ⟨_, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
    | succ k => exact h ⟨k, fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · -- [7] `∀y1. ∃y2. y2≠y1 ∧ y2≠x` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) fun ⟨y1, hno⟩ => hno ⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

end RayoFOA
