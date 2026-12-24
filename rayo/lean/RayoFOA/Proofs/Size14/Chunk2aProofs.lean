import RayoFOA.Proofs.Size14.Chunk2a2

/-!
# Size 14 Chunk 2a Proofs: `not(ex(eq))` (14/14 holdouts proven, 0 `sorry`)

All 14 holdouts are UNSAT via elementary polynomial witnesses in `x`.
-/

namespace RayoFOA

private theorem even_mul_succ (x : Nat) : ∃ y, y * (x + x) = x * (x * (x + 1)) := by
  let k := x / 2
  by_cases hpar : x % 2 = 0
  · have hx : x = k + k := by omega
    refine ⟨k * (x + 1), ?_⟩
    have h1 : k * (x + 1) * (x + x) = (k + k) * (k * (x + 1) + k * (x + 1)) := by
      rw [hx]; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
    have h2 : k * (x + 1) + k * (x + 1) = (k + k) * (x + 1) := by rw [Nat.add_mul]
    rw [h1, h2, ← hx]
  · have hx : x = k + k + 1 := by omega
    refine ⟨x * (k + 1), ?_⟩
    have hx1 : x + 1 = (k + 1) + (k + 1) := by omega
    have h1 : x * (k + 1) * (x + x) = x * (x * ((k + 1) + (k + 1))) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; ac_rfl
    rw [h1, ← hx1]

theorem s14_notExEq_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExEq .both 67 (s14WrapNot (s14WrapEx (s14EqsAt 1 11 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExEq_4_eq] at h
  simp only [s14_notExEq_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound14_of_unsat fun x hnot => ?_
  cases x with
  | zero => exact hnot ⟨0, rfl⟩
  | succ k =>
    apply hnot; refine ⟨4 * k + 3, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have h4 : k * (4 * k) = 4 * (k * k) := by ac_rfl
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, h4]; omega

theorem s14_notExEq_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExEq .both 67 (s14WrapNot (s14WrapEx (s14EqsAt 1 11 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExEq_5_eq] at h
  simp only [s14_notExEq_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y + y*x = x³ + 1`: `x = 0 => y = 1`, `x = k+1 => y = k² + k + 1`
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨1, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * k + k + 1, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]; omega
  · -- `y*(x+x) = x*(x*(x+1))`
    refine bound14_of_unsat fun x hnot => ?_
    obtain ⟨y, hy⟩ := even_mul_succ x
    exact hnot ⟨y, hy⟩
  · -- `y*(x+x) = (x+1)*(x*x)`
    refine bound14_of_unsat fun x hnot => ?_
    obtain ⟨y, hy⟩ := even_mul_succ x
    exact hnot ⟨y, by simp only [Formula.eval, Term.eval, extendEnv]; rw [hy]; ac_rfl⟩
  · -- `x*(y+2) = x*(x*(x+1))`
    refine bound14_of_unsat fun x hnot => ?_
    match x with
    | 0 => exact hnot ⟨0, rfl⟩
    | 1 => exact hnot ⟨0, rfl⟩
    | k + 2 =>
      apply hnot; refine ⟨(k + 2) * (k + 3) - 2, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      have hge : 2 ≤ (k + 2) * (k + 3) := by
        have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 3 ≤ k + 3 by omega); omega
      congr 1
  · -- `x*(y+2) = (x+1)*(x*x)`
    refine bound14_of_unsat fun x hnot => ?_
    match x with
    | 0 => exact hnot ⟨0, rfl⟩
    | 1 => exact hnot ⟨0, rfl⟩
    | k + 2 =>
      apply hnot; refine ⟨(k + 2) * (k + 3) - 2, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      have hge : 2 ≤ (k + 2) * (k + 3) := by
        have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 3 ≤ k + 3 by omega); omega
      have : (k + 2) * ((k + 2) * (k + 3) - 2 + 1 + 1) = (k + 2) * ((k + 2) * (k + 3)) := by
        congr 1
      rw [this]; ac_rfl
  · -- `x*(y+y) = x*(x*(x+1))`
    refine bound14_of_unsat fun x hnot => ?_
    obtain ⟨y, hy⟩ := even_mul_succ x
    exact hnot ⟨y, by simp only [Formula.eval, Term.eval, extendEnv]; rw [← hy, Nat.mul_comm, Nat.mul_add, Nat.add_mul]⟩
  · -- `x*(y+y) = (x+1)*(x*x)`
    refine bound14_of_unsat fun x hnot => ?_
    obtain ⟨y, hy⟩ := even_mul_succ x
    apply hnot; refine ⟨y, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have h1 : x * (y + y) = y * (x + x) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm x y]
    rw [h1, hy]; ac_rfl
  · -- `x*(y+x) = x*(x*x + 1)`
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨0, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * k + k + 1, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
  · -- `x + y*x = x*(x*(x+1))`
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨0, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * k + 3 * k + 1, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      have h3 : (3 * k) * k = 3 * (k * k) := by ac_rfl
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul, h3]; omega
  · -- `x + y*x = (x+1)*(x*x)`
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨0, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * k + 3 * k + 1, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      have h3 : (3 * k) * k = 3 * (k * k) := by ac_rfl
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul, h3]; omega
  · -- `x³ = y + x*(y+1)` (`x = k+1 => y = k*(k+1)`)
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨0, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * (k + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  · -- `x³ = x + y*(x+1)` (`x = k+1 => y = k*(k+1)`)
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨0, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * (k + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]; omega
  · -- `(y+1)*(x+1) = x³ + 1` (`x = 0 => y = 0`, `x = k+1 => y = k*(k+1)`)
    refine bound14_of_unsat fun x hnot => ?_
    cases x with
    | zero => exact hnot ⟨0, rfl⟩
    | succ k =>
      apply hnot; refine ⟨k * (k + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]; omega

end RayoFOA
