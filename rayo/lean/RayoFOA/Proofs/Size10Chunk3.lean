import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 10 — Chunk 3 (`[3756, 5634)`)

23 holdouts (`∃y1. a = b`, pure elementary number theory), each discharged using
concise arithmetic helper lemmas.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0

private def size10Chunk3Holdouts : List (Formula 0) :=
  [ -- 44
    .ex (.eq (.succ .zero) (.add x1 (.mul x1 (.succ y1_1)))),
    -- 45..52
    .ex (.eq (.succ y1_1) (.mul x1 (.succ (.succ (.succ y1_1))))),
    .ex (.eq (.succ y1_1) (.mul x1 (.succ (.add y1_1 x1)))),
    .ex (.eq (.succ y1_1) (.mul x1 (.add y1_1 (.succ x1)))),
    .ex (.eq (.succ y1_1) (.mul x1 (.add x1 (.succ y1_1)))),
    .ex (.eq (.succ y1_1) (.add x1 (.mul x1 (.succ y1_1)))),
    .ex (.eq (.succ y1_1) (.mul (.succ y1_1) (.add x1 x1))),
    .ex (.eq (.succ y1_1) (.mul (.succ x1) (.add y1_1 x1))),
    .ex (.eq (.succ x1) (.mul x1 (.succ (.succ (.succ y1_1))))),
    -- 53..60
    .ex (.eq (.succ (.succ y1_1)) (.add y1_1 (.mul x1 x1))),
    .ex (.eq (.succ (.succ y1_1)) (.mul y1_1 (.mul x1 x1))),
    .ex (.eq (.succ (.succ y1_1)) (.mul x1 (.add y1_1 x1))),
    .ex (.eq (.succ (.succ y1_1)) (.mul x1 (.mul y1_1 x1))),
    .ex (.eq (.succ (.succ x1)) (.mul y1_1 (.add y1_1 x1))),
    .ex (.eq (.succ (.succ x1)) (.mul y1_1 (.mul y1_1 x1))),
    .ex (.eq (.succ (.succ x1)) (.add x1 (.mul y1_1 y1_1))),
    .ex (.eq (.succ (.succ x1)) (.mul x1 (.mul y1_1 y1_1))),
    -- 61..66
    .ex (.eq (.mul y1_1 y1_1) (.succ (.succ (.mul x1 x1)))),
    .ex (.eq (.mul y1_1 y1_1) (.succ (.mul y1_1 (.succ x1)))),
    .ex (.eq (.mul y1_1 y1_1) (.mul (.succ y1_1) (.succ x1))),
    .ex (.eq (.mul x1 x1) (.succ (.succ (.mul y1_1 y1_1)))),
    .ex (.eq (.mul x1 x1) (.succ (.mul x1 (.succ y1_1)))),
    .ex (.eq (.mul x1 x1) (.mul (.succ y1_1) (.succ x1))) ]

set_option maxRecDepth 65536 in
private theorem size10_chunk3_eq2 :
    holdouts10 (wrapEx (eqsAt 1 8 2)) = size10Chunk3Holdouts.take 9 := rfl

set_option maxRecDepth 65536 in
private theorem size10_chunk3_eq3 :
    holdouts10 (wrapEx (eqsAt 1 8 3)) = size10Chunk3Holdouts.drop 9 := rfl

private theorem no_sq_eq_two (b : Nat) (h : b * b = 2) : False := by
  match b with
  | 0 | 1 | 2 => simp at h
  | b' + 3 =>
    have h3 : b' + 3 ≥ 3 := by omega
    have hsq : (b' + 3) * (b' + 3) ≥ 3 * 3 := Nat.mul_le_mul h3 h3
    omega

private theorem no_sq_eq_three (b : Nat) (h : b * b = 3) : False := by
  match b with
  | 0 | 1 | 2 => simp at h
  | b' + 3 =>
    have h3 : b' + 3 ≥ 3 := by omega
    have hsq : (b' + 3) * (b' + 3) ≥ 3 * 3 := Nat.mul_le_mul h3 h3
    omega

private theorem no_succ_eq_mul_add_succ (a b : Nat) (h : a + 1 = b * (a + b + 1)) : False := by
  match b with
  | 0 => simp at h
  | 1 => simp at h
  | b' + 2 =>
    have hm : (b' + 2) * (a + (b' + 2) + 1) ≥ 2 * (a + (b' + 2) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem no_add2_eq_mul_sq (a b : Nat) (h : a + 2 = a * (b * b)) : False := by
  match a with
  | 0 => simp at h
  | 1 => exact no_sq_eq_three b (by simp at h; omega)
  | 2 => exact no_sq_eq_two b (by omega)
  | a' + 3 =>
    match b with
    | 0 => simp at h
    | 1 => simp at h
    | b' + 2 =>
      have hsq : (b' + 2) * (b' + 2) ≥ 4 := Nat.mul_le_mul (by omega : b' + 2 ≥ 2) (by omega : b' + 2 ≥ 2)
      have hm : (a' + 3) * ((b' + 2) * (b' + 2)) ≥ (a' + 3) * 4 := Nat.mul_le_mul_left _ hsq
      omega

private theorem no_add2_eq_mul_add (a b : Nat) (h : a + 2 = b * (a + b)) : False := by
  match b with
  | 0 => simp at h
  | 1 => simp at h
  | b' + 2 =>
    have hm : (b' + 2) * (a + (b' + 2)) ≥ 2 * (a + (b' + 2)) := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have h : n % 4 < 4 := Nat.mod_lt n (by omega)
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]

private theorem no_sq_eq_sq_add2 (a b : Nat) (h : a * a = b * b + 2) : False := by
  have ha := sq_mod4 a
  have hb := sq_mod4 b
  have hmod : (a * a) % 4 = (b * b + 2) % 4 := congrArg (· % 4) h
  omega

private theorem no_sq_eq_mul_succ_add1 (a b : Nat) (h : a * a = a * (b + 1) + 1) : False := by
  match a with
  | 0 => simp at h
  | 1 => simp at h
  | a' + 2 =>
    have hmod := congrArg (· % (a' + 2)) h
    rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < a' + 2)] at hmod
    omega

private theorem no_sq_eq_succ_mul_succ (a b : Nat) (h : a * a = (a + 1) * (b + 1)) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hsq : (a' + 1) * (a' + 1) = (a' + 2) * a' + 1 := by
      rw [Nat.mul_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]; omega
    rw [hsq] at h
    have hmod := congrArg (· % (a' + 2)) h
    rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega : 1 < a' + 2)] at hmod
    omega

theorem size10_chunk3_bound :
    ∀ φ, (φ ∈ holdouts10 (wrapEx (eqsAt 1 8 2)) ∨ φ ∈ holdouts10 (wrapEx (eqsAt 1 8 3))) →
      ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  intro φ hφ_or m ⟨hm, _⟩
  have hφ : φ ∈ size10Chunk3Holdouts := by
    rw [size10_chunk3_eq2, size10_chunk3_eq3] at hφ_or
    rcases hφ_or with h2 | h3
    · exact List.mem_of_mem_take h2
    · exact List.mem_of_mem_drop h3
  simp only [size10Chunk3Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 44. ∃y1. 1 = x + x * S(y1)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    cases m with
    | zero => simp at hv1
    | succ m' =>
      have : (m' + 1) * (v1 + 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      omega
  · -- 45. ∃y1. S(y1) = x * S(S(S(y1)))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    cases m with
    | zero => simp at hv1
    | succ m' =>
      have : (m' + 1) * (v1 + 1 + 1 + 1) ≥ 1 * (v1 + 1 + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  · -- 46. ∃y1. S(y1) = x * S(y1 + x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_succ_eq_mul_add_succ v1 m hv1
  · -- 47. ∃y1. S(y1) = x * (y1 + S(x))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_succ_eq_mul_add_succ v1 m (by simpa [Nat.add_assoc] using hv1)
  · -- 48. ∃y1. S(y1) = x * (x + S(y1))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_succ_eq_mul_add_succ v1 m (by rw [Nat.add_comm m (v1 + 1)] at hv1; simpa [Nat.add_assoc, Nat.add_comm] using hv1)
  · -- 49. ∃y1. S(y1) = x + x * S(y1)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    cases m with
    | zero => simp at hv1
    | succ m' =>
      have : (m' + 1) * (v1 + 1) ≥ 1 * (v1 + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  · -- 50. ∃y1. S(y1) = S(y1) * (x + x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    have h1 : 1 = m + m := by
      have hv1' : (v1 + 1) * 1 = (v1 + 1) * (m + m) := by simpa using hv1
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos v1) hv1'
    omega
  · -- 51. ∃y1. S(y1) = S(x) * (y1 + x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    cases m with
    | zero => simp at hv1
    | succ m' =>
      have hm : (m' + 1 + 1) * (v1 + (m' + 1)) ≥ 2 * (v1 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  · -- 52. ∃y1. S(x) = x * S(S(S(y1)))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    cases m with
    | zero => simp at hv1
    | succ m' =>
      have : (m' + 1) * (v1 + 1 + 1 + 1) ≥ (m' + 1) * 3 := Nat.mul_le_mul_left _ (by omega)
      omega
  · -- 53. ∃y1. S(S(y1)) = y1 + x * x
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_two m (by omega)
  · -- 54. ∃y1. S(S(y1)) = y1 * (x * x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_add2_eq_mul_sq v1 m hv1
  · -- 55. ∃y1. S(S(y1)) = x * (y1 + x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_add2_eq_mul_add v1 m hv1
  · -- 56. ∃y1. S(S(y1)) = x * (y1 * x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    rw [Nat.mul_left_comm] at hv1
    exact no_add2_eq_mul_sq v1 m hv1
  · -- 57. ∃y1. S(S(x)) = y1 * (y1 + x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    rw [Nat.add_comm v1 m] at hv1
    exact no_add2_eq_mul_add m v1 hv1
  · -- 58. ∃y1. S(S(x)) = y1 * (y1 * x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    rw [Nat.mul_comm v1 (v1 * m), Nat.mul_comm v1 m, Nat.mul_assoc] at hv1
    exact no_add2_eq_mul_sq m v1 hv1
  · -- 59. ∃y1. S(S(x)) = x + y1 * y1
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_two v1 (by omega)
  · -- 60. ∃y1. S(S(x)) = x * (y1 * y1)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_add2_eq_mul_sq m v1 hv1
  · -- 61. ∃y1. y1 * y1 = S(S(x * x))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_sq_add2 v1 m hv1
  · -- 62. ∃y1. y1 * y1 = S(y1 * S(x))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_mul_succ_add1 v1 m hv1
  · -- 63. ∃y1. y1 * y1 = S(y1) * S(x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_succ_mul_succ v1 m hv1
  · -- 64. ∃y1. x * x = S(S(y1 * y1))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_sq_add2 m v1 hv1
  · -- 65. ∃y1. x * x = S(x * S(y1))
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    exact no_sq_eq_mul_succ_add1 m v1 hv1
  · -- 66. ∃y1. x * x = S(y1) * S(x)
    exfalso; rcases hm with ⟨v1, hv1⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
    rw [Nat.mul_comm (v1 + 1) (m + 1)] at hv1
    exact no_sq_eq_succ_mul_succ m v1 hv1

end RayoFOA
