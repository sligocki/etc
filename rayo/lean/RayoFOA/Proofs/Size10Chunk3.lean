import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 10 — Chunk 3 (`∃y1. a = b` with `sa = 3`)

6 holdouts, each discharged with a short elementary number theory proof.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0

private def size10Chunk3Holdouts : List (Formula 0) :=
  [ .ex (.eq (.mul y1_1 y1_1) (.succ (.succ (.mul x1 x1)))),
    .ex (.eq (.mul y1_1 y1_1) (.succ (.mul y1_1 (.succ x1)))),
    .ex (.eq (.mul y1_1 y1_1) (.mul (.succ y1_1) (.succ x1))),
    .ex (.eq (.mul x1 x1) (.succ (.succ (.mul y1_1 y1_1)))),
    .ex (.eq (.mul x1 x1) (.succ (.mul x1 (.succ y1_1)))),
    .ex (.eq (.mul x1 x1) (.mul (.succ y1_1) (.succ x1))) ]

set_option maxRecDepth 65536 in
private theorem size10_chunk3_eq3 :
    holdouts10 (wrapEx (eqsAt 1 8 3)) = size10Chunk3Holdouts := rfl

private theorem no_sq_eq_sq_add2 (a b : Nat) (h : a * a = b * b + 2) : False := by
  have hlt : b < a := by
    match Nat.lt_or_ge b a with
    | Or.inl hlt => exact hlt
    | Or.inr hle =>
      have : a * a ≤ b * b := Nat.mul_le_mul hle hle
      omega
  have hge : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hlt hlt
  have h1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  cases b with
  | zero =>
    match a with
    | 0 | 1 | 2 => simp at h
    | a' + 3 =>
      have h3 : 3 ≤ a' + 3 := by omega
      have : (a' + 3) * (a' + 3) ≥ 3 * 3 := Nat.mul_le_mul h3 h3
      omega
  | succ b' => omega

private theorem no_sq_eq_mul_add1 (a b : Nat) (h : a * a = a * (b + 1) + 1) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hdvd : (a' + 1) ∣ (a' + 1) * (b + 1) + 1 := by rw [← h]; exact Nat.dvd_mul_right _ _
    have h1 : (a' + 1) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right (a' + 1) (b + 1))).mp hdvd
    have ha1 := Nat.eq_one_of_dvd_one h1
    rw [ha1] at h; omega

private theorem no_sq_eq_succ_mul (a b : Nat) (h : a * a = (a + 1) * (b + 1)) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hdvd1 : (a' + 2) ∣ (a' + 1) * (a' + 1) := ⟨b + 1, h⟩
    have hdvd2 : (a' + 2) ∣ (a' + 1) * (a' + 1) + (a' + 1) := by
      refine ⟨a' + 1, ?_⟩
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hdvd : (a' + 2) ∣ (a' + 1) := (Nat.dvd_add_right hdvd1).mp hdvd2
    have hle := Nat.le_of_dvd (Nat.succ_pos a') hdvd
    omega

theorem size10_chunk3_bound :
    ∀ φ ∈ holdouts10 (wrapEx (eqsAt 1 8 3)),
      ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  rw [size10_chunk3_eq3]
  intro φ hφ m ⟨hm, _⟩
  simp only [size10Chunk3Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_sq_add2 y m hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_mul_add1 y m hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_succ_mul y m hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_sq_add2 m y hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_mul_add1 m y hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_succ_mul m y (by rw [Nat.mul_comm (y + 1) (m + 1)] at hy; exact hy)

end RayoFOA
