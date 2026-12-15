import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7
import RayoFOA.Proofs.Size8

/-!
# Proof that `Rayo_FOA(9) = 6`

Uses `isRayoFOA_of_prunedExact` (1,967 exact size-9 formulas); the combined
deciders discharge 1,956 of them automatically, leaving 11 holdouts.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0
private def x2 : Term 2 := .var 2
private def y1_2 : Term 2 := .var 1
private def y2_2 : Term 2 := .var 0

private def size9Holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.add y1_1 x1) (.mul x1 x1))),
    .not (.ex (.not (.ex (.eq y1_2 (.add y2_2 x2))))),
    .not (.ex (.not (.ex (.eq y1_2 (.mul y2_2 x2))))),
    .not (.ex (.not (.ex (.eq x2 (.add y2_2 y1_2))))),
    .not (.ex (.not (.ex (.eq x2 (.mul y2_2 y1_2))))),
    .ex (.eq (.succ y1_1) (.mul y1_1 (.mul x1 x1))),
    .ex (.eq (.succ y1_1) (.mul x1 (.succ (.succ y1_1)))),
    .ex (.eq (.succ y1_1) (.mul x1 (.mul y1_1 x1))),
    .ex (.eq (.succ x1) (.mul y1_1 (.mul y1_1 x1))),
    .ex (.eq (.succ x1) (.mul x1 (.mul y1_1 y1_1))),
    .ex (.and (.eq .zero x1) (.eq x1 (.succ y1_1))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem holdouts_9_eq : holdoutsOf 6 (enumPrunedExact 9) = size9Holdouts := rfl

private theorem no_succ_eq_mul_sq (a b : Nat) (h : a + 1 = a * (b * b)) : False := by
  cases a with
  | zero => simp at h
  | succ k =>
    cases k with
    | zero =>
      match b with
      | 0 | 1 | 2 => simp at h
      | b' + 3 =>
        have h3 : b' + 3 ≥ 3 := by omega
        have hsq : (b' + 3) * (b' + 3) ≥ 3 * 3 := Nat.mul_le_mul h3 h3
        omega
    | succ k' =>
      match b with
      | 0 => simp at h
      | 1 => simp at h
      | b' + 2 =>
        have hsq : (b' + 2) * (b' + 2) ≥ 4 := by
          have : b' + 2 ≥ 2 := by omega
          exact Nat.mul_le_mul this this
        have hmul : (k' + 1 + 1) * ((b' + 2) * (b' + 2)) ≥ (k' + 1 + 1) * 4 :=
          Nat.mul_le_mul_left (k' + 1 + 1) hsq
        omega

private theorem no_succ_eq_mul_succ2 (a b : Nat) (h : a + 1 = b * (a + 2)) : False := by
  cases b with
  | zero => simp at h
  | succ b' =>
    have : (b' + 1) * (a + 2) ≥ 1 * (a + 2) := Nat.mul_le_mul_right (a + 2) (by omega)
    omega

theorem rayoFOA_9 : IsRayoFOA 9 6 := by
  apply isRayoFOA_of_prunedExact 9 6 (numeralFormula 6)
    (numeralFormula_size 6)
    (numeralFormula_uniqueSol 6)
  · intro s hs φ hsz m hm
    have hge := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (rayoFOA_8.2 φ hsz m hm) (by omega)
    | s' + 9 => omega
  · rw [holdouts_9_eq]
    intro φ hφ m ⟨hm, huniq⟩
    simp only [size9Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 1. ¬(∃y1. y1 + x = x * x) ⇒ Unsat (y1 = x * (x - 1))
      exfalso; apply hm
      cases m with
      | zero => exact ⟨0, by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
      | succ k =>
        refine ⟨(k + 1) * k, ?_⟩
        simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
        rw [Nat.mul_succ]
    · -- 2. ¬(∃y1. ¬(∃y2. y1 = y2 + x)) ⇒ Sat at x = 0 ≤ 6
      have h0 : Sat (.not (.ex (.not (.ex (.eq y1_2 (.add y2_2 x2)))))) 0 := by
        rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
      have := huniq 0 h0; omega
    · -- 3. ¬(∃y1. ¬(∃y2. y1 = y2 * x)) ⇒ Sat at x = 1 ≤ 6
      have h1 : Sat (.not (.ex (.not (.ex (.eq y1_2 (.mul y2_2 x2)))))) 1 := by
        rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
      have := huniq 1 h1; omega
    · -- 4. ¬(∃y1. ¬(∃y2. x = y2 + y1)) ⇒ Unsat (choose y1 = m + 1)
      exfalso; apply hm
      refine ⟨m + 1, ?_⟩
      rintro ⟨v2, hv2⟩
      simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
      omega
    · -- 5. ¬(∃y1. ¬(∃y2. x = y2 * y1)) ⇒ Sat at x = 0 ≤ 6
      have h0 : Sat (.not (.ex (.not (.ex (.eq x2 (.mul y2_2 y1_2)))))) 0 := by
        rintro ⟨v1, hv1⟩; exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
      have := huniq 0 h0; omega
    · -- 6. ∃y1. S(y1) = y1 * (x * x) ⇒ Unsat
      exfalso; rcases hm with ⟨v1, hv1⟩
      simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
      exact no_succ_eq_mul_sq v1 m hv1
    · -- 7. ∃y1. S(y1) = x * S(S(y1)) ⇒ Unsat
      exfalso; rcases hm with ⟨v1, hv1⟩
      simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
      exact no_succ_eq_mul_succ2 v1 m hv1
    · -- 8. ∃y1. S(y1) = x * (y1 * x) ⇒ Unsat
      exfalso; rcases hm with ⟨v1, hv1⟩
      simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
      rw [Nat.mul_left_comm] at hv1
      exact no_succ_eq_mul_sq v1 m hv1
    · -- 9. ∃y1. S(x) = y1 * (y1 * x) ⇒ Unsat
      exfalso; rcases hm with ⟨v1, hv1⟩
      simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
      rw [Nat.mul_comm v1 (v1 * m), Nat.mul_comm v1 m, Nat.mul_assoc] at hv1
      exact no_succ_eq_mul_sq m v1 hv1
    · -- 10. ∃y1. S(x) = x * (y1 * y1) ⇒ Unsat
      exfalso; rcases hm with ⟨v1, hv1⟩
      simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hv1
      exact no_succ_eq_mul_sq m v1 hv1
    · -- 11. ∃y1. (0 = x ∧ x = S(y1)) ⇒ Unsat
      exfalso; rcases hm with ⟨v1, h1, h2⟩
      simp [x1, y1_1, Formula.eval, Term.eval, extendEnv] at h1 h2; omega

end RayoFOA
