import RayoFOA.Deciders.Standard
import RayoFOA.Proofs.Small
import RayoFOA.Proofs.Size9

/-!
# Proof that `Rayo_FOA(10) = 7` and `Mayo_FOA(10) = 7`

Uses `isRayoAndMayoFOA_same` with `standardDecidersV1 10 7` (32 short holdout proofs).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private def size10_holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.succ (.var 0)) (.mul (.succ (.var 1)) (.succ (.var 1)))))
  , .not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 1)))))
  , .not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.var 1))))))
  , .not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 1) (.succ (.var 1)))))
  , .not (.ex (.not (.eq (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 0)))))
  , .not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 1)) (.mul (.var 0) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))))
  , .ex (.eq (.succ (.var 0)) (.mul (.succ (.var 0)) (.add (.var 1) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.mul (.succ (.var 1)) (.add (.var 0) (.var 0))))
  , .ex (.eq (.succ (.succ (.var 0))) (.add (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 1) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 1) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.add (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.add (.var 0) (.var 0)) (.succ (.mul (.var 1) (.succ (.var 1)))))
  , .ex (.eq (.mul (.var 0) (.var 1)) (.mul (.succ (.var 0)) (.succ (.var 1))))
  , .ex (.eq (.add (.var 1) (.var 1)) (.succ (.mul (.var 0) (.succ (.var 0)))))
  , .ex (.eq (.succ (.add (.var 0) (.var 0))) (.mul (.var 1) (.succ (.var 1))))
  , .ex (.eq (.succ (.add (.var 1) (.var 1))) (.mul (.var 0) (.succ (.var 0))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 2)))))
  , .ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2)))))
  ]

private theorem holdouts_10_eq :
    holdoutsPipelineSafe (standardDecidersV1 10 7) .both 7 (enumPrunedFormulas 0 10) =
      size10_holdouts := by decide

private theorem both_unsat10 {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ 7) ∧ (∀ m, MinSol φ m → m ≤ 7) :=
  ⟨fun m hm => False.elim (h m hm.1), fun m hm => False.elim (h m hm.1)⟩

private theorem both_sat10 {φ : Formula 0} {w : Nat} (hw : w ≤ 7) (hs : Sat φ w) :
    (∀ m, UniqueSol φ m → m ≤ 7) ∧ (∀ m, MinSol φ m → m ≤ 7) :=
  ⟨fun m hm => by have := hm.2 w hs; omega, fun m hm => by have := hm.2 w hs; omega⟩

private theorem even_mul_succ (n : Nat) : ∃ q, q + q = n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q + k + 1, ?_⟩
    have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

private theorem no_succ_eq_mul_dbl (a b : Nat) (h : a + 1 = (a + 1) * (b + b)) : False := by
  cases b with
  | zero => simp at h
  | succ b' =>
    have : (a + 1) * (b' + 1 + (b' + 1)) ≥ (a + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    omega

private theorem no_add2_eq_sq (b : Nat) (h : b * b = 2) : False := by
  match b with
  | 0 | 1 => simp at h
  | b' + 2 =>
    have : (b' + 2) * (b' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ b' + 2 by omega) (show 2 ≤ b' + 2 by omega)
    omega

private theorem no_add2_eq_mul_sq (a b : Nat) (h : a + 2 = a * (b * b)) : False := by
  match a with
  | 0 => simp at h
  | 1 =>
    simp at h
    match b with
    | 0 | 1 => simp at h
    | b' + 2 =>
      have : (b' + 2) * (b' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ b' + 2 by omega) (show 2 ≤ b' + 2 by omega)
      omega
  | a' + 2 =>
    match b with
    | 0 | 1 => simp at h
    | b' + 2 =>
      have h4 : (b' + 2) * (b' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ b' + 2 by omega) (show 2 ≤ b' + 2 by omega)
      have := Nat.mul_le_mul_left (a' + 2) h4
      omega

private theorem no_add2_eq_mul_add (a b : Nat) (h : a + 2 = b * (a + b)) : False := by
  match b with
  | 0 | 1 => simp at h
  | b' + 2 =>
    have : (b' + 2) * (a + (b' + 2)) ≥ 2 * (a + 2) :=
      Nat.mul_le_mul (show 2 ≤ b' + 2 by omega) (show a + 2 ≤ a + (b' + 2) by omega)
    omega

theorem rayoAndMayoFOA_10 : IsRayoFOA 10 7 ∧ IsMayoFOA 10 7 := by
  refine isRayoAndMayoFOA_same (standardDecidersV1 10 7) 10 7 (numeralFormula 7)
    (numeralFormula_size 7) (numeralFormula_uniqueSol 7) ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (rayoFOA_8.2 φ hsz m hm) (by omega)
    | 9 => exact Nat.le_trans (rayoFOA_9.2 φ hsz m hm) (by omega)
    | _ + 10 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (mayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (mayoFOA_8.2 φ hsz m hm) (by omega)
    | 9 => exact Nat.le_trans (mayoFOA_9.2 φ hsz m hm) (by omega)
    | _ + 10 => omega
  · intro φ hho
    rw [holdouts_10_eq] at hho
    simp only [size10_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hho
    rcases hho with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 0: ¬∃y. S(y) = S(x) * S(x)
      refine both_unsat10 (fun m hm => hm ⟨(m + 1) * (m + 1) - 1, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      have : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · -- 1: ¬∃y. y + y = x * S(x)
      refine both_unsat10 (fun m hm => ?_)
      rcases even_mul_succ m with ⟨q, hq⟩
      exact hm ⟨q, by simp only [Formula.eval, Term.eval, extendEnv]; exact hq⟩
    · -- 2: ¬∃y. y + x = S(S(S(x)))
      refine both_unsat10 (fun m hm => hm ⟨3, ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv]; omega
    · -- 3: ¬∃y. y + x = S(x * x)
      refine both_unsat10 (fun m hm => hm ⟨m * m + 1 - m, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    · -- 4: ¬∃y. y + x = x * S(x)
      refine both_unsat10 (fun m hm => hm ⟨m * m, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      rw [Nat.mul_add, Nat.mul_one]
    · -- 5: ¬∃y. y + x ≠ y * y
      refine both_unsat10 (fun m hm => hm ⟨m + 2, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    · -- 6: ¬∃y1. ¬∃y2. y1 = x * S(y2)
      refine both_unsat10 (fun m hm => ?_)
      cases m with
      | zero =>
        exact hm ⟨1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
      | succ k =>
        exact hm ⟨0, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
    · -- 7: ¬∃y1. ¬∃y2. S(y2) = y1 + x (sat at x = 1)
      refine both_sat10 (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1, ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv]
    · -- 8: ¬∃y1. ¬∃y2. S(y1) = y2 + x (sat at x = 1)
      refine both_sat10 (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1, ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv]
    · -- 9: ¬∃y1. ¬∃y2. S(y1) = y2 * x (sat at x = 1)
      refine both_sat10 (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1 + 1, ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv]
    · -- 10: ¬∃y1. ¬∃y2. S(x) = y2 + y1
      refine both_unsat10 (fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv] at hy2; omega
    · -- 11: ¬∃y1 y2. x = y1 * (y2 + y1)
      refine both_unsat10 (fun m hm => ?_)
      cases m with
      | zero => exact hm ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hm ⟨1, k, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · -- 12: ¬∃y1 y2. y2 + x = y1 * y1
      refine both_unsat10 (fun m hm => hm ⟨m, m * m - m, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    · -- 13: ∃y. S(y) = S(y) * (x + x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_dbl y m hy
    · -- 14: ∃y. S(x) = S(x) * (y + y)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_dbl m y hy
    · -- 15: ∃y. S(S(y)) = y + x * x
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_add2_eq_sq m (by omega)
    · -- 16: ∃y. S(S(y)) = y * (x * x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_add2_eq_mul_sq y m hy
    · -- 17: ∃y. S(S(y)) = x * (y + x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_add2_eq_mul_add y m hy
    · -- 18: ∃y. S(S(y)) = x * (y * x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [Nat.mul_left_comm] at hy; exact no_add2_eq_mul_sq y m hy
    · -- 19: ∃y. S(S(x)) = y * (y + x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [Nat.add_comm y m] at hy; exact no_add2_eq_mul_add m y hy
    · -- 20: ∃y. S(S(x)) = y * (y * x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [← Nat.mul_assoc, Nat.mul_comm (y * y) m] at hy; exact no_add2_eq_mul_sq m y hy
    · -- 21: ∃y. S(S(x)) = x + y * y
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_add2_eq_sq y (by omega)
    · -- 22: ∃y. S(S(x)) = x * (y * y)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_add2_eq_mul_sq m y hy
    · -- 23: ∃y. y + y = S(x * S(x))
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rcases even_mul_succ m with ⟨q, hq⟩; omega
    · -- 24: ∃y. y * x = S(y) * S(x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [Nat.add_mul, Nat.mul_add] at hy; omega
    · -- 25: ∃y. x + x = S(y * S(y))
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rcases even_mul_succ y with ⟨q, hq⟩; omega
    · -- 26: ∃y. S(y + y) = x * S(x)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rcases even_mul_succ m with ⟨q, hq⟩; omega
    · -- 27: ∃y. S(x + x) = y * S(y)
      refine both_unsat10 (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rcases even_mul_succ y with ⟨q, hq⟩; omega
    · -- 28: ∃y1. ¬∃y2. S(y2) = S(y1 + x)
      refine both_unsat10 (fun m ⟨y1, hy1⟩ => hy1 ⟨y1 + m, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    · -- 29: ∃y1. ¬∃y2. S(y2) = S(y1 * x)
      refine both_unsat10 (fun m ⟨y1, hy1⟩ => hy1 ⟨y1 * m, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    · -- 30: ∃y1. ¬∃y2. y2 + y1 = y1 + x
      refine both_unsat10 (fun m ⟨y1, hy1⟩ => hy1 ⟨m, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    · -- 31: ∃y1. ¬∃y2. y2 * y1 = y1 * x
      refine both_unsat10 (fun m ⟨y1, hy1⟩ => hy1 ⟨m, by simp [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_comm]⟩)

theorem rayoFOA_10 : IsRayoFOA 10 7 := rayoAndMayoFOA_10.1
theorem mayoFOA_10 : IsMayoFOA 10 7 := rayoAndMayoFOA_10.2

end RayoFOA
