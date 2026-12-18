import RayoFOA.Deciders.Standard
import RayoFOA.Proofs.Small

/-!
# Proof that `Rayo_FOA(9) = 6` and `Mayo_FOA(9) = 6`

Uses `isRayoAndMayoFOA_same` with `standardDeciders 10 6` (8 trivial unsat holdouts).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private def size9_holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.mul (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.add (.var 1) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.mul (.var 1) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.add (.var 0) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.mul (.var 0) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.mul (.var 1) (.mul (.var 0) (.var 0))))
  , .and (.eq .zero (.var 0)) (.ex (.eq (.var 1) (.succ (.var 0))))
  ]

private theorem holdouts_9_eq :
    holdoutsPipelineSafe (standardDeciders 10 6) .both 6 (enumPrunedFormulas 0 9) =
      size9_holdouts := by decide

private theorem no_succ_eq_mul_sq (a b : Nat) (h : a + 1 = a * (b * b)) : False := by
  cases a with
  | zero => simp at h
  | succ k =>
    cases b with
    | zero => simp at h
    | succ b' =>
      cases b' with
      | zero => simp at h
      | succ b'' =>
        have h4 : (b'' + 1 + 1) * (b'' + 1 + 1) ≥ 4 :=
          Nat.mul_le_mul (show 2 ≤ b'' + 1 + 1 by omega) (show 2 ≤ b'' + 1 + 1 by omega)
        have hmul : (k + 1) * ((b'' + 1 + 1) * (b'' + 1 + 1)) ≥ (k + 1) * 4 :=
          Nat.mul_le_mul_left (k + 1) h4
        omega

private theorem unsat_bounds {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ 6) ∧ (∀ m, MinSol φ m → m ≤ 6) :=
  ⟨fun m hm => False.elim (h m hm.1), fun m hm => False.elim (h m hm.1)⟩

theorem rayoAndMayoFOA_9 : IsRayoFOA 9 6 ∧ IsMayoFOA 9 6 := by
  refine isRayoAndMayoFOA_same (standardDeciders 10 6) 9 6 (numeralFormula 6)
    (numeralFormula_size 6) (numeralFormula_uniqueSol 6) ?_ ?_ ?_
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
    | _ + 9 => omega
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
    | _ + 9 => omega
  · intro φ hho
    rw [holdouts_9_eq] at hho
    simp only [size9_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hho
    rcases hho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine unsat_bounds (fun m hm => hm ⟨m * m - m, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    · refine unsat_bounds (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_sq y m hy
    · refine unsat_bounds (fun m ⟨y, hy⟩ => ?_)
      simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · refine unsat_bounds (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [Nat.mul_left_comm] at hy; exact no_succ_eq_mul_sq y m hy
    · refine unsat_bounds (fun m ⟨y, hy⟩ => ?_)
      simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · refine unsat_bounds (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [← Nat.mul_assoc, Nat.mul_comm (y * y) m] at hy; exact no_succ_eq_mul_sq m y hy
    · refine unsat_bounds (fun m ⟨y, hy⟩ => ?_)
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_sq m y hy
    · refine unsat_bounds (fun m ⟨h0, y, h1⟩ => ?_)
      simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega

theorem rayoFOA_9 : IsRayoFOA 9 6 := rayoAndMayoFOA_9.1
theorem mayoFOA_9 : IsMayoFOA 9 6 := rayoAndMayoFOA_9.2

end RayoFOA
