import RayoFOA.Deciders.Standard
import RayoFOA.Proofs.Small
import RayoFOA.Proofs.Size9

/-!
# Proof that `Rayo_FOA(10) = 7` and `Mayo_FOA(10) = 7`

Uses `isRayoAndMayoFOA_same` with `standardDecidersV2 10 7` (only 3 holdouts!).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private def size10_holdouts : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))))
  ]

private theorem holdouts_10_eq :
    holdoutsPipelineSafe (standardDecidersV2 10 7) .both 7 (enumPrunedFormulas 0 10) =
      size10_holdouts := by decide

private theorem both_unsat10 {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ 7) ∧ (∀ m, MinSol φ m → m ≤ 7) :=
  ⟨fun m hm => False.elim (h m hm.1), fun m hm => False.elim (h m hm.1)⟩

private theorem both_sat10 {φ : Formula 0} {w : Nat} (hw : w ≤ 7) (hs : Sat φ w) :
    (∀ m, UniqueSol φ m → m ≤ 7) ∧ (∀ m, MinSol φ m → m ≤ 7) :=
  ⟨fun m hm => by have := hm.2 w hs; omega, fun m hm => by have := hm.2 w hs; omega⟩

theorem rayoAndMayoFOA_10 : IsRayoFOA 10 7 ∧ IsMayoFOA 10 7 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 10 7) 10 7 (numeralFormula 7)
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
    rcases hho with rfl | rfl | rfl
    · -- ¬∃y1. ¬∃y2. S(y2) = y1 + x (sat at x = 1)
      refine both_sat10 (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1, ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv]
    · -- ¬∃y1. ¬∃y2. S(x) = y2 + y1 (unsat: y1 = x + 2)
      refine both_unsat10 (fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => ?_⟩)
      simp [Formula.eval, Term.eval, extendEnv] at hy2; omega
    · -- ¬∃y1 y2. y2 + x = y1 * y1 (unsat: y1 = x, y2 = x*x - x)
      refine both_unsat10 (fun m hm => hm ⟨m, m * m - m, ?_⟩)
      simp only [Formula.eval, Term.eval, extendEnv]
      have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
      omega

theorem rayoFOA_10 : IsRayoFOA 10 7 := rayoAndMayoFOA_10.1
theorem mayoFOA_10 : IsMayoFOA 10 7 := rayoAndMayoFOA_10.2

end RayoFOA
