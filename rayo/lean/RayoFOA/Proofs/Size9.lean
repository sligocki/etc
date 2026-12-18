import RayoFOA.Deciders.Standard
import RayoFOA.Proofs.Small

/-!
# Proof that `Rayo_FOA(9) = 6` and `Mayo_FOA(9) = 6`

Uses `isRayoAndMayoFOA_same` with `standardDecidersV3 10 6` (0 holdouts!).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem holdouts_9_empty :
    holdoutsPipelineSafe (standardDecidersV3 10 6) .both 6 (enumPrunedFormulas 0 9) = [] := by decide

theorem rayoAndMayoFOA_9 : IsRayoFOA 9 6 ∧ IsMayoFOA 9 6 := by
  refine isRayoAndMayoFOA_same (standardDecidersV3 10 6) 9 6 (numeralFormula 6)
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
  · intro φ hho; rw [holdouts_9_empty] at hho; cases hho

theorem rayoFOA_9 : IsRayoFOA 9 6 := rayoAndMayoFOA_9.1
theorem mayoFOA_9 : IsMayoFOA 9 6 := rayoAndMayoFOA_9.2

end RayoFOA
