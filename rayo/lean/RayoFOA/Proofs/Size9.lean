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

Uses `isRayoFOA_of_prunedExact` (1,282 exact size-9 formulas); the combined
deciders discharge 100% of them automatically (0 holdouts).
-/

namespace RayoFOA

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem holdouts_9_eq : holdoutsOf 6 (enumPrunedExact 9) = [] := rfl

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
    intro φ hφ
    cases hφ

end RayoFOA
