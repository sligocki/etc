import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7

/-!
# Proof that `Rayo_FOA(8) = 5`

Uses the incremental pruned harness `isRayoFOA_of_prunedExact` (534 exact size-8
formulas); the combined deciders discharge all 534 formulas with 0 holdouts.
-/

namespace RayoFOA

set_option maxRecDepth 16384 in
private theorem holdouts_8_empty : holdoutsOf 5 (enumPrunedExact 8) = [] := rfl

theorem rayoFOA_8 : IsRayoFOA 8 5 := by
  apply isRayoFOA_of_prunedExact 8 5 (numeralFormula 5)
    (numeralFormula_size 5)
    (numeralFormula_uniqueSol 5)
  · intro s hs φ hsz m hm
    have hge := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
    | s' + 8 => omega
  · rw [holdouts_8_empty]; simp

end RayoFOA
