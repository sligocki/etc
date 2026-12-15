import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined

/-!
# Proof that `Rayo_FOA(6) = 3`

Uses the proven-sound pruned cover `enumPrunedCover 6` (67 formulas);
the combined deciders discharge all 67 formulas with 0 holdouts.
-/

namespace RayoFOA

set_option maxRecDepth 2048 in
theorem rayoFOA_6 : IsRayoFOA 6 3 :=
  isRayoFOA_of_no_holdouts 6 3 (numeralFormula 3) (enumPrunedCover 6)
    (enumPrunedCover_isSoundCover 6)
    (numeralFormula_size 3)
    (numeralFormula_uniqueSol 3)
    rfl

end RayoFOA
