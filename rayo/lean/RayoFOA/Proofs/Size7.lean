import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined

/-!
# Proof that `Rayo_FOA(7) = 4`

Uses the proven-sound pruned cover `enumPrunedCover 7` (219 formulas);
the combined deciders discharge all 219 formulas with 0 holdouts.
-/

namespace RayoFOA

set_option maxRecDepth 4096 in
theorem rayoFOA_7 : IsRayoFOA 7 4 :=
  isRayoFOA_of_no_holdouts 7 4 (numeralFormula 4) (enumPrunedCover 7)
    (enumPrunedCover_isSoundCover 7)
    (numeralFormula_size 4)
    (numeralFormula_uniqueSol 4)
    rfl

end RayoFOA
