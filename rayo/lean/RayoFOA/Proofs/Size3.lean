import RayoFOA.Deciders.Combined

/-!
# Proof that `Rayo_FOA(3) = 0`
-/

namespace RayoFOA

theorem rayoFOA_3 : IsRayoFOA 3 0 :=
  isRayoFOA_of_no_holdouts 3 0 (numeralFormula 0) (enumFormulas 0 3)
    (enumFormulas_isSoundCover 3)
    (numeralFormula_size 0)
    (numeralFormula_uniqueSol 0)
    rfl

end RayoFOA
