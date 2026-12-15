import RayoFOA.Deciders.Combined

/-!
# Proof that `Rayo_FOA(4) = 1`
-/

namespace RayoFOA

theorem rayoFOA_4 : IsRayoFOA 4 1 :=
  isRayoFOA_of_no_holdouts 4 1 (numeralFormula 1) (enumFormulas 0 4)
    (enumFormulas_isSoundCover 4)
    (numeralFormula_size 1)
    (numeralFormula_uniqueSol 1)
    rfl

end RayoFOA
