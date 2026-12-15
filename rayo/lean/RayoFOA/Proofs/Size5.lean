import RayoFOA.Deciders.Combined

/-!
# Proof that `Rayo_FOA(5) = 2`
-/

namespace RayoFOA

theorem rayoFOA_5 : IsRayoFOA 5 2 :=
  isRayoFOA_of_no_holdouts 5 2 (numeralFormula 2) (enumFormulas 0 5)
    (enumFormulas_isSoundCover 5)
    (numeralFormula_size 2)
    (numeralFormula_uniqueSol 2)
    rfl

end RayoFOA
