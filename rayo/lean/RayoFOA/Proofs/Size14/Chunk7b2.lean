import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 7b2: `ex(not(ex(not(...))))` (`decide +kernel`, 7 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exNotExNot : List Decider :=
  [ pnfDecider, innerExTautDecider, higherLinearElimDecider
  , higherDecider, higherExtDecider, exForallEqBoundDecider 67
  , exForallEq2Decider, exForallExInstDecider
  , exNotExNotEqLinCombDecider, evalExactDecider 3 12 67 ]

def s14_exNotExNot_list : List (Formula 0) :=
  [ .ex (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.mul (.var 3) (.add (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.add (.var 2) (.var 3)))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3)))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 3) (.mul (.var 0) (.var 2)))))))))
  , .ex (.not (.ex (.not (.and (.eq (.var 1) (.var 2)) (.eq (.var 0) (.mul (.var 0) (.var 0)))))))
  , .ex (.not (.ex (.not (.and (.eq (.var 1) (.var 2)) (.ex (.not (.eq (.var 0) (.var 1))))))))
  ]

theorem s14_exNotExNot_eq :
    holdoutsPipelineSafe ds14_exNotExNot .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14WrapNot (enumPrunedFormulas 2 9))))) = s14_exNotExNot_list := by
  decide +kernel

end RayoFOA
