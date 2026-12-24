import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 7b3: `ex(not(ex(ex(...))))` (`decide +kernel`, 8 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exNotExEx : List Decider :=
  [ pnfDecider, higherLinearElimDecider, higherDecider
  , notExPolyIdentUnsatDecider, exForall2EqDecider 67
  , exNotExExEqSymUnsatDecider, exNotExWitnessDecider ]

def s14_exNotExEx_list : List (Formula 0) :=
  [ .ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.add (.var 3) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 3)) (.add (.var 2) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.add (.var 3) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 3)) (.add (.var 2) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 2) (.var 3)) (.mul (.var 0) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 2) (.var 3)) (.mul (.var 1) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 2) (.var 3)) (.mul (.var 0) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 2) (.var 3)) (.mul (.var 1) (.add (.var 0) (.var 1)))))))
  ]

theorem s14_exNotExEx_eq :
    holdoutsPipelineSafe ds14_exNotExEx .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14WrapEx (enumPrunedFormulas 3 9))))) = s14_exNotExEx_list := by
  decide +kernel

end RayoFOA
