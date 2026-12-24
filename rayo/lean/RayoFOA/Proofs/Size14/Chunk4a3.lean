import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 4a3: `not(ex(ex(eq)))` at `sa = 3`, `tag ∈ {0,1}` (`decide +kernel`, 3 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExExEq_35 : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExDom2Decider
  , notExPolyIdentUnsatDecider, univInstDecider, diophDecider 67
  , notExAddBoundDecider 67, notExExParamWitnessDecider
  , quadSandwichDecider, conicDiscDecider, symPolyWitnessUnsatDecider
  , notExExQuadAndParityUnsatDecider, notExExGridDecider 2
  , notExExGridDecider 3, notExExWitnessDecider ]

theorem s14_notExExEq_3_tag0 :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 3 0)))) = [] := by
  decide +kernel

def s14_notExExEq_3_tag1_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.add (.var 1) (.add (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.add (.var 2) (.add (.var 1) (.var 1))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 1)) (.succ (.mul (.succ (.var 2)) (.add (.var 0) (.var 1)))))))
  ]

theorem s14_notExExEq_3_tag1_eq :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 3 1)))) = s14_notExExEq_3_tag1_list := by
  decide +kernel

end RayoFOA
