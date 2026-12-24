import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 4a2b: `not(ex(ex(eq)))` at `sa = 4`, `tag ∈ {0,1,2}` (`decide +kernel`, 6 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExExEq_4 : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExDom2Decider
  , notExPolyIdentUnsatDecider, diophDecider 67, notExAddBoundDecider 67
  , notExExParamWitnessDecider, quadSandwichDecider, symPolyWitnessUnsatDecider
  , notExExGridDecider 2, notExExWitnessDecider ]

theorem s14_notExExEq_4_tag0 :
    holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 0)))) = [] := by
  decide +kernel

def s14_notExExEq_4_tag1_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.succ (.mul (.var 2) (.succ (.succ (.var 1))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.succ (.var 2))) (.succ (.succ (.succ (.mul (.var 1) (.var 1))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.succ (.var 2))) (.succ (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.succ (.var 2))) (.succ (.mul (.var 1) (.mul (.var 2) (.var 2)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.succ (.var 2))) (.succ (.mul (.var 2) (.mul (.var 1) (.var 2)))))))
  ]

theorem s14_notExExEq_4_tag1_eq :
    holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 1)))) = s14_notExExEq_4_tag1_list := by
  decide +kernel

def s14_notExExEq_4_tag2_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.add (.var 2) (.mul (.var 1) (.succ (.var 1)))))))
  ]

theorem s14_notExExEq_4_tag2_eq :
    holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 2)))) = s14_notExExEq_4_tag2_list := by
  decide +kernel

end RayoFOA
