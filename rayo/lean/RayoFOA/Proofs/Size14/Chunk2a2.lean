import RayoFOA.Proofs.Size14.Chunk2a1

/-!
# Size 14 Chunk 2a2: `not(ex(eq))` at `sa = 3..5` (`decide +kernel`, 14 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExEq : List Decider :=
  [ pnfDecider, diophDecider 67, notExParamExtDecider, notExPolyIdentUnsatDecider
  , paramWitnessDecider, notExEqCommonXFactorDecider, notExEqFactorXUnsatDecider
  , symPolyWitnessUnsatDecider, exNotExDecider, evalExactDecider 3 12 67 ]

theorem s14_notExEq_3 :
    holdoutsPipelineSafe ds14_notExEq .both 67 (s14WrapNot (s14WrapEx (s14EqsAt 1 11 3))) = [] := by
  decide +kernel

def s14_notExEq_4_list : List (Formula 0) :=
  [ .not (.ex (.eq (.mul (.var 1) (.succ (.var 0))) (.mul (.add (.var 1) (.var 1)) (.add (.var 1) (.var 1)))))
  ]

theorem s14_notExEq_4_eq :
    holdoutsPipelineSafe ds14_notExEq .both 67 (s14WrapNot (s14WrapEx (s14EqsAt 1 11 4))) = s14_notExEq_4_list := by
  decide +kernel

def s14_notExEq_5_list : List (Formula 0) :=
  [ .not (.ex (.eq (.add (.var 0) (.mul (.var 0) (.var 1))) (.succ (.mul (.var 1) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.eq (.mul (.var 0) (.add (.var 1) (.var 1))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 1))))))
  , .not (.ex (.eq (.mul (.var 0) (.add (.var 1) (.var 1))) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.succ (.succ (.var 0)))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 1))))))
  , .not (.ex (.eq (.mul (.var 1) (.succ (.succ (.var 0)))) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 1))))))
  , .not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 0))) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 1))) (.mul (.var 1) (.succ (.mul (.var 1) (.var 1))))))
  , .not (.ex (.eq (.add (.var 1) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 1))))))
  , .not (.ex (.eq (.add (.var 1) (.mul (.var 0) (.var 1))) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.mul (.var 1) (.var 1))) (.add (.var 0) (.mul (.var 1) (.succ (.var 0))))))
  , .not (.ex (.eq (.mul (.var 1) (.mul (.var 1) (.var 1))) (.add (.var 1) (.mul (.var 0) (.succ (.var 1))))))
  , .not (.ex (.eq (.mul (.succ (.var 0)) (.succ (.var 1))) (.succ (.mul (.var 1) (.mul (.var 1) (.var 1))))))
  ]

theorem s14_notExEq_5_eq :
    holdoutsPipelineSafe ds14_notExEq .both 67 (s14WrapNot (s14WrapEx (s14EqsAt 1 11 5))) = s14_notExEq_5_list := by
  decide +kernel

end RayoFOA
