import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 4b: `not(ex(ex(and|not|ex)))` (`decide +kernel`, 49 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExExAnd : List Decider :=
  [ pnfDecider, notExAndWitnessDecider, notExExAndWitnessDecider
  , univInstDecider, conjSubst2Decider, diophDecider 67
  , notExExNotEqEqDecider, notExExAndEqSymUnsatDecider ]

def ds14_notExExNot : List Decider :=
  [ pnfDecider, higherLinearElimDecider, forall2ExInstDecider 67
  , forall2ExNeqDecider, univInstDecider, forall2ExSymInstDecider ]

def ds14_notExExEx : List Decider :=
  [ pnfDecider, notExParamExtDecider ]

theorem s14_notExExAnd_3 :
    holdoutsPipelineSafe ds14_notExExAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapEx (s14AndsAt 2 10 3)))) = [] := by
  decide +kernel

def s14_notExExAnd_4_list : List (Formula 0) :=
  [ .not (.ex (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 3)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 0) (.mul (.var 2) (.var 2)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 2) (.add (.var 0) (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 2) (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 2) (.mul (.var 0) (.var 1)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.succ (.var 0)) (.succ (.var 2)))))))
  , .not (.ex (.ex (.and (.not (.eq .zero (.var 0))) (.eq (.var 2) (.mul (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.succ (.var 2)) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 0) (.succ (.mul (.var 0) (.var 1)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 0) (.mul (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.succ (.succ (.succ (.var 0))))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.succ (.add (.var 0) (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.succ (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.succ (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.mul (.var 0) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.mul (.var 0) (.succ (.var 2)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ .zero) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ .zero) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 0)) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.succ (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.not (.eq (.var 1) (.mul (.var 0) (.var 1)))))))
  ]

theorem s14_notExExAnd_4_eq :
    holdoutsPipelineSafe ds14_notExExAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapEx (s14AndsAt 2 10 4)))) = s14_notExExAnd_4_list := by
  decide +kernel

def s14_notExExAnd_5_list : List (Formula 0) :=
  [ .not (.ex (.ex (.and (.eq (.var 0) (.mul (.var 0) (.var 2))) (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.eq (.var 0) (.mul (.var 2) (.var 2))))))
  , .not (.ex (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.not (.eq (.var 0) (.succ .zero))))))
  , .not (.ex (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.succ (.succ (.var 0)))) (.not (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 0))) (.not (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 0))) (.not (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 2))) (.not (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 2))) (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 2))) (.not (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 2) (.add (.var 0) (.var 1))) (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.eq (.var 2) (.add (.var 0) (.var 1))) (.eq (.var 2) (.mul (.var 0) (.var 2))))))
  , .not (.ex (.ex (.and (.eq (.var 2) (.add (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.eq (.var 2) (.mul (.var 0) (.var 1))) (.eq (.succ (.var 0)) (.succ (.var 1))))))
  , .not (.ex (.ex (.and (.eq (.var 2) (.mul (.var 0) (.var 1))) (.not (.eq (.var 0) (.succ .zero))))))
  ]

theorem s14_notExExAnd_5_eq :
    holdoutsPipelineSafe ds14_notExExAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapEx (s14AndsAt 2 10 5)))) = s14_notExExAnd_5_list := by
  decide +kernel

def s14_notExExNot_list : List (Formula 0) :=
  [ .not (.ex (.ex (.not (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.mul (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.add (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.eq (.var 2) (.var 3))))))))
  ]

theorem s14_notExExNot_eq :
    holdoutsPipelineSafe ds14_notExExNot .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14WrapNot (enumPrunedFormulas 2 9))))) = s14_notExExNot_list := by
  decide +kernel

theorem s14_notExExEx :
    holdoutsPipelineSafe ds14_notExExEx .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14WrapEx (enumPrunedFormulas 3 9))))) = [] := by
  decide +kernel

end RayoFOA
