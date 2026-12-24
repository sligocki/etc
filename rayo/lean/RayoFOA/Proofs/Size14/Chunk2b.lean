import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 2b: `not(ex(and))` at `sa = 3..5` (`decide +kernel`, 40 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExAnd : List Decider :=
  [ pnfDecider, notExAndWitnessDecider, notExAndFirstUnsatDecider
  , notExAndNotNotOvershootDecider, univInstDecider, conjSubst2Decider
  , notExAndExEqWitnessDecider, forall1AndFirstBoundDecider
  , notExAndNotEqExEqUnsatDecider, evalExactDecider 3 12 67 ]

theorem s14_notExAnd_3 :
    holdoutsPipelineSafe ds14_notExAnd .both 67 (s14WrapNot (s14WrapEx (s14AndsAt 1 11 3))) = [] := by
  decide +kernel

def s14_notExAnd_4_list : List (Formula 0) :=
  [ .not (.ex (.and (.not (.eq .zero (.var 0))) (.eq (.succ (.var 0)) (.succ (.succ (.succ (.var 1)))))))
  , .not (.ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.succ (.var 0)) (.succ (.succ (.succ (.var 1)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.add (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.succ (.mul (.var 0) (.var 1)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.eq (.var 1) (.succ (.succ (.var 0))))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.eq (.var 1) (.add (.var 0) (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.eq (.var 1) (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.succ (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 2) (.mul (.var 0) (.succ (.var 1)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.succ .zero) (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.succ (.var 1)) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.not (.eq (.var 0) (.mul (.var 0) (.var 1)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.not (.eq (.var 0) (.mul (.var 1) (.var 2)))))))
  ]

theorem s14_notExAnd_4_eq :
    holdoutsPipelineSafe ds14_notExAnd .both 67 (s14WrapNot (s14WrapEx (s14AndsAt 1 11 4))) = s14_notExAnd_4_list := by
  decide +kernel

def s14_notExAnd_5_list : List (Formula 0) :=
  [ .not (.ex (.and (.eq (.var 0) (.mul (.var 0) (.var 0))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 1))) (.not (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 1))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.eq (.succ (.var 0)) (.succ (.var 1))) (.not (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.and (.eq (.succ (.var 0)) (.succ (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.succ .zero))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.and (.not (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 1) (.add (.var 0) (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq .zero (.mul (.var 0) (.succ (.var 1))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq (.var 0) (.mul (.var 0) (.succ (.var 1))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq (.var 1) (.mul (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 1)))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.eq (.var 0) (.add (.var 1) (.var 1))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.eq (.var 0) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2))))))
  , .not (.ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 1)))))
  , .not (.ex (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.not (.eq (.var 0) (.add (.var 1) (.var 1))))))
  , .not (.ex (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.not (.eq (.var 0) (.mul (.var 1) (.var 1))))))
  ]

theorem s14_notExAnd_5_eq :
    holdoutsPipelineSafe ds14_notExAnd .both 67 (s14WrapNot (s14WrapEx (s14AndsAt 1 11 5))) = s14_notExAnd_5_list := by
  decide +kernel

end RayoFOA
