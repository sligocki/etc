import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 3b: `not(ex(not(and)))` & `not(ex(not(ex(...))))` (`decide +kernel`, 30 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExNotAnd : List Decider :=
  [ pnfDecider, univInstDecider, innerExTautDecider
  , forall1AndFirstBoundDecider, evalExactDecider 3 12 67 ]

def ds14_notExNotEx : List Decider :=
  [ pnfDecider, higherLinearElimDecider, forallExOvershootAndModDecider
  , forallExNeqWitnessDecider, forall1Ex2InstDecider
  , higherDecider, higherExtDecider, forallExUnsatDecider, forallExBoundDecider 67
  , notExNotExParamDecider, forallExDom2Decider, forallExDiv2DomDecider
  , forall1Ex1NotAndDecider, forall1Ex1QuadUnsatDecider, forall1Ex1Forall1NeqDecider
  , forall1Ex1ConstWitnessDecider, forall1Ex1Forall1UnsatDecider, evalExactDecider 3 12 67 ]

theorem s14_notExNotAnd_3 :
    holdoutsPipelineSafe ds14_notExNotAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14AndsAt 1 10 3)))) = [] := by
  decide +kernel

def s14_notExNotAnd_4_list : List (Formula 0) :=
  [ .not (.ex (.not (.and (.eq (.var 1) (.succ .zero)) (.ex (.eq (.var 1) (.add (.var 0) (.var 0)))))))
  , .not (.ex (.not (.and (.eq (.var 1) (.succ .zero)) (.ex (.eq (.var 1) (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.not (.and (.eq (.var 1) (.succ .zero)) (.ex (.eq (.var 1) (.add (.var 0) (.var 2)))))))
  , .not (.ex (.not (.and (.eq (.var 1) (.succ .zero)) (.ex (.eq (.var 2) (.mul (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 0)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.var 1))) (.ex (.eq (.var 2) (.mul (.var 0) (.var 1)))))))
  ]

theorem s14_notExNotAnd_4_eq :
    holdoutsPipelineSafe ds14_notExNotAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14AndsAt 1 10 4)))) = s14_notExNotAnd_4_list := by
  decide +kernel

def s14_notExNotAnd_5_list : List (Formula 0) :=
  [ .not (.ex (.not (.and (.eq .zero (.mul (.var 0) (.var 1))) (.ex (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.and (.eq .zero (.mul (.var 0) (.var 1))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.eq (.var 0) (.mul (.var 0) (.var 0))) (.ex (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.and (.eq (.var 0) (.mul (.var 0) (.var 0))) (.ex (.not (.eq (.var 0) (.var 2)))))))
  , .not (.ex (.not (.and (.eq (.var 0) (.mul (.var 0) (.var 1))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.eq (.var 1) (.succ (.succ .zero))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.eq (.var 1) (.mul (.var 1) (.var 1))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.succ (.var 1)))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.not (.eq (.var 1) (.succ .zero))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.not (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.and (.not (.eq (.var 1) (.succ (.var 0)))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.not (.eq (.var 1) (.succ (.var 1)))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.ex (.eq (.var 2) (.succ (.var 0)))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.not (.eq (.var 0) (.var 2)))))))
  ]

theorem s14_notExNotAnd_5_eq :
    holdoutsPipelineSafe ds14_notExNotAnd .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14AndsAt 1 10 5)))) = s14_notExNotAnd_5_list := by
  decide +kernel

def s14_notExNotEx_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.eq (.succ (.succ (.succ (.var 0)))) (.mul (.var 2) (.succ (.var 1)))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.succ (.var 1))) (.mul (.var 1) (.succ (.var 2)))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.var 3) (.mul (.var 2) (.add (.var 0) (.var 1)))))))))
  , .not (.ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.not (.eq (.var 1) (.var 2))))))))
  , .not (.ex (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))))))))
  , .not (.ex (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 1)))))))))
  , .not (.ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.eq (.var 0) (.succ (.var 2)))))))
  , .not (.ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.var 2)))))))
  ]

theorem s14_notExNotEx_eq :
    holdoutsPipelineSafe ds14_notExNotEx .both 67
      (s14WrapNot (s14WrapEx (s14WrapNot (s14WrapEx (enumPrunedFormulas 2 9))))) = s14_notExNotEx_list := by
  decide +kernel

end RayoFOA
