import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 6: `ex(and)` at `sa = 3..6` (`decide +kernel`, 70 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exAnd : List Decider :=
  [ pnfDecider, conjCancelSubstDecider, exAndFlattenDecider
  , evalDecider 2 3, conjDecider 67, conjSubstDecider, conjSubst2Decider
  , exBivBoundDecider 67, exConjTripleAndMulSplitDecider
  , exNotEqEqForceUnsatDecider, exConjForceZeroUnsatDecider
  , exNotEqForceTwoZeroUnsatDecider, evalExactDecider 3 12 67 ]

theorem s14_exAnd_3 :
    holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 3)) = [] := by
  decide +kernel

def s14_exAnd_4_list : List (Formula 0) :=
  [ .ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.mul (.var 0) (.var 2))))))
  , .ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 0))))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 0) (.var 1))))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.ex (.eq (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 0))))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 0)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 1)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 1) (.var 1)) (.succ (.mul (.var 0) (.var 0)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 1) (.var 1)) (.succ (.mul (.var 0) (.var 1)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 1) (.var 1)) (.mul (.var 0) (.succ (.var 0)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.mul (.var 1) (.var 1)) (.mul (.var 0) (.succ (.var 1)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.and (.eq .zero (.var 1)) (.eq (.var 1) (.succ (.var 0)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ (.var 1)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.succ (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.mul (.var 0) (.var 0)) (.succ (.add (.var 0) (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 1)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.mul (.var 1) (.var 1)) (.mul (.var 0) (.succ (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.mul (.var 1) (.var 1)) (.mul (.var 0) (.succ (.var 1)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.var 1))))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.var 2)))))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.not (.eq (.var 2) (.mul (.var 0) (.var 1)))))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.succ (.succ (.succ (.var 0))))))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 0) (.var 2)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 0)) (.eq (.var 0) (.succ .zero))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 0)) (.eq (.var 0) (.succ (.var 1)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 1)) (.eq (.var 1) (.succ (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ .zero))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ (.var 1)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.succ .zero))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.succ (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.not (.eq .zero (.var 0)))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.not (.eq .zero (.var 1)))))
  ]

theorem s14_exAnd_4_eq :
    holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 4)) = s14_exAnd_4_list := by
  decide +kernel

def s14_exAnd_5_list : List (Formula 0) :=
  [ .ex (.and (.eq .zero (.mul (.var 0) (.var 1))) (.ex (.eq (.succ (.var 0)) (.mul (.var 1) (.var 2)))))
  , .ex (.and (.eq (.var 0) (.succ (.succ (.var 1)))) (.ex (.eq (.succ (.var 1)) (.mul (.var 0) (.var 1)))))
  , .ex (.and (.eq (.var 0) (.mul (.var 1) (.var 1))) (.not (.ex (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .ex (.and (.eq (.var 0) (.mul (.var 1) (.var 1))) (.not (.ex (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .ex (.and (.eq (.var 0) (.mul (.var 1) (.var 1))) (.ex (.eq (.succ (.var 0)) (.mul (.var 0) (.var 1)))))
  , .ex (.and (.eq (.var 1) (.add (.var 0) (.var 0))) (.not (.ex (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .ex (.and (.eq (.var 1) (.mul (.var 0) (.var 0))) (.not (.ex (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .ex (.and (.eq (.var 1) (.mul (.var 0) (.var 1))) (.not (.ex (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .ex (.and (.not (.eq (.var 0) (.succ .zero))) (.eq (.succ (.var 1)) (.mul (.var 0) (.succ (.var 1)))))
  , .ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq (.var 0) (.mul (.var 0) (.add (.var 1) (.var 1)))))
  , .ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq (.var 0) (.mul (.var 1) (.add (.var 0) (.var 0)))))
  , .ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.and (.eq .zero (.var 0)) (.eq .zero (.var 1))))
  , .ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.and (.eq .zero (.var 0)) (.eq (.var 0) (.var 1))))
  , .ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.and (.eq .zero (.var 1)) (.eq (.var 0) (.var 1))))
  ]

theorem s14_exAnd_5_eq :
    holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 5)) = s14_exAnd_5_list := by
  decide +kernel

def s14_exAnd_6_list : List (Formula 0) :=
  [ .ex (.and (.eq (.var 0) (.mul (.var 0) (.succ (.var 1)))) (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))))
  , .ex (.and (.eq (.var 0) (.mul (.var 0) (.succ (.var 1)))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 0))))
  , .ex (.and (.eq (.var 0) (.mul (.var 0) (.succ (.var 1)))) (.not (.eq .zero (.mul (.var 0) (.var 1)))))
  , .ex (.and (.eq (.var 1) (.mul (.var 1) (.succ (.var 0)))) (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))))
  , .ex (.and (.eq (.var 1) (.mul (.var 1) (.succ (.var 0)))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 0))))
  , .ex (.and (.eq (.var 1) (.mul (.var 1) (.succ (.var 0)))) (.not (.eq .zero (.mul (.var 0) (.var 1)))))
  , .ex (.and (.eq (.succ .zero) (.mul (.var 0) (.var 0))) (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))))
  , .ex (.and (.eq (.succ .zero) (.mul (.var 0) (.var 0))) (.not (.eq (.var 1) (.mul (.var 0) (.var 1)))))
  , .ex (.and (.eq (.succ (.var 0)) (.succ (.succ (.var 1)))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))))
  , .ex (.and (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))) (.eq (.succ (.var 1)) (.add (.var 0) (.var 0))))
  , .ex (.and (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))))
  , .ex (.and (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))) (.ex (.eq (.var 2) (.mul (.var 0) (.var 1)))))
  , .ex (.and (.eq (.succ (.var 1)) (.add (.var 0) (.var 0))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2)))))
  , .ex (.and (.not (.eq .zero (.mul (.var 0) (.var 1)))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.not (.eq .zero (.mul (.var 0) (.var 1)))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1)))))
  , .ex (.and (.not (.eq (.var 0) (.mul (.var 0) (.var 1)))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.not (.eq (.var 0) (.mul (.var 0) (.var 1)))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1)))))
  , .ex (.and (.not (.eq (.var 1) (.add (.var 0) (.var 1)))) (.not (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .ex (.and (.not (.eq (.var 1) (.add (.var 0) (.var 1)))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1)))))
  ]

theorem s14_exAnd_6_eq :
    holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 6)) = s14_exAnd_6_list := by
  decide +kernel

end RayoFOA
