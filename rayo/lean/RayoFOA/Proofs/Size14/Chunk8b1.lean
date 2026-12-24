import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 8b1: `ex(ex(and))` at `sa = 3..4` (`decide +kernel`, 18 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exExAnd : List Decider :=
  [ pnfDecider, exExAndSubstDecider, fastExWitnessDecider
  , diophDecider 67, unitSuccDecider, exConjTripleAndMulSplitDecider
  , exNotEqEqForceUnsatDecider, succEqVarMulPairDecider
  , exConjForceZeroUnsatDecider, exNotEqForceTwoZeroUnsatDecider
  , evalDecider 2 3, evalExactDecider 3 12 67 ]

theorem s14_exExAnd_3 :
    holdoutsPipelineSafe ds14_exExAnd .both 67 (s14WrapEx (s14WrapEx (s14AndsAt 2 11 3))) = [] := by
  decide +kernel

def s14_exExAnd_4_list : List (Formula 0) :=
  [ .ex (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.and (.eq .zero (.var 2)) (.eq (.var 0) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.and (.eq (.var 0) (.var 2)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.and (.eq .zero (.var 1)) (.eq (.var 0) (.var 1)))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.and (.eq (.var 0) (.var 2)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq .zero (.var 0))) (.and (.eq .zero (.var 0)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 2)) (.eq (.var 0) (.var 1)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq (.var 0) (.var 2)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.succ (.succ (.succ (.succ (.var 0))))))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.and (.eq .zero (.var 1)) (.eq (.var 0) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2)))))
  , .ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.and (.eq (.var 0) (.var 2)) (.eq (.var 1) (.var 2)))))
  ]

theorem s14_exExAnd_4_eq :
    holdoutsPipelineSafe ds14_exExAnd .both 67 (s14WrapEx (s14WrapEx (s14AndsAt 2 11 4))) = s14_exExAnd_4_list := by
  decide +kernel

end RayoFOA
