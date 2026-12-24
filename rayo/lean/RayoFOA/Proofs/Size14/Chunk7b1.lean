import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 7b1: `ex(not(and))` & `ex(not(ex(and)))` (`decide +kernel`, 31 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exNotAnd : List Decider :=
  [ pnfDecider, evalDecider 2 3, evalExactDecider 3 12 67 ]

def ds14_exNotExAnd : List Decider :=
  [ pnfDecider, notExAndNotNotOvershootDecider, evalExactDecider 3 12 67 ]

theorem s14_exNotAnd_3 :
    holdoutsPipelineSafe ds14_exNotAnd .both 67 (s14WrapEx (s14WrapNot (s14AndsAt 1 11 3))) = [] := by
  decide +kernel

theorem s14_exNotAnd_4 :
    holdoutsPipelineSafe ds14_exNotAnd .both 67 (s14WrapEx (s14WrapNot (s14AndsAt 1 11 4))) = [] := by
  decide +kernel

def s14_exNotAnd_5_list : List (Formula 0) :=
  [ .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.not (.eq .zero (.succ (.succ (.var 1)))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.not (.eq (.var 1) (.succ (.succ (.var 1)))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.eq .zero (.mul (.var 0) (.var 2))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.eq (.var 0) (.mul (.var 0) (.var 2))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.eq (.var 2) (.add (.var 0) (.var 2))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.eq (.var 2) (.mul (.var 0) (.var 2))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.eq (.succ (.var 0)) (.succ (.var 2))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.not (.eq (.var 0) (.succ (.var 2)))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.not (.eq (.var 2) (.succ (.var 0)))))))
  ]

theorem s14_exNotAnd_5_eq :
    holdoutsPipelineSafe ds14_exNotAnd .both 67 (s14WrapEx (s14WrapNot (s14AndsAt 1 11 5))) = s14_exNotAnd_5_list := by
  decide +kernel

theorem s14_exNotExAnd_3 :
    holdoutsPipelineSafe ds14_exNotExAnd .both 67 (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 2 10 3)))) = [] := by
  decide +kernel

def s14_exNotExAnd_4_list : List (Formula 0) :=
  [ .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 3)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 3)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 3) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 3) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.ex (.eq (.var 2) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.mul (.var 2) (.var 2)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 3)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 3)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 3) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 3) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.not (.eq (.var 0) (.mul (.var 1) (.var 1)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.ex (.eq (.var 2) (.mul (.var 0) (.var 1)))))))
  ]

theorem s14_exNotExAnd_4_eq :
    holdoutsPipelineSafe ds14_exNotExAnd .both 67 (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 2 10 4)))) = s14_exNotExAnd_4_list := by
  decide +kernel

def s14_exNotExAnd_5_list : List (Formula 0) :=
  [ .ex (.not (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.mul (.var 1) (.var 2))) (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.mul (.var 1) (.var 2))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  ]

theorem s14_exNotExAnd_5_eq :
    holdoutsPipelineSafe ds14_exNotExAnd .both 67 (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 2 10 5)))) = s14_exNotExAnd_5_list := by
  decide +kernel

end RayoFOA
