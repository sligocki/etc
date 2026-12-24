import RayoFOA.Proofs.Size14.Chunk8b1

/-!
# Size 14 Chunk 8b1b: `ex(ex(and))` at `sa = 5` (`decide +kernel`, 17 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExAnd_5_list : List (Formula 0) :=
  [ .ex (.ex (.and (.eq .zero (.add (.var 0) (.var 1))) (.not (.eq (.var 0) (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.and (.eq .zero (.add (.var 0) (.var 1))) (.not (.eq (.var 1) (.mul (.var 0) (.var 2))))))
  , .ex (.ex (.and (.eq .zero (.mul (.var 0) (.var 1))) (.eq (.succ (.var 2)) (.mul (.var 0) (.var 1)))))
  , .ex (.ex (.and (.eq .zero (.add (.var 0) (.var 2))) (.not (.eq (.var 0) (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.and (.eq .zero (.add (.var 0) (.var 2))) (.not (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .ex (.ex (.and (.eq .zero (.mul (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.eq (.succ (.var 0)) (.mul (.var 0) (.var 1)))))
  , .ex (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.eq (.succ (.var 0)) (.mul (.var 0) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 0) (.add (.var 1) (.var 2))) (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .ex (.ex (.and (.eq (.var 0) (.mul (.var 1) (.var 2))) (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .ex (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 0))) (.eq (.var 0) (.succ (.succ (.succ (.var 2)))))))
  , .ex (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 2))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 1)))))
  , .ex (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 2))) (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .ex (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 2))) (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .ex (.ex (.and (.eq (.var 2) (.add (.var 0) (.var 1))) (.eq (.succ (.var 2)) (.mul (.var 0) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 2) (.add (.var 0) (.var 1))) (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .ex (.ex (.and (.eq (.var 2) (.mul (.var 0) (.var 1))) (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  ]

theorem s14_exExAnd_5_eq :
    holdoutsPipelineSafe ds14_exExAnd .both 67 (s14WrapEx (s14WrapEx (s14AndsAt 2 11 5))) = s14_exExAnd_5_list := by
  decide +kernel

end RayoFOA
