import RayoFOA.Proofs.Size14.Chunk8aDefs

/-!
# Size 14 Chunk 8a4b: `ex(ex(eq))` at `sa = 4`, `tag = 2` (`decide +kernel`, 9 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExEq_4_tag2_list : List (Formula 0) :=
  [ .ex (.ex (.eq (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 1))) (.add (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 1))) (.add (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 2))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.add (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.add (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 1))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.add (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 1))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.add (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 1))))))
  , .ex (.ex (.eq (.succ (.add (.var 1) (.var 2))) (.add (.var 2) (.mul (.var 0) (.mul (.var 0) (.var 1))))))
  ]

theorem s14_exExEq_4_tag2_eq :
    holdoutsPipelineSafe ds14_exExEq_4 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 4 2))) = s14_exExEq_4_tag2_list := by
  decide +kernel

end RayoFOA
