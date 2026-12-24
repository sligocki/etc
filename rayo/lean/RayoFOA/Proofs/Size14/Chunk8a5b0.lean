import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.Split

/-!
# Size 14 Chunk 8a5b0: `ex(ex(eq))` at `sa = 5`, `tag = 1`, `k = 0 mod 2` (`decide +kernel`, 9 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExEq_5_tag1_0_list : List (Formula 0) :=
  [ .ex (.ex (.eq (.mul (.var 0) (.succ (.succ (.var 2)))) (.succ (.mul (.var 1) (.succ (.succ (.var 2)))))))
  , .ex (.ex (.eq (.mul (.var 0) (.mul (.var 0) (.var 1))) (.succ (.add (.var 1) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.mul (.var 0) (.mul (.var 0) (.var 2))) (.succ (.add (.var 2) (.mul (.var 1) (.var 1))))))
  , .ex (.ex (.eq (.mul (.var 0) (.mul (.var 1) (.var 1))) (.succ (.add (.var 0) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.mul (.var 0) (.mul (.var 2) (.var 2))) (.succ (.add (.var 0) (.mul (.var 1) (.var 1))))))
  , .ex (.ex (.eq (.mul (.var 1) (.mul (.var 0) (.var 1))) (.succ (.add (.var 0) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.mul (.var 2) (.succ (.succ (.var 0)))) (.succ (.mul (.var 1) (.succ (.succ (.var 0)))))))
  , .ex (.ex (.eq (.mul (.var 2) (.mul (.var 0) (.var 0))) (.succ (.add (.var 2) (.mul (.var 1) (.var 1))))))
  , .ex (.ex (.eq (.mul (.var 2) (.mul (.var 0) (.var 2))) (.succ (.add (.var 0) (.mul (.var 1) (.var 1))))))
  ]

theorem s14_exExEq_5_tag1_0_eq :
    holdoutsPipelineSafe ds14_exExEq_5 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 5 1 0 2))) = s14_exExEq_5_tag1_0_list := by
  decide +kernel

end RayoFOA
