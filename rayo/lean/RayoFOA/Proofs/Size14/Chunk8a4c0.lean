import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.Split

/-!
# Size 14 Chunk 8a4c0: `ex(ex(eq))` at `sa = 4`, `tag = 3`, `k = 0 mod 2` (`decide +kernel`, 4 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExEq_4_tag3_0_list : List (Formula 0) :=
  [ .ex (.ex (.eq (.succ (.add (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 1))) (.mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.mul (.var 1) (.mul (.var 1) (.add (.var 0) (.var 2))))))
  , .ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.mul (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))))
  ]

theorem s14_exExEq_4_tag3_0_eq :
    holdoutsPipelineSafe ds14_exExEq_4 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 4 3 0 2))) = s14_exExEq_4_tag3_0_list := by
  decide +kernel

end RayoFOA
