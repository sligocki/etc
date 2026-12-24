import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.Split

/-!
# Size 14 Chunk 8a5b1: `ex(ex(eq))` at `sa = 5`, `tag = 1`, `k = 1 mod 2` (`decide +kernel`, 1 holdout)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExEq_5_tag1_1_list : List (Formula 0) :=
  [ .ex (.ex (.eq (.mul (.var 0) (.succ (.succ (.var 1)))) (.succ (.mul (.var 2) (.succ (.succ (.var 1)))))))
  ]

theorem s14_exExEq_5_tag1_1_eq :
    holdoutsPipelineSafe ds14_exExEq_5 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 5 1 1 2))) = s14_exExEq_5_tag1_1_list := by
  decide +kernel

end RayoFOA
