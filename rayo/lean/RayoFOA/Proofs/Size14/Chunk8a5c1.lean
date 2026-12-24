import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.Split

/-!
# Size 14 Chunk 8a5c1: `ex(ex(eq))` at `sa = 5`, `tag = 3`, `k = 1 mod 2` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_5_tag3_1 :
    holdoutsPipelineSafe ds14_exExEq_5 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 5 3 1 2))) = [] := by
  decide +kernel

end RayoFOA
