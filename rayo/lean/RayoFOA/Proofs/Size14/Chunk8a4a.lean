import RayoFOA.Proofs.Size14.Chunk8aDefs

/-!
# Size 14 Chunk 8a4a: `ex(ex(eq))` at `sa = 4`, `tag ∈ {0, 1}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_4_tag0 :
    holdoutsPipelineSafe ds14_exExEq_4 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 4 0))) = [] := by
  decide +kernel

theorem s14_exExEq_4_tag1 :
    holdoutsPipelineSafe ds14_exExEq_4 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 4 1))) = [] := by
  decide +kernel

end RayoFOA
