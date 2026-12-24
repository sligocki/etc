import RayoFOA.Proofs.Size14.Chunk8aDefs

/-!
# Size 14 Chunk 8a5a: `ex(ex(eq))` at `sa = 5`, `tag ∈ {0, 2}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_5_tag0 :
    holdoutsPipelineSafe ds14_exExEq_5 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 5 0))) = [] := by
  decide +kernel

theorem s14_exExEq_5_tag2 :
    holdoutsPipelineSafe ds14_exExEq_5 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 5 2))) = [] := by
  decide +kernel

end RayoFOA
