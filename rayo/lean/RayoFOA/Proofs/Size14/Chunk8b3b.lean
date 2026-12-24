import RayoFOA.Proofs.Size14.Chunk8b3a

/-!
# Size 14 Chunk 8b3b: `ex(ex(ex(eq)))` at `sa = 1`, `a ∈ {y1, x}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExExEq_1_v2 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAtA 3 9 1 (.var 2))))) = [] := by
  decide +kernel

theorem s14_exExExEq_1_v3 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAtA 3 9 1 (.var 3))))) = [] := by
  decide +kernel

end RayoFOA
