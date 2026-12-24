import RayoFOA.Proofs.Size14.Chunk8b2a

/-!
# Size 14 Chunk 8b2d1: `ex(ex(not(ex(eq))))` at `sa = 1..2` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExNotExEq_1 :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAt 3 8 1))))) = [] := by
  decide +kernel

theorem s14_exExNotExEq_2 :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAt 3 8 2))))) = [] := by
  decide +kernel

end RayoFOA
