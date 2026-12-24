import RayoFOA.Proofs.Size14.Chunk8b3a

/-!
# Size 14 Chunk 8b3d3: `ex(ex(ex(ex(eq))))` at `sa = 1..2` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExExEx_eq1 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 4 8 1))))) = [] := by
  decide +kernel

theorem s14_exExExEx_eq2 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 4 8 2))))) = [] := by
  decide +kernel

end RayoFOA
