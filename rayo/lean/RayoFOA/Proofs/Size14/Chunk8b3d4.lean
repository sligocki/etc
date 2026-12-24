import RayoFOA.Proofs.Size14.Chunk8b3a

/-!
# Size 14 Chunk 8b3d4: `ex(ex(ex(ex(eq))))` at `sa = 3..4` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExExEx_eq3 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 4 8 3))))) = [] := by
  decide +kernel

theorem s14_exExExEx_eq4 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 4 8 4))))) = [] := by
  decide +kernel

end RayoFOA
