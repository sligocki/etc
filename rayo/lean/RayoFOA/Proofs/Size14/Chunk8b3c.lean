import RayoFOA.Proofs.Size14.Chunk8b3a

/-!
# Size 14 Chunk 8b3c: `ex(ex(ex(eq)))` at `sa = 2..4` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExExEq_2 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 3 9 2)))) = [] := by
  decide +kernel

theorem s14_exExExEq_3 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 3 9 3)))) = [] := by
  decide +kernel

theorem s14_exExExEq_4 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAt 3 9 4)))) = [] := by
  decide +kernel

end RayoFOA
