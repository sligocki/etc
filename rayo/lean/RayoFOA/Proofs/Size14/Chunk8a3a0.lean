import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_3_tag0 :
    holdoutsPipelineSafe ds14_exExEq_3 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 3 0))) = [] := by
  decide +kernel

theorem s14_exExEq_3_tag1_0 :
    holdoutsPipelineSafe ds14_exExEq_3 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 3 1 0 3))) = [] := by
  decide +kernel

end RayoFOA
