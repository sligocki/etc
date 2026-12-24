import RayoFOA.Proofs.Size14.Chunk7cDefs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c7c_3_tag3_1 :
    holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAtByTagMod 2 10 3 3 1 6)))) = [] := by
  decide +kernel

end RayoFOA
