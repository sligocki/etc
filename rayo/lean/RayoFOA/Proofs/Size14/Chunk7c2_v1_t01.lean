import RayoFOA.Proofs.Size14.Chunk7cDefs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c7c_2_v1_t0 :
    holdoutsPipelineSafe ds14_c7c_12 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 1)) 0)))) = [] := by
  decide +kernel

theorem s14_c7c_2_v1_t1 :
    holdoutsPipelineSafe ds14_c7c_12 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 1)) 1)))) = [] := by
  decide +kernel

end RayoFOA
