import RayoFOA.Proofs.Size14.Chunk7cDefs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c7c_1_v1_mul :
    holdoutsPipelineSafe ds14_c7c_12 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsMulLe 2 (.var 1) 1 7 ++ s14EqsMulLe 2 (.var 1) 2 6 ++
        s14EqsMulLe 2 (.var 1) 3 5 ++ s14EqsMulLe 2 (.var 1) 4 4)))) = [] := by
  decide +kernel

end RayoFOA
