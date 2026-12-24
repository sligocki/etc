import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_1_v1_sm :
    holdoutsPipelineSafe ds14_c5_1 .both 67
      (s14WrapEx (
        s14EqsSuccMulLe 1 (.var 1) 1 8 ++ s14EqsSuccMulLe 1 (.var 1) 2 7 ++
        s14EqsSuccMulLe 1 (.var 1) 3 6 ++ s14EqsSuccMulLe 1 (.var 1) 4 5)) = [] := by
  decide +kernel

end RayoFOA
