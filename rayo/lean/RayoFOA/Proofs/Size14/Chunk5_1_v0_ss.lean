import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_1_v0_ss :
    holdoutsPipelineSafe ds14_c5_1 .both 67
      (s14WrapEx (s14EqsSuccSucc 1 (.var 0) 9)) = [] := by
  decide +kernel

theorem s14_c5_1_v0_sa :
    holdoutsPipelineSafe ds14_c5_1 .both 67
      (s14WrapEx (
        s14EqsSuccAddLe 1 (.var 0) 1 8 ++ s14EqsSuccAddLe 1 (.var 0) 2 7 ++
        s14EqsSuccAddLe 1 (.var 0) 3 6 ++ s14EqsSuccAddLe 1 (.var 0) 4 5)) = [] := by
  decide +kernel

end RayoFOA
