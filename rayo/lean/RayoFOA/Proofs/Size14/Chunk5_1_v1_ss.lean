import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_1_v1_ss :
    holdoutsPipelineSafe ds14_c5_1 .both 67
      (s14WrapEx (s14EqsSuccSucc 1 (.var 1) 9)) = [] := by
  decide +kernel

theorem s14_c5_1_v1_sa :
    holdoutsPipelineSafe ds14_c5_1 .both 67
      (s14WrapEx (
        s14EqsSuccAddLe 1 (.var 1) 1 8 ++ s14EqsSuccAddLe 1 (.var 1) 2 7 ++
        s14EqsSuccAddLe 1 (.var 1) 3 6 ++ s14EqsSuccAddLe 1 (.var 1) 4 5)) = [] := by
  decide +kernel

end RayoFOA
