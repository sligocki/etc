import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_2_s0_succ :
    holdoutsPipelineSafe ds14_c5_2 .both 67
      (s14WrapEx (s14EqsSucc 1 (.succ .zero) 9)) = [] := by
  decide +kernel

theorem s14_c5_2_s0_add :
    holdoutsPipelineSafe ds14_c5_2 .both 67
      (s14WrapEx (
        s14EqsAddLe 1 (.succ .zero) 1 8 ++ s14EqsAddLe 1 (.succ .zero) 2 7 ++
        s14EqsAddLe 1 (.succ .zero) 3 6 ++ s14EqsAddLe 1 (.succ .zero) 4 5)) = [] := by
  decide +kernel

end RayoFOA
