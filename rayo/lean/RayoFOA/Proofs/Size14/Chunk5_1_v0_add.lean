import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_1_v0_add :
    holdoutsPipelineSafe ds14_c5_1 .both 67
      (s14WrapEx (
        s14EqsAddLe 1 (.var 0) 1 9 ++ s14EqsAddLe 1 (.var 0) 2 8 ++
        s14EqsAddLe 1 (.var 0) 3 7 ++ s14EqsAddLe 1 (.var 0) 4 6 ++
        s14EqsAddLe 1 (.var 0) 5 5)) = [] := by
  decide +kernel

end RayoFOA
