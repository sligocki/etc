import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_2_v0_succ :
    holdoutsPipelineSafe ds14_c5_2 .both 67
      (s14WrapEx (s14EqsSucc 1 (.succ (.var 0)) 9)) = [] := by
  decide +kernel

theorem s14_c5_2_v0_add :
    holdoutsPipelineSafe ds14_c5_2 .both 67
      (s14WrapEx (
        s14EqsAddLe 1 (.succ (.var 0)) 1 8 ++ s14EqsAddLe 1 (.succ (.var 0)) 2 7 ++
        s14EqsAddLe 1 (.succ (.var 0)) 3 6 ++ s14EqsAddLe 1 (.succ (.var 0)) 4 5)) = [] := by
  decide +kernel

end RayoFOA
