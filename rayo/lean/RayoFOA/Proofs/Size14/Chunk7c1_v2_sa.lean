import RayoFOA.Proofs.Size14.Chunk7cDefs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c7c_1_v2_succ :
    holdoutsPipelineSafe ds14_c7c_12 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsSucc 2 (.var 2) 8)))) = [] := by
  decide +kernel

theorem s14_c7c_1_v2_add :
    holdoutsPipelineSafe ds14_c7c_12 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAddLe 2 (.var 2) 1 7 ++ s14EqsAddLe 2 (.var 2) 2 6 ++
        s14EqsAddLe 2 (.var 2) 3 5 ++ s14EqsAddLe 2 (.var 2) 4 4)))) = [] := by
  decide +kernel

end RayoFOA
