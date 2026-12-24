import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.ConstructorSplit

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_2_v1_succ :
    holdoutsPipelineSafe ds14_exExEq_2 .both 67
      (s14WrapEx (s14WrapEx (s14EqsSucc 2 (.succ (.var 1)) 8))) = [] := by
  decide +kernel

theorem s14_exExEq_2_v1_add :
    holdoutsPipelineSafe ds14_exExEq_2 .both 67
      (s14WrapEx (s14WrapEx (
        s14EqsAddLe 2 (.succ (.var 1)) 1 7 ++ s14EqsAddLe 2 (.succ (.var 1)) 2 6 ++
        s14EqsAddLe 2 (.succ (.var 1)) 3 5 ++ s14EqsAddLe 2 (.succ (.var 1)) 4 4))) = [] := by
  decide +kernel

end RayoFOA
