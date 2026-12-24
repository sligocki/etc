import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.ConstructorSplit

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_1_v2_sa :
    holdoutsPipelineSafe [ fastEx2Dec, exExPosDecider, fastExWitnessDecider, evalExactDecider 3 12 67, pnfDecider ] .both 67
      (s14WrapEx (s14WrapEx (s14EqsSuccAddLe 2 (.var 2) 1 7 ++ s14EqsSuccAddLe 2 (.var 2) 2 6 ++ s14EqsSuccAddLe 2 (.var 2) 3 5 ++ s14EqsSuccAddLe 2 (.var 2) 4 4))) = [] := by
  decide +kernel

end RayoFOA
