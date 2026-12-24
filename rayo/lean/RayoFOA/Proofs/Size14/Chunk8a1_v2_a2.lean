import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.ConstructorSplit

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_1_v2_a2 :
    holdoutsPipelineSafe [ fastEx2Dec, exExPosDecider, fastExWitnessDecider, evalExactDecider 3 12 67, pnfDecider ] .both 67
      (s14WrapEx (s14WrapEx (s14EqsAddLe 2 (.var 2) 3 6 ++ s14EqsAddLe 2 (.var 2) 4 5))) = [] := by
  decide +kernel

end RayoFOA
