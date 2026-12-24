import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.ConstructorSplit

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_1_v1_sm :
    holdoutsPipelineSafe [ fastEx2Dec, exExPosDecider, fastExWitnessDecider, pnfDecider ] .both 67
      (s14WrapEx (s14WrapEx (s14EqsSuccMulLe 2 (.var 1) 1 7 ++ s14EqsSuccMulLe 2 (.var 1) 2 6 ++ s14EqsSuccMulLe 2 (.var 1) 3 5 ++ s14EqsSuccMulLe 2 (.var 1) 4 4))) = [] := by
  decide +kernel

end RayoFOA
