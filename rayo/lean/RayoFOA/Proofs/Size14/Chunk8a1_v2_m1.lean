import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.ConstructorSplit

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_1_v2_m1 :
    holdoutsPipelineSafe [ fastEx2Dec, exExPosDecider, fastExWitnessDecider, evalExactDecider 3 12 67, pnfDecider ] .both 67
      (s14WrapEx (s14WrapEx (s14EqsMulLe 2 (.var 2) 1 8 ++ s14EqsMulLe 2 (.var 2) 2 7))) = [] := by
  decide +kernel

end RayoFOA
