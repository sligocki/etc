import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.ConstructorSplit

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExEq_1_v1_m1 :
    holdoutsPipelineSafe [ fastEx2Dec, exExPosDecider, fastExWitnessDecider, pnfDecider ] .both 67
      (s14WrapEx (s14WrapEx (s14EqsMulLe 2 (.var 1) 1 8 ++ s14EqsMulLe 2 (.var 1) 2 7))) = [] := by
  decide +kernel

end RayoFOA
