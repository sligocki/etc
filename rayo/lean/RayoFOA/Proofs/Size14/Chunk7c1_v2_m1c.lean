import RayoFOA.Proofs.Size14.Chunk7cDefs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c7c_1_v2_mul1c :
    holdoutsPipelineSafe [pnfDecider, exNotExWitnessDecider] .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsMulLe 2 (.var 2) 2 6)))) = [] := by
  decide +kernel

end RayoFOA
