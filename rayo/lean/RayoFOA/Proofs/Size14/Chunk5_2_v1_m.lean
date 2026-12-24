import RayoFOA.Proofs.Size14.Chunk5Defs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_2_v1_mul :
    holdoutsPipelineSafe ds14_c5_2 .both 67
      (s14WrapEx (
        s14EqsMulLe 1 (.succ (.var 1)) 1 8 ++ s14EqsMulLe 1 (.succ (.var 1)) 2 7 ++
        s14EqsMulLe 1 (.succ (.var 1)) 3 6 ++ s14EqsMulLe 1 (.succ (.var 1)) 4 5)) = [] := by
  decide +kernel

end RayoFOA
