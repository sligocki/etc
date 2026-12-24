import RayoFOA.Proofs.Size14.Chunk4a2
import RayoFOA.Proofs.Size14.Chunk4a1d

/-!
# Size 14 Chunk 4a2_Sy2b: `not(ex(ex(eq)))` at `sa = 2`, `a = Sy2`, `mul(2,5)` & `mul(3,4)` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_2_sv0_mul25 :
    holdoutsPipelineSafe ds14_notExExEq_2_grid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.succ (.var 0)) 2 5)))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv0_mul34 :
    holdoutsPipelineSafe ds14_notExExEq_2_grid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.succ (.var 0)) 3 4)))) = [] := by
  decide +kernel

end RayoFOA
