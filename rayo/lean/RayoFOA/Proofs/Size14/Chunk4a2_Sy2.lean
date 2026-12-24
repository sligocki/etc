import RayoFOA.Proofs.Size14.Chunk4a2
import RayoFOA.Proofs.Size14.Chunk4a1d

/-!
# Size 14 Chunk 4a2_Sy2: `not(ex(ex(eq)))` at `sa = 2`, `a = Sy2`, `tag ∈ {0,1,2}` & `mul(1,6)` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_2_sv0_tag0 :
    holdoutsPipelineSafe ds14_notExExEq_2_noGrid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 0)) 0)))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv0_tag1 :
    holdoutsPipelineSafe ds14_notExExEq_2_noGrid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 0)) 1)))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv0_tag2 :
    holdoutsPipelineSafe ds14_notExExEq_2_noGrid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 0)) 2)))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv0_mul16 :
    holdoutsPipelineSafe ds14_notExExEq_2_grid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.succ (.var 0)) 1 6)))) = [] := by
  decide +kernel

end RayoFOA
