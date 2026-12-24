import RayoFOA.Proofs.Size14.Chunk4a2

/-!
# Size 14 Chunk 4a2_Sx1: `not(ex(ex(eq)))` at `sa = 2`, `a = Sx`, `tag ∈ {0,1,2}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_2_sv2_tag0 :
    holdoutsPipelineSafe ds14_notExExEq_2_noGrid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 2)) 0)))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv2_tag1 :
    holdoutsPipelineSafe ds14_notExExEq_2_grid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 2)) 1)))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv2_tag2 :
    holdoutsPipelineSafe ds14_notExExEq_2_grid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 2 (.succ (.var 2)) 2)))) = [] := by
  decide +kernel

end RayoFOA
