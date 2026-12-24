import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a3b1b: `not(ex(ex(eq)))` at `sa = 3`, `tag = 2`, bucket `3/4` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_3_tag2_k3_4 :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 2 3 4)))) = [] := by
  decide +kernel

end RayoFOA
