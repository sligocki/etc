import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a3c2c: `not(ex(ex(eq)))` at `sa = 3`, `tag = 3`, bucket `14/18` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_3_tag3_k14_18 :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 3 14 18)))) = [] := by
  decide +kernel

end RayoFOA
