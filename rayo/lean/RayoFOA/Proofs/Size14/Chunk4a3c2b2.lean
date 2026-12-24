import RayoFOA.Proofs.Size14.Chunk4a3c2b1

/-!
# Size 14 Chunk 4a3c2b2: `not(ex(ex(eq)))` at `a = y2 + x`, `b = x * v (sv = 5)` & `mul(2, 4)`
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_3_a8_mul15_v2 :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulU 2 (.add (.var 0) (.var 2)) (.var 2) 5)))) = [] := by
  decide +kernel

theorem s14_notExExEq_3_a8_mul24 :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulLe4a 2 (.add (.var 0) (.var 2)) 2 4)))) = [] := by
  decide +kernel

end RayoFOA
