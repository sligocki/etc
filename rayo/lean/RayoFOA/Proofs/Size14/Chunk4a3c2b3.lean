import RayoFOA.Proofs.Size14.Chunk4a3c2b1

/-!
# Size 14 Chunk 4a3c2b3: `not(ex(ex(eq)))` at `a = y2 + x`, `mul(3, 3)` (1 holdout)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_3_a8_mul33_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))))
  ]

theorem s14_notExExEq_3_a8_mul33_eq :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulLe4a 2 (.add (.var 0) (.var 2)) 3 3)))) = s14_notExExEq_3_a8_mul33_list := by
  decide +kernel

end RayoFOA
