import RayoFOA.Proofs.Size14.Chunk7a1

/-!
# Size 14 Chunk 7a2: `ex(not(eq))` at `sa = 2..5` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exNotEq_2 :
    holdoutsPipelineSafe ds14_exNotEq .both 67 (s14WrapEx (s14WrapNot (s14EqsAt 1 11 2))) = [] := by
  decide +kernel

theorem s14_exNotEq_3 :
    holdoutsPipelineSafe ds14_exNotEq .both 67 (s14WrapEx (s14WrapNot (s14EqsAt 1 11 3))) = [] := by
  decide +kernel

theorem s14_exNotEq_4 :
    holdoutsPipelineSafe ds14_exNotEq .both 67 (s14WrapEx (s14WrapNot (s14EqsAt 1 11 4))) = [] := by
  decide +kernel

theorem s14_exNotEq_5 :
    holdoutsPipelineSafe ds14_exNotEq .both 67 (s14WrapEx (s14WrapNot (s14EqsAt 1 11 5))) = [] := by
  decide +kernel

end RayoFOA
