import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 3a: `not(ex(not(eq)))` at `sa = 1..5` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExNotEq : List Decider :=
  [ pnfDecider, univInstDecider, forallExBoundDecider 67 ]

theorem s14_notExNotEq_1 :
    holdoutsPipelineSafe ds14_notExNotEq .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14EqsAt 1 10 1)))) = [] := by
  decide +kernel

theorem s14_notExNotEq_2 :
    holdoutsPipelineSafe ds14_notExNotEq .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14EqsAt 1 10 2)))) = [] := by
  decide +kernel

theorem s14_notExNotEq_3 :
    holdoutsPipelineSafe ds14_notExNotEq .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14EqsAt 1 10 3)))) = [] := by
  decide +kernel

theorem s14_notExNotEq_4 :
    holdoutsPipelineSafe ds14_notExNotEq .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14EqsAt 1 10 4)))) = [] := by
  decide +kernel

theorem s14_notExNotEq_5 :
    holdoutsPipelineSafe ds14_notExNotEq .both 67 (s14WrapNot (s14WrapEx (s14WrapNot (s14EqsAt 1 10 5)))) = [] := by
  decide +kernel

end RayoFOA
