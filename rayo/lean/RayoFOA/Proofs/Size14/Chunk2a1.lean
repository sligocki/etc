import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 2a1: `not(ex(eq))` at `sa = 1..2` (0 holdouts, 0 `sorry`)

Minimal profiled 3-decider list `[pnfDecider, diophDecider 67, notExParamExtDecider]`
decides 100% of `notExEq_1..2` (29,265 safe formulas) with minimal kernel work.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExEq_12 : List Decider :=
  [ pnfDecider, diophDecider 67, notExParamExtDecider ]

theorem s14_notExEq_1_t1 :
    holdoutsPipelineSafe ds14_notExEq_12 .both 67 (s14WrapNot (s14WrapEx (s14EqsAtByTag 1 11 1 1))) = [] := by
  decide +kernel

theorem s14_notExEq_1_t2 :
    holdoutsPipelineSafe ds14_notExEq_12 .both 67 (s14WrapNot (s14WrapEx (s14EqsAtByTag 1 11 1 2))) = [] := by
  decide +kernel

theorem s14_notExEq_1_t3 :
    holdoutsPipelineSafe ds14_notExEq_12 .both 67 (s14WrapNot (s14WrapEx (s14EqsAtByTag 1 11 1 3))) = [] := by
  decide +kernel

theorem s14_notExEq_2 :
    holdoutsPipelineSafe ds14_notExEq_12 .both 67 (s14WrapNot (s14WrapEx (s14EqsAt 1 11 2))) = [] := by
  decide +kernel

end RayoFOA
