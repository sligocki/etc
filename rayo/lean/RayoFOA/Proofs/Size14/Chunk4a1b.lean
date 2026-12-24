import RayoFOA.Proofs.Size14.Chunk4a1

/-!
# Size 14 Chunk 4a1b: `not(ex(ex(eq)))` at `sa = 1`, `a = y1` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExExEq_1fast : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExDom2Decider
  , notExExMonoRhsWitnessDecider, notExExGridDecider 3 ]

theorem s14_notExExEq_1_v1 :
    holdoutsPipelineSafe ds14_notExExEq_1fast .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtA 2 10 1 (.var 1))))) = [] := by
  decide +kernel

end RayoFOA
