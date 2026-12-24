import RayoFOA.Proofs.Size14.Chunk4a1

/-!
# Size 14 Chunk 8b2a: `ex(ex(not(eq)))` at `sa = 1`, `a ∈ {0, y2}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exExNot : List Decider :=
  [ pnfDecider, innerExTautDecider, exNotExDecider
  , exExNotExEqDecider, evalExactDecider 3 12 67 ]

theorem s14_exExNotEq_1_zero :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAtA 2 9 1 .zero)))) = [] := by
  decide +kernel

theorem s14_exExNotEq_1_v0 :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAtA 2 9 1 (.var 0))))) = [] := by
  decide +kernel

end RayoFOA
