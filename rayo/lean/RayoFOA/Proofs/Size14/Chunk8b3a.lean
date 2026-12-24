import RayoFOA.Proofs.Size14.Chunk4a1

/-!
# Size 14 Chunk 8b3a: `ex(ex(ex(eq)))` at `sa = 1`, `a ∈ {0, y3, y2}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exExEx : List Decider :=
  [ pnfDecider, evalDecider 2 3 ]

theorem s14_exExExEq_1_zero :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAtA 3 9 1 .zero)))) = [] := by
  decide +kernel

theorem s14_exExExEq_1_v0 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAtA 3 9 1 (.var 0))))) = [] := by
  decide +kernel

theorem s14_exExExEq_1_v1 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14EqsAtA 3 9 1 (.var 1))))) = [] := by
  decide +kernel

end RayoFOA
