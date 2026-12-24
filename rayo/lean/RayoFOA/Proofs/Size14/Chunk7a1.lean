import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 7a1: `ex(not(eq))` at `sa = 1` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_exNotEq : List Decider :=
  [ pnfDecider, evalDecider 2 3, diophDecider 67 ]

theorem s14_exNotEq_1 :
    holdoutsPipelineSafe ds14_exNotEq .both 67 (s14WrapEx (s14WrapNot (s14EqsAt 1 11 1))) = [] := by
  decide +kernel

end RayoFOA
