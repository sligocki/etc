import RayoFOA.Proofs.Size14.Chunk8b2a

/-!
# Size 14 Chunk 8b2b: `ex(ex(not(eq)))` at `sa = 1`, `a ∈ {y1, x}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExNotEq_1_v1 :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAtA 2 9 1 (.var 1))))) = [] := by
  decide +kernel

theorem s14_exExNotEq_1_v2 :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAtA 2 9 1 (.var 2))))) = [] := by
  decide +kernel

end RayoFOA
