import RayoFOA.Proofs.Size14.Chunk8b2a

/-!
# Size 14 Chunk 8b2c: `ex(ex(not(eq)))` at `sa = 2..4` & `ex(ex(not(and)))` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExNotEq_2 :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAt 2 9 2)))) = [] := by
  decide +kernel

theorem s14_exExNotEq_3 :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAt 2 9 3)))) = [] := by
  decide +kernel

theorem s14_exExNotEq_4 :
    holdoutsPipelineSafe [pnfDecider] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAt 2 9 4)))) = [] := by
  decide +kernel

theorem s14_exExNotAnd_3 :
    holdoutsPipelineSafe [pnfDecider, evalExactDecider 3 12 67] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14AndsAt 2 9 3)))) = [] := by
  decide +kernel

theorem s14_exExNotAnd_4 :
    holdoutsPipelineSafe [pnfDecider, evalExactDecider 3 12 67] .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14AndsAt 2 9 4)))) = [] := by
  decide +kernel

end RayoFOA
