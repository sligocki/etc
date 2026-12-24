import RayoFOA.Proofs.Size14.Chunk8b3a

/-!
# Size 14 Chunk 8b3d1: `ex(ex(ex(not(...))))` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExExNot_eq12 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAt 3 8 1 ++ s14EqsAt 3 8 2))))) = [] := by
  decide +kernel

theorem s14_exExExNot_eq34 :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapNot (s14EqsAt 3 8 3 ++ s14EqsAt 3 8 4))))) = [] := by
  decide +kernel

theorem s14_exExExNot_rest :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapNot
        (s14AndsAt 3 8 3 ++ s14AndsAt 3 8 4 ++ s14WrapEx (enumPrunedFormulas 4 8)))))) = [] := by
  decide +kernel

end RayoFOA
