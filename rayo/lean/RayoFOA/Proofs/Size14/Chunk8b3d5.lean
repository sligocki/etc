import RayoFOA.Proofs.Size14.Chunk8b3a

/-!
# Size 14 Chunk 8b3d5: `ex(ex(ex(ex(not|and|ex))))` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExExEx_not :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapNot (enumPrunedFormulas 4 8)))))) = [] := by
  decide +kernel

theorem s14_exExExEx_and :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14AndsAt 4 8 3 ++ s14AndsAt 4 8 4))))) = [] := by
  decide +kernel

theorem s14_exExExEx_ex :
    holdoutsPipelineSafe ds14_exExEx .both 67
      (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (s14WrapEx (enumPrunedFormulas 5 8)))))) = [] := by
  decide +kernel

end RayoFOA
