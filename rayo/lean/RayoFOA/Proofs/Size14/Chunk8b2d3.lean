import RayoFOA.Proofs.Size14.Chunk8b2a

/-!
# Size 14 Chunk 8b2d3: `ex(ex(not(ex(not|and|ex))))` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_exExNotExNot :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14WrapNot (enumPrunedFormulas 3 8)))))) = [] := by
  decide +kernel

theorem s14_exExNotExAnd_3 :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 3 8 3))))) = [] := by
  decide +kernel

theorem s14_exExNotExAnd_4 :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14AndsAt 3 8 4))))) = [] := by
  decide +kernel

theorem s14_exExNotExEx :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14WrapEx (enumPrunedFormulas 4 8)))))) = [] := by
  decide +kernel

end RayoFOA
