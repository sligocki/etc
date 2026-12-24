import RayoFOA.Proofs.Size14.Chunk4a1

/-!
# Size 14 Chunk 4a2: `not(ex(ex(eq)))` at `sa = 2`, `a ∈ {S0, Sy1}` (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ds14_notExExEq_2_noGrid : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExDom2Decider ]

def ds14_notExExEq_2_grid : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExDom2Decider
  , notExExGridDecider 2, notExExGridDecider 3 ]

theorem s14_notExExEq_2_s0 :
    holdoutsPipelineSafe ds14_notExExEq_2_noGrid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtA 2 10 2 (.succ .zero))))) = [] := by
  decide +kernel

theorem s14_notExExEq_2_sv1 :
    holdoutsPipelineSafe ds14_notExExEq_2_grid .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtA 2 10 2 (.succ (.var 1)))))) = [] := by
  decide +kernel

end RayoFOA
