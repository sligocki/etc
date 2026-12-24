import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 4a1: `not(ex(ex(eq)))` at `sa = 1` (`a ∈ {0, y2}`) (`decide +kernel`, 0 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14EqsAtA (d s' sa : Nat) (a0 : Term d) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedTerms d sb).flatMap fun b =>
    if sa < sb || a0.cmp b == .lt then [.eq a0 b] else []

def ds14_notExExEq_12 : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExWitnessDecider
  , notExExDom2Decider, notExExMonoRhsWitnessDecider, notExExGridDecider 3 ]

theorem s14_notExExEq_1_zero :
    holdoutsPipelineSafe ds14_notExExEq_12 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtA 2 10 1 .zero)))) = [] := by
  decide +kernel

theorem s14_notExExEq_1_v0 :
    holdoutsPipelineSafe ds14_notExExEq_12 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtA 2 10 1 (.var 0))))) = [] := by
  decide +kernel

end RayoFOA
