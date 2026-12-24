import RayoFOA.Proofs.Size14.Chunk7cDefs

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def mulU (a0 u : Term 2) (sv : Nat) : List (Formula 2) :=
  (enumPrunedTerms 2 sv).flatMap fun v =>
    if v.isZero || v.isOne then [] else [.eq a0 (.mul u v)]

theorem s14_c7c_1_v2_mul1b :
    holdoutsPipelineSafe [pnfDecider, exNotExWitnessDecider] .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        mulU (.var 2) (.var 1) 7 ++ mulU (.var 2) (.var 2) 7)))) = [] := by
  decide +kernel

end RayoFOA
