import RayoFOA.Proofs.Size14.Chunk4a1
import RayoFOA.Proofs.Size14.ConstructorSplit

/-!
# Shared Decider Lists for Size 14 `Chunk7c` (`ex(not(ex(eq)))`)
-/

namespace RayoFOA

def ds14_c7c_12 : List Decider :=
  [ pnfDecider, exNotExWitnessDecider, higherLinearElimDecider, exNotExDecider ]

def ds14_c7c_35 : List Decider :=
  [ pnfDecider, exNotExWitnessDecider, higherLinearElimDecider
  , notExPolyIdentUnsatDecider, exNotExDecider, evalExactDecider 3 12 67
  , symPolyWitnessUnsatDecider, exNotExEqCommonFactorDecider
  , notExExModAndOvershootDecider ]

end RayoFOA
