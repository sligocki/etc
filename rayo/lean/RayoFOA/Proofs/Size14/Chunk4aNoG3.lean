import RayoFOA.Proofs.Size14.Split
import RayoFOA.Proofs.Size14.Chunk4a3

/-!
# Shared No-Grid3 Decider List for Low-Memory `Chunk4a` Splits
-/

namespace RayoFOA

def ds14_notExExEq_noG3 : List Decider :=
  [ pnfDecider, notExParamExtDecider, notExExDom2Decider
  , notExPolyIdentUnsatDecider, univInstDecider, diophDecider 67
  , notExAddBoundDecider 67, notExExParamWitnessDecider
  , quadSandwichDecider, conicDiscDecider, symPolyWitnessUnsatDecider
  , notExExQuadAndParityUnsatDecider, notExExGridDecider 2, notExExWitnessDecider ]

end RayoFOA
