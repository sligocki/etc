import RayoFOA.DFSEnum
import RayoFOA.Deciders.Size15Extra

/-!
# Unified Hierarchy-Dispatched Full Decider Pipeline (`RayoFOA.Deciders.Full`)

Combines all kernel-verified deciders (`ds14Fast k ++ ds15Extra`) and routes each
formula in O(1) time via `dispatchByHier` to only the deciders relevant to its
arithmetic-hierarchy prefix (`Δ₀`, `Σ₁`, `Π₁`, `Σ₂`, `Π₂`, `higher`, `boolComb`).

This avoids running ~85 deciders sequentially on every leaf during `decide +kernel`,
dramatically reducing both wall-clock time and kernel WHNF memory.
-/

namespace RayoFOA

/-- Fast quantifier-free (`Δ₀`: `eq`, `not(eq)`) decider pipeline. -/
def dsFull_delta0 : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider ]

/-- Top-level Boolean combination (`and`, `not(and)`) decider pipeline. -/
def dsFull_boolComb (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider
  , topAndRefuteDecider, topAndSubRefuteDecider k, conjDecider k
  , conjSubstDecider, conjSubst2Decider, conjCancelSubstDecider
  , evalExactDecider 3 12 k ]

/-- `Σ₁` (`ex(eq)`, `ex(ex(eq))`, `ex(not(eq))`, `ex(and)`) decider pipeline. -/
def dsFull_sigma1 (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, fastExWitnessDecider, exLinY1WitnessDecider k
  , pnfDecider, polyPosDecider, diophDecider k, unitSuccDecider, bivModDecider
  , bivModExtDecider, bivDivRefuteDecider, exBivBoundDecider k, mulFactorDivDecider
  , exExPosDecider, exExPosXSplitDecider, multiVarModDecider, exAndFlattenDecider
  , exExAndSubstDecider, conjDecider k, conjSubstDecider, conjSubst2Decider
  , conjCancelSubstDecider, exConjTripleAndMulSplitDecider, exConjForceZeroUnsatDecider
  , exNotEqEqForceUnsatDecider, exNotEqForceTwoZeroUnsatDecider, exSuccDivSelfDecider
  , succEqVarMulPairDecider, quadSandwichDecider, conicDiscDecider
  , symPolyWitnessUnsatDecider, qrFactorDecider, monotoneSandwichDecider
  , exSubstXConjDecider, evalExactDecider 3 12 k ]

/-- `Π₁` (`not(ex(eq))`, `not(ex(ex(eq)))`, `not(ex(not(eq)))`, `not(ex(and))`) pipeline. -/
def dsFull_pi1 (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, univInstDecider, pnfDecider
  , notExParamExtDecider, notExAndWitnessDecider, notExAndFirstUnsatDecider
  , notExExWitnessDecider, notExExAndWitnessDecider, notExExModAndOvershootDecider
  , notExAddBoundDecider k, notExPolyIdentUnsatDecider, notExAndNotNotOvershootDecider
  , notExExDom2Decider, notExExGridDecider 3, paramWitnessDecider
  , notExExParamWitnessDecider, notExAndExEqWitnessDecider, notExExNotEqEqDecider
  , notExEqCommonXFactorDecider, notExAndNotEqExEqUnsatDecider
  , notExExAndEqSymUnsatDecider, notExExQuadAndParityUnsatDecider
  , notExEqFactorXUnsatDecider, notExExMonoRhsWitnessDecider
  , forall1AndFirstBoundDecider, exSubstXConjDecider
  , higherDecider, higherExtDecider, higherLinearElimDecider
  , forallExUnsatDecider, forallExBoundDecider k
  , evalExactDecider 3 12 k ]

/-- `Σ₂` (`ex(not(ex _))`, `ex(ex(not(ex _)))`) decider pipeline. -/
def dsFull_sigma2 (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, pnfDecider, innerExTautDecider
  , exNotExWitnessDecider, exNotExDecider, exForallEq2Decider
  , exForallEqBoundDecider k, exForall2EqDecider k, exForallExInstDecider
  , exForallExLinearDecider, exNotExExDomDecider, exNotExExGridDomDecider
  , ex1Forall1AndUnsatDecider, exNotEx3EqWitnessDecider
  , exNotExNotEqLinCombDecider, exExNotExEqDecider, exExNotExExTrivUnsatDecider
  , exNotExExAndEqWitnessDecider, exForallExModAndForceUnsatDecider
  , exNotExExEqSymUnsatDecider, exNotExEqCommonFactorDecider
  , exForall2AndEqUnsatDecider, exNotExExAndNotEqEqUnsatDecider
  , exForallExSplitUnsatDecider, higherDecider, higherExtDecider
  , higherLinearElimDecider, evalExactDecider 3 12 k ]

/-- `Π₂` (`not(ex(not(ex _)))`) decider pipeline. -/
def dsFull_pi2 (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, pnfDecider, univInstDecider
  , notExNotExParamDecider, forallExUnsatDecider, forallExBoundDecider k
  , forallExDom2Decider, forallExDiv2DomDecider, forallExOvershootAndModDecider
  , forallExNeqWitnessDecider, forall2ExInstDecider k, forall1Ex2InstDecider
  , forall1Ex1GenInstDecider k, forall2ExNeqDecider, forall2ExSymInstDecider
  , forall1Ex1NotAndDecider, forall1Ex1QuadUnsatDecider
  , forall1Ex1Forall1NeqDecider, forall1Ex1ConstWitnessDecider
  , forall1Ex1NotEqEqUnsatDecider, forall1Ex1Forall1UnsatDecider
  , fourQuantOvershootModDecider, higherDecider, higherExtDecider
  , higherLinearElimDecider, evalExactDecider 3 12 k ]

/-- Deeper quantifier prefixes (`3+` quantifiers / mixed alternations). -/
def dsFull_higher (k : Nat) : List Decider :=
  ds14Fast k ++ ds15Extra

/-- Arithmetic-hierarchy dispatch table for the full decider set. -/
def fullHierTable (k : Nat) : HierClass → List Decider
  | .delta0   => dsFull_delta0
  | .boolComb => dsFull_boolComb k
  | .sigma1   => dsFull_sigma1 k
  | .pi1      => dsFull_pi1 k
  | .sigma2   => dsFull_sigma2 k
  | .pi2      => dsFull_pi2 k
  | .higher   => dsFull_higher k

/-- Full kernel-verified decider pipeline, dispatched in O(1) by arithmetic hierarchy. -/
def dsFull (k : Nat) : List Decider :=
  [ dispatchByHier (fullHierTable k) .both k ]

end RayoFOA
