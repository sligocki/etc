import RayoFOA.Deciders.Pipeline
import RayoFOA.Deciders.FreeVar
import RayoFOA.Deciders.Eval
import RayoFOA.Deciders.EvalExact
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.PNF
import RayoFOA.Deciders.UnivInst
import RayoFOA.Deciders.PolyPos
import RayoFOA.Deciders.Conj
import RayoFOA.Deciders.Diophantine
import RayoFOA.Deciders.MultiVarMod
import RayoFOA.Deciders.Higher

/-!
# Versioned Standard `Decider` Pipelines

Bundles the modular `Verdict`-producing deciders into versioned standard
pipelines (`standardDecidersV1`, `standardDecidersV2`, ...), with
`standardDeciders` aliased to the latest version.

Proofs can pin a specific version (e.g. `standardDecidersV1`) so adding new
deciders in `V2+` never breaks or invalidates existing proof `.olean`s, and
older proofs can be upgraded to newer versions whenever desired to shrink
their manual holdout lists.
-/

namespace RayoFOA

/-- V1 standard pipeline (used by `Small`, `Size9`, `Size10`). -/
def standardDecidersV1 (exBound k : Nat) : List Decider :=
  [ freeVarDecider
  , evalDecider exBound k
  , polyQFDecider
  , pnfDecider
  , univInstDecider
  , conjDecider k
  , diophDecider k
  , unitSuccDecider
  , higherDecider
  , higherExtDecider
  , polyPosDecider
  , evalExactDecider 3 12 k
  ]

/-- V2 standard pipeline: adds multi-variable modular obstruction (`MultiVarMod`),
    bivariate bounds (`bivMod`, `notExAddBound`, `exBivBound`), and higher-quantifier
    refutation (`forallExUnsat`, `forallExBound`, `exNotEx`), with cheap deciders
    ordered before `evalExactDecider` for lower memory and faster kernel `decide`. -/
def standardDecidersV2 (exBound k : Nat) : List Decider :=
  [ freeVarDecider
  , evalDecider 2 3
  , polyQFDecider
  , pnfDecider
  , univInstDecider
  , conjDecider k
  , diophDecider k
  , unitSuccDecider
  , bivModDecider
  , multiVarModDecider
  , notExAddBoundDecider k
  , exBivBoundDecider k
  , higherDecider
  , higherExtDecider
  , forallExUnsatDecider
  , forallExBoundDecider k
  , exNotExDecider
  , polyPosDecider
  , evalDecider exBound k
  , evalExactDecider 3 12 k
  ]

/-- Alias to the latest standard pipeline version. -/
abbrev standardDeciders (exBound k : Nat) : List Decider :=
  standardDecidersV2 exBound k

end RayoFOA
