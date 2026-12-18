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
import RayoFOA.Deciders.Higher

/-!
# Standard `Decider` Pipeline Presets

Bundles the modular `Verdict`-producing deciders into `standardDeciders`.
To extend the pipeline for future sizes (e.g. `Size13+`) without invalidating
existing proof `.olean`s, append new `Decider` values locally in the new proof
file (`standardDeciders exBound k ++ [myNewDecider]`) and fold them in here when ready.

-- TODO(follow-up): Add `Deciders/MultiVarMod.lean` implementing Rust Stage 5.5a
-- multi-variable modular obstruction (`has_sol_mod_fixed_x` for `∃y1..yk. a = b`).
-/

namespace RayoFOA

/-- Fast, general-purpose `Verdict` decider list for both `Rayo_FOA` and `Mayo_FOA`. -/
def standardDeciders (exBound k : Nat) : List Decider :=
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

end RayoFOA
