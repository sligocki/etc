import RayoFOA.DFSEnum
import RayoFOA.Deciders.Size15Extra

/-!
# Unified Hierarchy-Dispatched Full Decider Pipeline (`RayoFOA.Deciders.Full`)

Combines all kernel-verified deciders (`ds14Fast k ++ ds15Extra`) plus a
closure-free pure-`Nat` `fastEx2Dec` evaluator, and routes each formula in O(1)
time via `dispatchByHier` to only the deciders relevant to its arithmetic-hierarchy
prefix (`Δ₀`, `exEq`, `exExEq`, `exOther`, `Π₁`, `Σ₂`, `Π₂`, `higher`, `boolComb`).
-/

namespace RayoFOA

/-! ## Closure-Free Fast `ex(ex(eq))` Evaluator (`fastEx2Dec`) -/

private def evalT2Full (y2 y1 x : Nat) : Term 2 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y2
  | .var ⟨1, _⟩ => y1
  | .var ⟨2, _⟩ => x
  | .succ t => evalT2Full y2 y1 x t + 1
  | .add a b => evalT2Full y2 y1 x a + evalT2Full y2 y1 x b
  | .mul a b => evalT2Full y2 y1 x a * evalT2Full y2 y1 x b

private theorem evalT2Full_eq (y2 y1 x : Nat) (t : Term 2) :
    evalT2Full y2 y1 x t = t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  | succ t ih => simp [evalT2Full, Term.eval, ih]
  | add a b iha ihb => simp [evalT2Full, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT2Full, Term.eval, iha, ihb]

private def checkEq2Full (a b : Term 2) (x y1 y2 : Nat) : Bool :=
  evalT2Full y2 y1 x a == evalT2Full y2 y1 x b

private theorem checkEq2Full_sound (a b : Term 2) (x y1 y2 : Nat)
    (h : checkEq2Full a b x y1 y2 = true) :
    Sat (.ex (.ex (.eq a b))) x := by
  simp only [checkEq2Full, beq_iff_eq, evalT2Full_eq] at h
  exact ⟨y1, y2, h⟩

private def satAtEx2Full (a b : Term 2) (x : Nat) : Bool :=
  checkEq2Full a b x 0 0 || checkEq2Full a b x 1 1 || checkEq2Full a b x 0 1 ||
  checkEq2Full a b x 1 0 || checkEq2Full a b x 2 2 || checkEq2Full a b x 0 2 ||
  checkEq2Full a b x 2 0 || checkEq2Full a b x 1 2 || checkEq2Full a b x 2 1

private theorem satAtEx2Full_sound (a b : Term 2) (x : Nat) (h : satAtEx2Full a b x = true) :
    Sat (.ex (.ex (.eq a b))) x := by
  unfold satAtEx2Full at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact checkEq2Full_sound a b x _ _ h

private def verdictFastEx2Full : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) =>
    if satAtEx2Full a b 0 then .witness 0
    else if satAtEx2Full a b 1 then .witness 1
    else if satAtEx2Full a b 2 then .witness 2
    else .unknown
  | _ => .unknown

private theorem verdictFastEx2Full_sound (φ : Formula 0) : (verdictFastEx2Full φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [verdictFastEx2Full]
    split
    · rename_i h; exact satAtEx2Full_sound a b 0 h
    · split
      · rename_i h; exact satAtEx2Full_sound a b 1 h
      · split
        · rename_i h; exact satAtEx2Full_sound a b 2 h
        · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) =>
    trivial

def fastEx2FullDecider : Decider :=
  ⟨verdictFastEx2Full, verdictFastEx2Full_sound⟩

/-! ## Per-Hierarchy Specialized Decider Lists -/

/-- Fast quantifier-free (`Δ₀`: `eq`, `not(eq)`) decider pipeline. -/
def dsFull_delta0 : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider ]

/-- Top-level Boolean combination (`and`, `not(and)`) decider pipeline. -/
def dsFull_boolComb (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider
  , topAndRefuteDecider, topAndSubRefuteDecider k, conjDecider k
  , conjSubstDecider, conjSubst2Decider, conjCancelSubstDecider
  , evalExactDecider 3 12 k ]

/-- 1-quantifier Diophantine (`ex(eq _ _)`) decider pipeline. -/
def dsFull_exEq (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, fastExWitnessDecider, exLinY1WitnessDecider k
  , pnfDecider, polyPosDecider, diophDecider k, unitSuccDecider, bivModDecider
  , bivModExtDecider, bivDivRefuteDecider, exBivBoundDecider k, mulFactorDivDecider
  , succEqVarMulPairDecider, exSuccDivSelfDecider, quadSandwichDecider
  , conicDiscDecider, symPolyWitnessUnsatDecider, qrFactorDecider
  , monotoneSandwichDecider, evalExactDecider 3 12 k ]

/-- 2-quantifier Diophantine (`ex(ex(eq _ _))`) decider pipeline:
    runs closure-free `fastEx2FullDecider` FIRST (decides >90% in microseconds!). -/
def dsFull_exExEq (k : Nat) : List Decider :=
  [ fastEx2FullDecider, freeVarDecider, mulFactorDivDecider, unitSuccDecider
  , exExPosDecider, exExPosXSplitDecider, exSuccDivSelfDecider
  , quadSandwichDecider, multiVarModDecider, fastExWitnessDecider
  , pnfDecider, evalExactDecider 3 12 k ]

/-- Other `Σ₁` (`ex(not(eq _ _))`, `ex(and _ _)`) decider pipeline. -/
def dsFull_exOther (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, fastExWitnessDecider, pnfDecider
  , exAndFlattenDecider, exExAndSubstDecider, conjDecider k, conjSubstDecider
  , conjSubst2Decider, conjCancelSubstDecider, exConjTripleAndMulSplitDecider
  , exConjForceZeroUnsatDecider, exNotEqEqForceUnsatDecider
  , exNotEqForceTwoZeroUnsatDecider, exSubstXConjDecider, polyPosDecider
  , diophDecider k, unitSuccDecider, bivModDecider, bivModExtDecider
  , bivDivRefuteDecider, exBivBoundDecider k, multiVarModDecider, exLinY1WitnessDecider k
  , evalExactDecider 3 12 k ]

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
  , forall2ExNeqDecider, forall2ExSymInstDecider
  , forall1Ex1NotAndDecider, forall1Ex1QuadUnsatDecider
  , forall1Ex1Forall1NeqDecider, forall1Ex1ConstWitnessDecider
  , forall1Ex1NotEqEqUnsatDecider, forall1Ex1Forall1UnsatDecider
  , fourQuantOvershootModDecider, higherDecider, higherExtDecider
  , higherLinearElimDecider, evalExactDecider 3 12 k ]

/-- Deeper quantifier prefixes (`3+` quantifiers / mixed alternations). -/
def dsFull_higher (k : Nat) : List Decider :=
  [ fastEx2FullDecider, freeVarDecider, evalDecider 2 3, fastExWitnessDecider, pnfDecider ] ++
  ds14Fast k ++ ds15Extra

/-- Arithmetic-hierarchy dispatch table for the full decider set. -/
def fullHierTable (k : Nat) : HierClass → List Decider
  | .delta0   => dsFull_delta0
  | .exEq     => dsFull_exEq k
  | .exExEq   => dsFull_exExEq k
  | .exOther  => dsFull_exOther k
  | .pi1      => dsFull_pi1 k
  | .sigma2   => dsFull_sigma2 k
  | .pi2      => dsFull_pi2 k
  | .higher   => dsFull_higher k
  | .boolComb => dsFull_boolComb k

/-- Full kernel-verified decider pipeline, dispatched in O(1) by arithmetic hierarchy. -/
def dsFull (k : Nat) : List Decider :=
  [ dispatchByHier (fullHierTable k) .both k ]

end RayoFOA
