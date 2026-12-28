import RayoFOA.Deciders.Size15Extra

/-!
# Size 15 New Kernel-Verified Deciders (`RayoFOA.Deciders.Size15New`)

Iteratively developed deciders targeting the highest-impact Size 15 holdout clusters:
1. `deepSimplifyDecider`: Recursive depth-polymorphic simplification (`S(a)=S(b)`, additive
   cancellation, `0 = a + b`, `0 = a * b` with strict-pos factor, tautology/contradiction
   propagation, `¬∃y` / `∃y` instantiation over `{0, 1, vars}`, unused-binder elimination,
   recursive `∃y. (... ∧ y = t ∧ ...)` substitution, swappable `∃y1 ∃y2` substitution,
   existential/universal scope extrusion) feeding into downstream deciders.
2. `univarPolyWitnessDecider`: Exact Cauchy-bound univariate `Poly` UNSAT witness for
   `¬∃y. qf`, `∃y1. ¬∃y2. qf`, `∃y1. ∃y2. ¬∃y3. qf`.
3. `linearY1Decider`: Exact linear-in-`y` bivariate polynomial solver (`P(x) * y = Q(x)`)
   for `∃y. a = b` and `¬∃y. a = b` via sign analysis, exact polynomial division, and
   pseudo-division with non-zero remainder.
4. `exNotExPolyIdentDecider`: Symbolic polynomial identity witness `y2 = R(x, y1)` via
   `BivPoly` for `∃y1. ¬∃y2. a = b` (and `y1 = R(x)` via `Poly` for `¬∃y1. a = b`).
-/

namespace RayoFOA

namespace Size15New

/-! ## 0. General De Bruijn Lifting, Substitution & Var Swap -/

private def lift0Term {d : Nat} : Term d → Term (d + 1)
  | .zero => .zero
  | .var i => .var i.succ
  | .succ t => .succ (lift0Term t)
  | .add a b => .add (lift0Term a) (lift0Term b)
  | .mul a b => .mul (lift0Term a) (lift0Term b)

private theorem eval_lift0Term {d : Nat} (t : Term d) (v : Nat) (env : Fin (d + 1) → Nat) :
    (lift0Term t).eval (extendEnv v env) = t.eval env := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ t ih => simp [lift0Term, Term.eval, ih]
  | add a b iha ihb => simp [lift0Term, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [lift0Term, Term.eval, iha, ihb]

private def insEnv {d : Nat} (k : Nat) (hk : k ≤ d) (v : Nat) (env : Fin (d + 1) → Nat) :
    Fin (d + 2) → Nat :=
  fun i =>
    if _ : i.val = k then v
    else if _ : i.val < k then env ⟨i.val, by omega⟩
    else env ⟨i.val - 1, by omega⟩

private theorem insEnv_zero {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    insEnv 0 (Nat.zero_le d) v env = extendEnv v env := by
  funext ⟨iv, hi⟩
  cases iv <;> simp [insEnv, extendEnv]

private theorem insEnv_succ_extend {d : Nat} (k : Nat) (hk : k ≤ d) (w v : Nat)
    (env : Fin (d + 1) → Nat) :
    insEnv (k + 1) (Nat.succ_le_succ hk) v (extendEnv w env) =
      extendEnv w (insEnv k hk v env) := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => simp [insEnv, extendEnv]
  | succ jv =>
    simp only [insEnv, extendEnv]
    by_cases h1 : jv = k
    · have h1' : jv + 1 = k + 1 := by omega
      simp [h1, h1']
    · have h1' : ¬ (jv + 1 = k + 1) := by omega
      by_cases h2 : jv < k
      · have h2' : jv + 1 < k + 1 := by omega
        simp [h1, h1', h2, h2', extendEnv]
      · have h2' : ¬ (jv + 1 < k + 1) := by omega
        cases jv with
        | zero => exfalso; omega
        | succ m =>
          simp only [h1, h1', h2, h2', ↓reduceDIte, Nat.add_sub_cancel]

private def substTermAt {d : Nat} (k : Nat) (hk : k ≤ d) (r : Term d) : Term (d + 1) → Term d
  | .zero => .zero
  | .var i =>
    if _ : i.val = k then r
    else if _ : i.val < k then .var ⟨i.val, by omega⟩
    else .var ⟨i.val - 1, by omega⟩
  | .succ t => .succ (substTermAt k hk r t)
  | .add a b => .add (substTermAt k hk r a) (substTermAt k hk r b)
  | .mul a b => .mul (substTermAt k hk r a) (substTermAt k hk r b)

private theorem eval_substTermAt {d : Nat} (k : Nat) (hk : k ≤ d) (r : Term d) (t : Term (d + 1))
    (env : Fin (d + 1) → Nat) :
    (substTermAt k hk r t).eval env = t.eval (insEnv k hk (r.eval env) env) := by
  induction t with
  | zero => rfl
  | var i =>
    dsimp only [substTermAt, Term.eval, insEnv]
    by_cases h1 : i.val = k
    · simp [h1]
    · by_cases h2 : i.val < k
      · simp [h1, h2, Term.eval]
      · simp [h1, h2, Term.eval]
  | succ t ih => simp [substTermAt, Term.eval, ih]
  | add a b iha ihb => simp [substTermAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substTermAt, Term.eval, iha, ihb]

private def substFormAt : {d : Nat} → (k : Nat) → (hk : k ≤ d) → Term d → Formula (d + 1) → Formula d
  | _, k, hk, r, .eq a b => .eq (substTermAt k hk r a) (substTermAt k hk r b)
  | _, k, hk, r, .not f => .not (substFormAt k hk r f)
  | _, k, hk, r, .and a b => .and (substFormAt k hk r a) (substFormAt k hk r b)
  | _, k, hk, r, .ex f => .ex (substFormAt (k + 1) (Nat.succ_le_succ hk) (lift0Term r) f)

private theorem eval_substFormAt :
    ∀ {d : Nat} (k : Nat) (hk : k ≤ d) (r : Term d) (f : Formula (d + 1))
      (env : Fin (d + 1) → Nat),
      (substFormAt k hk r f).eval env ↔ f.eval (insEnv k hk (r.eval env) env)
  | _, k, hk, r, .eq a b, env => by
    simp [substFormAt, Formula.eval, eval_substTermAt]
  | _, k, hk, r, .not f, env => by
    simp [substFormAt, Formula.eval, eval_substFormAt k hk r f env]
  | _, k, hk, r, .and a b, env => by
    simp [substFormAt, Formula.eval, eval_substFormAt k hk r a env,
      eval_substFormAt k hk r b env]
  | _, k, hk, r, .ex f, env => by
    simp only [substFormAt, Formula.eval]
    refine exists_congr fun w => ?_
    rw [eval_substFormAt (k + 1) (Nat.succ_le_succ hk) (lift0Term r) f (extendEnv w env)]
    rw [eval_lift0Term r w env, insEnv_succ_extend k hk w (r.eval env) env]

private def subst0T {d : Nat} (r : Term d) (t : Term (d + 1)) : Term d :=
  substTermAt 0 (Nat.zero_le d) r t

private def subst0F {d : Nat} (r : Term d) (f : Formula (d + 1)) : Formula d :=
  substFormAt 0 (Nat.zero_le d) r f

private theorem eval_subst0T {d : Nat} (r : Term d) (t : Term (d + 1)) (env : Fin (d + 1) → Nat) :
    (subst0T r t).eval env = t.eval (extendEnv (r.eval env) env) := by
  rw [subst0T, eval_substTermAt, insEnv_zero]

private theorem eval_subst0F {d : Nat} (r : Term d) (f : Formula (d + 1)) (env : Fin (d + 1) → Nat) :
    (subst0F r f).eval env ↔ f.eval (extendEnv (r.eval env) env) := by
  rw [subst0F, eval_substFormAt, insEnv_zero]

private theorem eval_insEnv_of_not_usesVarAt_term {d : Nat} (k : Nat) (hk : k ≤ d)
    (v1 v2 : Nat) (env : Fin (d + 1) → Nat) (t : Term (d + 1))
    (hnu : t.usesVarAt k = false) :
    t.eval (insEnv k hk v1 env) = t.eval (insEnv k hk v2 env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.usesVarAt, beq_eq_false_iff_ne] at hnu
    simp only [Term.eval, insEnv, hnu, ↓reduceDIte]
  | succ t ih => exact congrArg (· + 1) (ih hnu)
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at hnu
    simp [Term.eval, iha hnu.1, ihb hnu.2]
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at hnu
    simp [Term.eval, iha hnu.1, ihb hnu.2]

private theorem eval_insEnv_of_not_usesVarAt_form :
    ∀ {d : Nat} (k : Nat) (hk : k ≤ d) (v1 v2 : Nat) (env : Fin (d + 1) → Nat)
      (f : Formula (d + 1)), f.usesVarAt k = false →
      (f.eval (insEnv k hk v1 env) ↔ f.eval (insEnv k hk v2 env))
  | _, k, hk, v1, v2, env, .eq a b, hnu => by
    simp only [Formula.usesVarAt, Bool.or_eq_false_iff] at hnu
    simp [Formula.eval, eval_insEnv_of_not_usesVarAt_term k hk v1 v2 env a hnu.1,
      eval_insEnv_of_not_usesVarAt_term k hk v1 v2 env b hnu.2]
  | _, k, hk, v1, v2, env, .not f, hnu =>
    not_congr (eval_insEnv_of_not_usesVarAt_form k hk v1 v2 env f hnu)
  | _, k, hk, v1, v2, env, .and a b, hnu => by
    simp only [Formula.usesVarAt, Bool.or_eq_false_iff] at hnu
    exact and_congr (eval_insEnv_of_not_usesVarAt_form k hk v1 v2 env a hnu.1)
      (eval_insEnv_of_not_usesVarAt_form k hk v1 v2 env b hnu.2)
  | _, k, hk, v1, v2, env, .ex f, hnu => by
    simp only [Formula.eval]
    refine exists_congr fun w => ?_
    rw [← insEnv_succ_extend k hk w v1 env, ← insEnv_succ_extend k hk w v2 env]
    exact eval_insEnv_of_not_usesVarAt_form (k + 1) (Nat.succ_le_succ hk) v1 v2
      (extendEnv w env) f hnu

private theorem eval_subst0F_of_not_usesVar0 {d : Nat} (f : Formula (d + 1))
    (hnu : f.usesVarAt 0 = false) (v : Nat) (env : Fin (d + 1) → Nat) :
    (subst0F .zero f).eval env ↔ f.eval (extendEnv v env) := by
  rw [eval_subst0F]
  have htr := eval_insEnv_of_not_usesVarAt_form 0 (Nat.zero_le d) 0 v env f hnu
  rw [insEnv_zero, insEnv_zero] at htr
  exact htr

/-- Swap adjacent de Bruijn variables `k` and `k + 1` in a term. -/
private def swapEnv {d : Nat} (k : Nat) (hk : k + 1 ≤ d + 1) (env : Fin (d + 2) → Nat) :
    Fin (d + 2) → Nat :=
  fun i =>
    if _ : i.val = k then env ⟨k + 1, by omega⟩
    else if _ : i.val = k + 1 then env ⟨k, by omega⟩
    else env i

private theorem swapEnv_zero {d : Nat} (v1 v2 : Nat) (env : Fin (d + 1) → Nat) :
    swapEnv (d := d + 1) 0 (Nat.succ_le_succ (Nat.zero_le (d + 1)))
      (extendEnv v1 (extendEnv v2 env)) =
      extendEnv v2 (extendEnv v1 env) := by
  funext ⟨iv, hi⟩
  match iv with
  | 0 => simp [swapEnv, extendEnv]
  | 1 => simp [swapEnv, extendEnv]
  | n + 2 => simp [swapEnv, extendEnv]

private theorem swapEnv_succ_extend {d : Nat} (k : Nat) (hk : k + 1 ≤ d + 1) (w : Nat)
    (env : Fin (d + 2) → Nat) :
    swapEnv (k + 1) (Nat.succ_le_succ hk) (extendEnv w env) =
      extendEnv w (swapEnv k hk env) := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => simp [swapEnv, extendEnv]
  | succ jv =>
    simp only [swapEnv, extendEnv]
    by_cases h1 : jv = k
    · have h1' : jv + 1 = k + 1 := by omega
      simp [h1, h1', extendEnv]
    · have h1' : ¬ (jv + 1 = k + 1) := by omega
      by_cases h2 : jv = k + 1
      · have h2' : jv + 1 = k + 2 := by omega
        simp [h1, h1', h2, h2', extendEnv]
      · have h2' : ¬ (jv + 1 = k + 2) := by omega
        simp [h1, h1', h2, h2']

private def swapTermAt {d : Nat} (k : Nat) (hk : k + 1 ≤ d + 1) : Term (d + 1) → Term (d + 1)
  | .zero => .zero
  | .var i =>
    if _ : i.val = k then .var ⟨k + 1, by omega⟩
    else if _ : i.val = k + 1 then .var ⟨k, by omega⟩
    else .var i
  | .succ t => .succ (swapTermAt k hk t)
  | .add a b => .add (swapTermAt k hk a) (swapTermAt k hk b)
  | .mul a b => .mul (swapTermAt k hk a) (swapTermAt k hk b)

private theorem eval_swapTermAt {d : Nat} (k : Nat) (hk : k + 1 ≤ d + 1) (t : Term (d + 1))
    (env : Fin (d + 2) → Nat) :
    (swapTermAt k hk t).eval env = t.eval (swapEnv k hk env) := by
  induction t with
  | zero => rfl
  | var i =>
    dsimp only [swapTermAt, Term.eval, swapEnv]
    by_cases h1 : i.val = k
    · simp [h1, Term.eval]
    · by_cases h2 : i.val = k + 1
      · simp [h1, h2, Term.eval]
      · simp [h1, h2, Term.eval]
  | succ t ih => simp [swapTermAt, Term.eval, ih]
  | add a b iha ihb => simp [swapTermAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [swapTermAt, Term.eval, iha, ihb]

private def swapFormAt : {d : Nat} → (k : Nat) → (hk : k + 1 ≤ d + 1) → Formula (d + 1) → Formula (d + 1)
  | _, k, hk, .eq a b => .eq (swapTermAt k hk a) (swapTermAt k hk b)
  | _, k, hk, .not f => .not (swapFormAt k hk f)
  | _, k, hk, .and a b => .and (swapFormAt k hk a) (swapFormAt k hk b)
  | _, k, hk, .ex f => .ex (swapFormAt (k + 1) (Nat.succ_le_succ hk) f)

private theorem eval_swapFormAt :
    ∀ {d : Nat} (k : Nat) (hk : k + 1 ≤ d + 1) (f : Formula (d + 1)) (env : Fin (d + 2) → Nat),
      (swapFormAt k hk f).eval env ↔ f.eval (swapEnv k hk env)
  | _, k, hk, .eq a b, env => by simp [swapFormAt, Formula.eval, eval_swapTermAt]
  | _, k, hk, .not f, env => by simp [swapFormAt, Formula.eval, eval_swapFormAt k hk f env]
  | _, k, hk, .and a b, env => by
    simp [swapFormAt, Formula.eval, eval_swapFormAt k hk a env, eval_swapFormAt k hk b env]
  | _, k, hk, .ex f, env => by
    simp only [swapFormAt, Formula.eval]
    refine exists_congr fun w => ?_
    rw [eval_swapFormAt (k + 1) (Nat.succ_le_succ hk) f (extendEnv w env),
      swapEnv_succ_extend k hk w env]

private def swap01F {d : Nat} (f : Formula (d + 2)) : Formula (d + 2) :=
  swapFormAt 0 (Nat.succ_le_succ (Nat.zero_le (d + 1))) f

private theorem eval_swap01F {d : Nat} (f : Formula (d + 2)) (v1 v2 : Nat)
    (env : Fin (d + 1) → Nat) :
    (swap01F f).eval (extendEnv v1 (extendEnv v2 env)) ↔
      f.eval (extendEnv v2 (extendEnv v1 env)) := by
  rw [swap01F, eval_swapFormAt, swapEnv_zero]

/-! ## 1. Exact Univariate Polynomial Witness (`univarPolyWitnessDecider`) -/

/-- Convert `t : Term (d + 1)` to a `Poly` in `var 0` (`y`), evaluating all outer variables
    `i.val > 0` using `env : Fin (d + 1) → Nat`. -/
private def termToPolyVar0 {d : Nat} (env : Fin (d + 1) → Nat) : Term (d + 1) → Poly
  | .zero => []
  | .var i =>
    match i with
    | ⟨0, _⟩ => [0, 1]
    | ⟨j + 1, hj⟩ => [(env ⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Int)]
  | .succ t => Poly.add (termToPolyVar0 env t) [1]
  | .add a b => Poly.add (termToPolyVar0 env a) (termToPolyVar0 env b)
  | .mul a b => Poly.mul (termToPolyVar0 env a) (termToPolyVar0 env b)

private theorem eval_termToPolyVar0 {d : Nat} (env : Fin (d + 1) → Nat) (t : Term (d + 1)) (y : Nat) :
    Poly.eval (termToPolyVar0 env t) (y : Int) = (t.eval (extendEnv y env) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => simp [termToPolyVar0, Poly.eval, Term.eval, extendEnv]
    | succ j => simp [termToPolyVar0, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToPolyVar0, Poly.eval_add, ih, Term.eval, Poly.eval, Int.mul_zero, Int.add_zero]
    omega
  | add a b iha ihb =>
    simp only [termToPolyVar0, Poly.eval_add, iha, ihb, Term.eval]
    omega
  | mul a b iha ihb =>
    simp only [termToPolyVar0, Poly.eval_mul, iha, ihb, Term.eval, Int.natCast_mul]

/-- Evaluate a quantifier-free formula concretely (returns `none` if `.ex` is encountered). -/
private def evalQF? {d : Nat} (env : Fin (d + 1) → Nat) : Formula d → Option Bool
  | .eq a b => some (decide (a.eval env = b.eval env))
  | .not f => (evalQF? env f).map (! ·)
  | .and a b =>
    match evalQF? env a, evalQF? env b with
    | some va, some vb => some (va && vb)
    | _, _ => none
  | .ex _ => none

private theorem evalQF?_sound {d : Nat} (env : Fin (d + 1) → Nat) (f : Formula d) (b : Bool)
    (h : evalQF? env f = some b) : f.eval env ↔ b = true := by
  induction f generalizing b with
  | eq a b' =>
    simp only [evalQF?, Option.some.injEq] at h
    subst h
    simp [Formula.eval]
  | not f ih =>
    simp only [evalQF?, Option.map_eq_some_iff] at h
    obtain ⟨bf, hbf, rfl⟩ := h
    have := ih env bf hbf
    simp only [Formula.eval, this]
    cases bf <;> simp
  | and f1 f2 ih1 ih2 =>
    simp only [evalQF?] at h
    cases h1 : evalQF? env f1 with
    | none => simp [h1] at h
    | some b1 =>
      cases h2 : evalQF? env f2 with
      | none => simp [h1, h2] at h
      | some b2 =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        simp [Formula.eval, ih1 env b1 h1, ih2 env b2 h2]
  | ex _ => simp [evalQF?] at h

/-- Extract a finite upper bound `B ≤ maxB` on `y = var 0` for a formula `f : Formula (d + 1)`
    at fixed outer `env`: if `f.eval (extendEnv y env)` holds, then `y ≤ B`.
    Pure structural recursion on `fuel : Nat` (no `WellFounded.fix`). -/
private def var0UpperBound {d : Nat} (maxB : Nat) (env : Fin (d + 1) → Nat) :
    Nat → Formula (d + 1) → Option Nat
  | 0, _ => none
  | fuel + 1, .eq a b =>
    let diff := Poly.trim (Poly.sub (termToPolyVar0 env a) (termToPolyVar0 env b))
    match diff with
    | [] => none
    | _ =>
      let B := Poly.bound diff
      if B ≤ maxB then some B else none
  | fuel + 1, .and c1 c2 =>
    match var0UpperBound maxB env fuel c1 with
    | some b => some b
    | none => var0UpperBound maxB env fuel c2
  | _ + 1, _ => none

private theorem var0UpperBound_sound {d : Nat} (maxB : Nat) (env : Fin (d + 1) → Nat) :
    ∀ (fuel : Nat) (f : Formula (d + 1)) (B : Nat), var0UpperBound maxB env fuel f = some B →
      ∀ (y : Nat), f.eval (extendEnv y env) → y ≤ B
  | 0, _, _, h, _, _ => by simp [var0UpperBound] at h
  | _ + 1, .eq a b, B, h, y, hy => by
    simp only [var0UpperBound] at h
    generalize hd : Poly.trim (Poly.sub (termToPolyVar0 env a) (termToPolyVar0 env b)) = diff at h
    cases diff with
    | nil => simp at h
    | cons c cs =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        by_contra hgt
        have hlt : Poly.bound (c :: cs) < y := by omega
        have hne_trim : Poly.trim (Poly.sub (termToPolyVar0 env a) (termToPolyVar0 env b)) ≠ [] := by
          rw [hd]; simp
        have htr := Poly.trim_isTrimmedNonEmpty _ hne_trim
        rw [hd] at htr
        have hnz := Poly.eval_ne_zero_above_bound (c :: cs) htr y hlt
        rw [← hd, Poly.eval_trim, Poly.eval_sub, eval_termToPolyVar0, eval_termToPolyVar0] at hnz
        simp only [Formula.eval] at hy
        exact hnz (by omega)
      · cases h
  | fuel + 1, .and c1 c2, B, h, y, hy => by
    simp only [var0UpperBound] at h
    cases h1 : var0UpperBound maxB env fuel c1 with
    | some b =>
      simp only [h1, Option.some.injEq] at h; subst h
      exact var0UpperBound_sound maxB env fuel c1 b h1 y hy.1
    | none =>
      simp only [h1] at h
      exact var0UpperBound_sound maxB env fuel c2 B h y hy.2
  | _ + 1, .not _, _, h, _, _ => by simp [var0UpperBound] at h
  | _ + 1, .ex _, _, h, _, _ => by simp [var0UpperBound] at h

/-- Check whether `∀ y ≤ n, evalQF? (extendEnv y env) f = some false`. -/
private def checkAllFalseLe {d : Nat} (env : Fin (d + 1) → Nat) (f : Formula (d + 1)) : Nat → Bool
  | 0 => evalQF? (extendEnv 0 env) f == some false
  | n + 1 => (evalQF? (extendEnv (n + 1) env) f == some false) && checkAllFalseLe env f n

private theorem checkAllFalseLe_sound {d : Nat} (env : Fin (d + 1) → Nat) (f : Formula (d + 1)) :
    ∀ (n : Nat), checkAllFalseLe env f n = true →
      ∀ y, y ≤ n → ¬ f.eval (extendEnv y env)
  | 0, h, y, hy => by
    have hy0 : y = 0 := by omega
    subst hy0
    simp only [checkAllFalseLe, beq_iff_eq] at h
    intro hf
    have := (evalQF?_sound (extendEnv 0 env) f false h).mp hf
    cases this
  | n + 1, h, y, hy => by
    simp only [checkAllFalseLe, Bool.and_eq_true, beq_iff_eq] at h
    by_cases htop : y = n + 1
    · subst htop
      intro hf
      have := (evalQF?_sound (extendEnv (n + 1) env) f false h.1).mp hf
      cases this
    · exact checkAllFalseLe_sound env f n h.2 y (by omega)

/-- Prove `¬ ∃ y, f.eval (extendEnv y env)` via exact Cauchy root bound + finite check,
    or `∀ y, a = b` when `f = ¬(a = b)` and `a - b` is identically 0. -/
private def provesNotExistsVar0 {d : Nat} (env : Fin (d + 1) → Nat) (f : Formula (d + 1)) : Bool :=
  match f with
  | .not (.eq a b) =>
    (Poly.trim (Poly.sub (termToPolyVar0 env a) (termToPolyVar0 env b))).isEmpty
  | _ =>
    match var0UpperBound 16 env 8 f with
    | some B => checkAllFalseLe env f B
    | none => false

private theorem provesNotExistsVar0_sound {d : Nat} (env : Fin (d + 1) → Nat) (f : Formula (d + 1))
    (h : provesNotExistsVar0 env f = true) : ¬ ∃ y, f.eval (extendEnv y env) := by
  unfold provesNotExistsVar0 at h
  cases f with
  | not inner =>
    cases inner with
    | eq a b =>
      simp only [List.isEmpty_iff] at h
      rintro ⟨y, hne⟩
      simp only [Formula.eval] at hne
      have hz : Poly.eval (Poly.trim (Poly.sub (termToPolyVar0 env a) (termToPolyVar0 env b))) (y : Int) = 0 := by
        rw [h]; rfl
      rw [Poly.eval_trim, Poly.eval_sub, eval_termToPolyVar0, eval_termToPolyVar0] at hz
      exact hne (by omega)
    | not g =>
      dsimp only at h
      cases hb : var0UpperBound 16 env 8 (.not (.not g)) with
      | none => rw [hb] at h; cases h
      | some B =>
        rw [hb] at h
        rintro ⟨y, hy⟩
        exact checkAllFalseLe_sound env _ B h y (var0UpperBound_sound 16 env 8 _ B hb y hy) hy
    | and g1 g2 =>
      dsimp only at h
      cases hb : var0UpperBound 16 env 8 (.not (.and g1 g2)) with
      | none => rw [hb] at h; cases h
      | some B =>
        rw [hb] at h
        rintro ⟨y, hy⟩
        exact checkAllFalseLe_sound env _ B h y (var0UpperBound_sound 16 env 8 _ B hb y hy) hy
    | ex g =>
      dsimp only at h
      cases hb : var0UpperBound 16 env 8 (.not (.ex g)) with
      | none => rw [hb] at h; cases h
      | some B =>
        rw [hb] at h
        rintro ⟨y, hy⟩
        exact checkAllFalseLe_sound env _ B h y (var0UpperBound_sound 16 env 8 _ B hb y hy) hy
  | eq a b =>
    dsimp only at h
    cases hb : var0UpperBound 16 env 8 (.eq a b) with
    | none => rw [hb] at h; cases h
    | some B =>
      rw [hb] at h
      rintro ⟨y, hy⟩
      exact checkAllFalseLe_sound env _ B h y (var0UpperBound_sound 16 env 8 _ B hb y hy) hy
  | and c1 c2 =>
    dsimp only at h
    cases hb : var0UpperBound 16 env 8 (.and c1 c2) with
    | none => rw [hb] at h; cases h
    | some B =>
      rw [hb] at h
      rintro ⟨y, hy⟩
      exact checkAllFalseLe_sound env _ B h y (var0UpperBound_sound 16 env 8 _ B hb y hy) hy
  | ex g =>
    dsimp only at h
    cases hb : var0UpperBound 16 env 8 (.ex g) with
    | none => rw [hb] at h; cases h
    | some B =>
      rw [hb] at h
      rintro ⟨y, hy⟩
      exact checkAllFalseLe_sound env _ B h y (var0UpperBound_sound 16 env 8 _ B hb y hy) hy

private def findNatOpt (n : Nat) (p : Nat → Bool) : Option Nat :=
  match n with
  | 0 => none
  | m + 1 =>
    match findNatOpt m p with
    | some k => some k
    | none => if p m then some m else none

private theorem findNatOpt_sound (n : Nat) (p : Nat → Bool) {k : Nat}
    (h : findNatOpt n p = some k) : p k = true := by
  induction n with
  | zero => simp [findNatOpt] at h
  | succ m ih =>
    simp only [findNatOpt] at h
    cases hf : findNatOpt m p with
    | some j => simp only [hf, Option.some.injEq] at h; subst h; exact ih hf
    | none =>
      simp only [hf] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; assumption
      · cases h

private def verdictUnivarPolyWitness : Formula 0 → Verdict
  | .not (.ex body) =>
    match findNatOpt 6 (fun x => provesNotExistsVar0 (fun _ => x) body) with
    | some x => .witness x
    | none => .unknown
  | .ex (.not (.ex body)) =>
    match findNatOpt 5 (fun x =>
      (findNatOpt 5 (fun y1 => provesNotExistsVar0 (extendEnv y1 (fun _ => x)) body)).isSome) with
    | some x => .witness x
    | none => .unknown
  | .ex (.ex (.not (.ex body))) =>
    match findNatOpt 3 (fun x =>
      (findNatOpt 3 (fun y1 =>
        (findNatOpt 3 (fun y2 =>
          provesNotExistsVar0 (extendEnv y2 (extendEnv y1 (fun _ => x))) body)).isSome)).isSome) with
    | some x => .witness x
    | none => .unknown
  | _ => .unknown

private theorem verdictUnivarPolyWitness_sound (φ : Formula 0) :
    (verdictUnivarPolyWitness φ).Holds φ := by
  cases φ with
  | not f =>
    cases f with
    | ex body =>
      simp only [verdictUnivarPolyWitness]
      cases hf : findNatOpt 6 (fun x => provesNotExistsVar0 (fun _ => x) body) with
      | none => trivial
      | some x =>
        exact provesNotExistsVar0_sound (fun _ => x) body (findNatOpt_sound _ _ hf)
    | _ => trivial
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex body =>
        simp only [verdictUnivarPolyWitness]
        cases hf : findNatOpt 5 _ with
        | none => trivial
        | some x =>
          have hx := findNatOpt_sound _ _ hf
          simp only [Option.isSome_iff_exists] at hx
          obtain ⟨y1, hy1⟩ := hx
          exact ⟨y1, provesNotExistsVar0_sound _ body (findNatOpt_sound _ _ hy1)⟩
      | _ => trivial
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex body =>
          simp only [verdictUnivarPolyWitness]
          cases hf : findNatOpt 3 _ with
          | none => trivial
          | some x =>
            have hx := findNatOpt_sound _ _ hf
            simp only [Option.isSome_iff_exists] at hx
            obtain ⟨y1, hy1⟩ := hx
            have hy1' := findNatOpt_sound _ _ hy1
            simp only [Option.isSome_iff_exists] at hy1'
            obtain ⟨y2, hy2⟩ := hy1'
            exact ⟨y1, y2, provesNotExistsVar0_sound _ body (findNatOpt_sound _ _ hy2)⟩
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 2. Exact Linear-in-`y` Bivariate Polynomial Solver (`linearY1Decider`) -/

private def polyLead : Poly → Int
  | [] => 0
  | [c] => c
  | _ :: cs => polyLead cs

private def polyDeg : Poly → Nat
  | [] => 0
  | [_] => 0
  | _ :: cs => 1 + polyDeg cs

private theorem poly_eval_pos_above_bound (p : Poly) (hp : Poly.IsTrimmedNonEmpty p)
    (hpos : 0 < polyLead p) (x : Nat) (hx : Poly.bound p < x) :
    0 < Poly.eval p (x : Int) := by
  induction p with
  | nil => cases hp
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [polyLead] at hpos
      simp [Poly.eval]; omega
    | cons d ds =>
      simp only [Poly.bound] at hx
      simp only [polyLead] at hpos
      have h_cs : 0 < Poly.eval (d :: ds) (x : Int) :=
        ih hp hpos (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
      have h_gt : c.natAbs < x := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hx
      have h_mul : (x : Int) ≤ (x : Int) * Poly.eval (d :: ds) (x : Int) := by
        have h1 : (1 : Int) ≤ Poly.eval (d :: ds) (x : Int) := by omega
        have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
        calc (x : Int) = (x : Int) * 1 := (Int.mul_one _).symm
          _ ≤ (x : Int) * Poly.eval (d :: ds) (x : Int) := Int.mul_le_mul_of_nonneg_left h1 hx0
      change 0 < c + (x : Int) * Poly.eval (d :: ds) (x : Int)
      omega

private theorem poly_eval_neg_above_bound (p : Poly) (hp : Poly.IsTrimmedNonEmpty p)
    (hneg : polyLead p < 0) (x : Nat) (hx : Poly.bound p < x) :
    Poly.eval p (x : Int) < 0 := by
  induction p with
  | nil => cases hp
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [polyLead] at hneg
      simp [Poly.eval]; omega
    | cons d ds =>
      simp only [Poly.bound] at hx
      simp only [polyLead] at hneg
      have h_cs : Poly.eval (d :: ds) (x : Int) < 0 :=
        ih hp hneg (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
      have h_gt : c.natAbs < x := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hx
      have h_mul : (x : Int) * Poly.eval (d :: ds) (x : Int) ≤ -(x : Int) := by
        have h1 : Poly.eval (d :: ds) (x : Int) ≤ (-1 : Int) := by omega
        have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
        calc (x : Int) * Poly.eval (d :: ds) (x : Int)
            ≤ (x : Int) * (-1) := Int.mul_le_mul_of_nonneg_left h1 hx0
          _ = -(x : Int) := by omega
      change c + (x : Int) * Poly.eval (d :: ds) (x : Int) < 0
      omega

private def polyShift : Nat → Poly → Poly
  | 0, p => p
  | n + 1, p => 0 :: polyShift n p

/-- Pseudo-division step: given trimmed `p` with leading coeff `lp > 0` and degree `dp`,
    reduce `q` to `(c, r, rem)` with `c > 0` such that `c * q = p * r + rem` and `deg(rem) < dp`
    (or `rem = []`). Verified by polynomial identity `Poly.trim (Poly.sub (Poly.scale c q) (Poly.add (Poly.mul p r) rem)) == []`! -/
private def pseudoDivLoop (fuel : Nat) (p : Poly) (dp : Nat) (lp : Int)
    (c : Int) (r rem : Poly) : Int × Poly × Poly :=
  match fuel with
  | 0 => (c, r, rem)
  | fuel' + 1 =>
    let rem' := Poly.trim rem
    if rem'.isEmpty || polyDeg rem' < dp then (c, r, rem')
    else
      let drem := polyDeg rem'
      let lrem := polyLead rem'
      let shift := drem - dp
      let term := polyShift shift [lrem]
      let c' := c * lp
      let r' := Poly.add (Poly.scale lp r) term
      let rem'' := Poly.trim (Poly.sub (Poly.scale lp rem') (Poly.mul p term))
      pseudoDivLoop fuel' p dp lp c' r' rem''

private def polyPseudoDiv (p q : Poly) : Int × Poly × Poly :=
  let p' := Poly.trim p
  let q' := Poly.trim q
  let dp := polyDeg p'
  let lp := polyLead p'
  if p'.isEmpty || lp ≤ 0 then (1, [], q')
  else pseudoDivLoop (q'.length + 1) p' dp lp 1 [] q'

/-- Check if all tails of a `BivPoly` are identically zero polynomials. -/
private def allZeroPolys : BivPoly → Bool
  | [] => true
  | p :: ps => (Poly.trim p).isEmpty && allZeroPolys ps

private theorem allZeroPolys_sound (ps : BivPoly) (h : allZeroPolys ps = true) (x y : Int) :
    BivPoly.eval ps x y = 0 := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    simp only [allZeroPolys, Bool.and_eq_true, List.isEmpty_iff] at h
    have hp : Poly.eval p x = 0 := by rw [← Poly.eval_trim, h.1]; rfl
    simp [BivPoly.eval, hp, ih h.2]

/-- Extract `(P, Q)` such that `a(x, y) = b(x, y) ↔ P(x) * y = Q(x)` when `a - b` is linear in `y`,
    with `P` trimmed and `polyLead P ≥ 0`. -/
private def extractLinearY (a b : Term 1) : Option (Poly × Poly) :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  match diff with
  | [] => some ([], [])
  | [c0] => some ([], Poly.trim (Poly.neg c0))
  | c0 :: c1 :: rest =>
    if allZeroPolys rest then
      let p := Poly.trim c1
      let q := Poly.trim (Poly.neg c0)
      if polyLead p < 0 then some (Poly.trim (Poly.neg p), Poly.trim (Poly.neg q))
      else some (p, q)
    else none

private theorem extractLinearY_sound {a b : Term 1} {P Q : Poly}
    (h : extractLinearY a b = some (P, Q)) (x y : Nat) :
    (a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x))) ↔
      Poly.eval P (x : Int) * (y : Int) = Poly.eval Q (x : Int) := by
  have hdiff : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) =
      (a.eval (extendEnv y (fun _ => x)) : Int) - (b.eval (extendEnv y (fun _ => x)) : Int) := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]
  unfold extractLinearY at h
  generalize hd : BivPoly.sub a.toBivPoly b.toBivPoly = diff at h hdiff
  cases diff with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [BivPoly.eval] at hdiff
    simp only [Poly.eval, Int.zero_mul]
    exact ⟨fun _ => trivial, fun _ => by omega⟩
  | cons c0 rest0 =>
    cases rest0 with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [BivPoly.eval, mul_zero, add_zero] at hdiff
      simp only [Poly.eval, Int.zero_mul, Poly.eval_trim, Poly.eval_neg]
      omega
    | cons c1 rest =>
      dsimp only at h
      split at h
      · rename_i hrest
        have hzr := allZeroPolys_sound rest hrest (x : Int) (y : Int)
        simp only [BivPoly.eval, hzr, mul_zero, add_zero] at hdiff
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Poly.eval_trim, Poly.eval_neg]
          rw [Int.neg_mul, Int.mul_comm (Poly.eval c1 (x : Int)) (y : Int)]
          omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Poly.eval_trim, Poly.eval_neg]
          rw [Int.mul_comm (Poly.eval c1 (x : Int)) (y : Int)]
          omega
      · cases h

/-- Result of analyzing `∃ y : Nat, P(x) * y = Q(x)` for large `x`:
    - `alwaysTrue B` : `∀ x > B, ∃ y : Nat, P(x) * y = Q(x)`
    - `alwaysFalse B`: `∀ x > B, ¬ ∃ y : Nat, P(x) * y = Q(x)` -/
private inductive LinYAsymp where
  | unknown
  | alwaysTrue  (B : Nat)
  | alwaysFalse (B : Nat)

/-- Analyze `∃ y : Nat, P(x) * y = Q(x)` where `P, Q` are trimmed and `polyLead P ≥ 0`. -/
private def analyzeLinearY (P Q : Poly) : LinYAsymp :=
  let P := Poly.trim P
  let Q := Poly.trim Q
  match P with
  | [] =>
    match Q with
    | [] => .alwaysTrue 0
    | _ => .alwaysFalse (Poly.bound Q)
  | _ =>
    if polyLead P ≤ 0 then .unknown
    else
      match Q with
      | [] => .alwaysTrue 0
      | _ =>
        if polyLead Q < 0 then
          -- Opposite signs for large x: P(x) > 0, Q(x) < 0, so no Nat y solves P(x)*y = Q(x)
          .alwaysFalse (max (Poly.bound P) (Poly.bound Q))
        else
          -- Both P(x) > 0 and Q(x) > 0 for large x. Run pseudo-division c*Q = P*R + Rem.
          let (c, R, Rem) := polyPseudoDiv P Q
          let R' := Poly.trim R
          let Rem' := Poly.trim Rem
          -- Verify exact identity: c * Q = P * R + Rem and c > 0
          if c ≤ 0 || !(Poly.trim (Poly.sub (Poly.scale c Q) (Poly.add (Poly.mul P R') Rem'))).isEmpty then
            .unknown
          else if Rem'.isEmpty then
            -- Exact division: c * Q = P * R. If c = 1 and polyLead R' > 0, then y = R'(x) works!
            if c == 1 && !R'.isEmpty && polyLead R' > 0 then
              .alwaysTrue (Poly.bound R')
            else .unknown
          else
            -- Non-zero remainder! If P(x) > |Rem(x)| > 0 for large x, then P(x) ∤ Rem(x),
            -- hence P(x) ∤ c*Q(x), hence P(x) ∤ Q(x), hence ¬∃y, P(x)*y = Q(x)!
            let diff1 := Poly.trim (Poly.sub P Rem')
            let diff2 := Poly.trim (Poly.add P Rem')
            if !diff1.isEmpty && polyLead diff1 > 0 && !diff2.isEmpty && polyLead diff2 > 0 then
              let B := max (Poly.bound Rem') (max (Poly.bound diff1) (Poly.bound diff2))
              .alwaysFalse B
            else .unknown

private theorem analyzeLinearY_alwaysTrue {P Q : Poly} {B : Nat}
    (h : analyzeLinearY P Q = .alwaysTrue B) (x : Nat) (hx : B < x) :
    ∃ y : Nat, Poly.eval P (x : Int) * (y : Int) = Poly.eval Q (x : Int) := by
  unfold analyzeLinearY at h
  generalize hPt : Poly.trim P = Pt at h
  generalize hQt : Poly.trim Q = Qt at h
  have hPe : Poly.eval P (x : Int) = Poly.eval Pt (x : Int) := by rw [← hPt, Poly.eval_trim]
  have hQe : Poly.eval Q (x : Int) = Poly.eval Qt (x : Int) := by rw [← hQt, Poly.eval_trim]
  rw [hPe, hQe]
  cases Pt with
  | nil =>
    cases Qt with
    | nil => exact ⟨0, by simp [Poly.eval]⟩
    | cons _ _ => simp at h
  | cons p0 ps =>
    dsimp only at h
    split at h
    · simp at h
    · cases Qt with
      | nil => exact ⟨0, by simp [Poly.eval]⟩
      | cons q0 qs =>
        dsimp only at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · rename_i hbad hrem
              split at h
              · rename_i hc1
                simp only [LinYAsymp.alwaysTrue.injEq] at h; subst h
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                  not_or, not_le] at hbad
                have hid_empty : Poly.trim (Poly.sub (Poly.scale (polyPseudoDiv (p0 :: ps) (q0 :: qs)).1 (q0 :: qs))
                    (Poly.add (Poly.mul (p0 :: ps) (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1))
                      (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.2))) = [] :=
                  List.isEmpty_iff.mp (by
                    cases h1 : (Poly.trim (Poly.sub (Poly.scale (polyPseudoDiv (p0 :: ps) (q0 :: qs)).1 (q0 :: qs))
                      (Poly.add (Poly.mul (p0 :: ps) (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1))
                        (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.2)))).isEmpty
                    · exact absurd h1 hbad.2
                    · rfl)
                simp only [List.isEmpty_iff] at hrem
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                  decide_eq_true_eq] at hc1
                rcases hc1 with ⟨⟨hc1_eq, hRne_b⟩, hRlead⟩
                have hRne : Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1 ≠ [] := by
                  intro he; rw [he] at hRne_b; cases hRne_b
                have hid : Poly.eval (Poly.trim (Poly.sub (Poly.scale (polyPseudoDiv (p0 :: ps) (q0 :: qs)).1 (q0 :: qs))
                    (Poly.add (Poly.mul (p0 :: ps) (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1))
                      (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.2)))) (x : Int) = 0 := by
                  rw [hid_empty]; rfl
                rw [Poly.eval_trim, Poly.eval_sub, Poly.eval_scale, Poly.eval_add, Poly.eval_mul,
                  hc1_eq, Int.one_mul, hrem, show Poly.eval [] (x : Int) = 0 from rfl, Int.add_zero] at hid
                have hRtrim := Poly.trim_isTrimmedNonEmpty (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1 hRne
                have hRpos := poly_eval_pos_above_bound _ hRtrim hRlead x hx
                refine ⟨(Poly.eval (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1) (x : Int)).toNat, ?_⟩
                have htoNat : ((Poly.eval (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1) (x : Int)).toNat : Int) =
                    Poly.eval (Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1) (x : Int) := by omega
                rw [htoNat]; omega
              · simp at h
            · split at h <;> simp at h

private theorem analyzeLinearY_alwaysFalse {P Q : Poly} {B : Nat}
    (h : analyzeLinearY P Q = .alwaysFalse B) (x : Nat) (hx : B < x) :
    ¬ ∃ y : Nat, Poly.eval P (x : Int) * (y : Int) = Poly.eval Q (x : Int) := by
  unfold analyzeLinearY at h
  generalize hPt : Poly.trim P = Pt at h
  generalize hQt : Poly.trim Q = Qt at h
  have hPe : Poly.eval P (x : Int) = Poly.eval Pt (x : Int) := by rw [← hPt, Poly.eval_trim]
  have hQe : Poly.eval Q (x : Int) = Poly.eval Qt (x : Int) := by rw [← hQt, Poly.eval_trim]
  rw [hPe, hQe]
  cases Pt with
  | nil =>
    cases Qt with
    | nil => simp at h
    | cons q0 qs =>
      simp only [LinYAsymp.alwaysFalse.injEq] at h; subst h
      have hne : Poly.trim Q ≠ [] := by rw [hQt]; simp
      have htr := Poly.trim_isTrimmedNonEmpty Q hne
      rw [hQt] at htr
      have hnz := Poly.eval_ne_zero_above_bound (q0 :: qs) htr x hx
      rintro ⟨y, hy⟩
      simp only [Poly.eval, Int.zero_mul] at hy
      exact hnz hy.symm
  | cons p0 ps =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i hPlead
      have hPlead' : 0 < polyLead (p0 :: ps) := by omega
      cases Qt with
      | nil => simp at h
      | cons q0 qs =>
        dsimp only at h
        split at h
        · rename_i hQlead
          simp only [LinYAsymp.alwaysFalse.injEq] at h; subst h
          have hPne : Poly.trim P ≠ [] := by rw [hPt]; simp
          have hPtr := Poly.trim_isTrimmedNonEmpty P hPne; rw [hPt] at hPtr
          have hQne : Poly.trim Q ≠ [] := by rw [hQt]; simp
          have hQtr := Poly.trim_isTrimmedNonEmpty Q hQne; rw [hQt] at hQtr
          have hPpos := poly_eval_pos_above_bound (p0 :: ps) hPtr hPlead' x
            (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
          have hQneg := poly_eval_neg_above_bound (q0 :: qs) hQtr hQlead x
            (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hx)
          rintro ⟨y, hy⟩
          have hmul : 0 ≤ Poly.eval (p0 :: ps) (x : Int) * (y : Int) :=
            Int.mul_nonneg (by omega) (Int.natCast_nonneg y)
          omega
        · split at h
          · simp at h
          · rename_i hbad
            split at h
            · split at h <;> simp at h
            · rename_i hRemNe
              split at h
              · rename_i hcond
                simp only [LinYAsymp.alwaysFalse.injEq] at h; subst h
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                  not_or, not_le] at hbad
                simp only [List.isEmpty_iff] at hRemNe
                simp only [Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨hd1ne_b, hd1lead⟩, hd2ne_b⟩, hd2lead⟩
                set c := (polyPseudoDiv (p0 :: ps) (q0 :: qs)).1
                set R' := Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.1
                set Rem' := Poly.trim (polyPseudoDiv (p0 :: ps) (q0 :: qs)).2.2
                set diff1 := Poly.trim (Poly.sub (p0 :: ps) Rem')
                set diff2 := Poly.trim (Poly.add (p0 :: ps) Rem')
                have hid_empty : Poly.trim (Poly.sub (Poly.scale c (q0 :: qs))
                    (Poly.add (Poly.mul (p0 :: ps) R') Rem')) = [] :=
                  List.isEmpty_iff.mp (by
                    cases h1 : (Poly.trim (Poly.sub (Poly.scale c (q0 :: qs))
                      (Poly.add (Poly.mul (p0 :: ps) R') Rem'))).isEmpty
                    · exact absurd h1 hbad.2
                    · rfl)
                have hd1ne : Poly.trim (Poly.sub (p0 :: ps) Rem') ≠ [] := by
                  intro he; change List.isEmpty (Poly.trim (Poly.sub (p0 :: ps) Rem')) = false at hd1ne_b
                  rw [he] at hd1ne_b; cases hd1ne_b
                have hd2ne : Poly.trim (Poly.add (p0 :: ps) Rem') ≠ [] := by
                  intro he; change List.isEmpty (Poly.trim (Poly.add (p0 :: ps) Rem')) = false at hd2ne_b
                  rw [he] at hd2ne_b; cases hd2ne_b
                have hid : Poly.eval (Poly.trim (Poly.sub (Poly.scale c (q0 :: qs))
                    (Poly.add (Poly.mul (p0 :: ps) R') Rem'))) (x : Int) = 0 := by
                  rw [hid_empty]; rfl
                rw [Poly.eval_trim, Poly.eval_sub, Poly.eval_scale, Poly.eval_add, Poly.eval_mul] at hid
                have hRemTr := Poly.trim_isTrimmedNonEmpty _ hRemNe
                have hRemNz := Poly.eval_ne_zero_above_bound Rem' hRemTr x
                  (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
                have hd1Tr := Poly.trim_isTrimmedNonEmpty _ hd1ne
                have hd1Pos := poly_eval_pos_above_bound diff1 hd1Tr hd1lead x
                  (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hx)
                have hd2Tr := Poly.trim_isTrimmedNonEmpty _ hd2ne
                have hd2Pos := poly_eval_pos_above_bound diff2 hd2Tr hd2lead x
                  (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hx)
                rw [Poly.eval_trim, Poly.eval_sub] at hd1Pos
                rw [Poly.eval_trim, Poly.eval_add] at hd2Pos
                -- So |Rem'(x)| < P(x) and Rem'(x) ≠ 0, while P(x) * (c*y - R'(x)) = Rem'(x)
                rintro ⟨y, hy⟩
                set pv := Poly.eval (p0 :: ps) (x : Int)
                set qv := Poly.eval (q0 :: qs) (x : Int)
                set rv := Poly.eval R' (x : Int)
                set remv := Poly.eval Rem' (x : Int)
                have hdiv : pv * (c * (y : Int) - rv) = remv := by
                  have h1 : c * qv = pv * (c * (y : Int)) := by
                    rw [← hy, ← Int.mul_assoc, Int.mul_comm c pv, Int.mul_assoc]
                  rw [Int.mul_sub, ← h1]; omega
                set k := c * (y : Int) - rv
                have hpv_pos : 0 < pv := by omega
                by_cases hk0 : k = 0
                · rw [hk0, Int.mul_zero] at hdiv; exact hRemNz hdiv.symm
                · by_cases hkpos : 0 < k
                  · have hge : pv ≤ pv * k := by
                      calc pv = pv * 1 := (Int.mul_one pv).symm
                        _ ≤ pv * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                    omega
                  · have hle : pv * k ≤ -pv := by
                      calc pv * k ≤ pv * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                        _ = -pv := by omega
                    omega
              · simp at h

private def verdictLinearY1 : Formula 0 → Verdict
  | .ex (.eq a b) =>
    match extractLinearY a b with
    | some (P, Q) =>
      match analyzeLinearY P Q with
      | .alwaysTrue B => .notUnique (some (B + 1))
      | .alwaysFalse B => .allLe B
      | .unknown => .unknown
    | none => .unknown
  | .not (.ex (.eq a b)) =>
    match extractLinearY a b with
    | some (P, Q) =>
      match analyzeLinearY P Q with
      | .alwaysTrue B => .allLe B
      | .alwaysFalse B => .notUnique (some (B + 1))
      | .unknown => .unknown
    | none => .unknown
  | _ => .unknown

private theorem verdictLinearY1_sound (φ : Formula 0) : (verdictLinearY1 φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | eq a b =>
      simp only [verdictLinearY1]
      cases hex : extractLinearY a b with
      | none => simp only [Verdict.Holds, Verdict.HoldsP]
      | some pq =>
        rcases pq with ⟨P, Q⟩
        dsimp only
        cases ha : analyzeLinearY P Q with
        | unknown => simp only [Verdict.Holds, Verdict.HoldsP]
        | alwaysTrue B =>
          simp only [Verdict.Holds, Verdict.HoldsP]
          refine ⟨?_, ?_⟩
          · rintro ⟨m, _, huniq⟩
            have h1 : Sat (.ex (.eq a b)) (B + 1) := by
              obtain ⟨y, hy⟩ := analyzeLinearY_alwaysTrue ha (B + 1) (by omega)
              exact ⟨y, (extractLinearY_sound hex (B + 1) y).mpr hy⟩
            have h2 : Sat (.ex (.eq a b)) (B + 2) := by
              obtain ⟨y, hy⟩ := analyzeLinearY_alwaysTrue ha (B + 2) (by omega)
              exact ⟨y, (extractLinearY_sound hex (B + 2) y).mpr hy⟩
            have e1 := huniq (B + 1) h1
            have e2 := huniq (B + 2) h2
            omega
          · intro w hw; simp only [Option.some.injEq] at hw; subst hw
            obtain ⟨y, hy⟩ := analyzeLinearY_alwaysTrue ha (B + 1) (by omega)
            exact ⟨y, (extractLinearY_sound hex (B + 1) y).mpr hy⟩
        | alwaysFalse B =>
          simp only [Verdict.Holds, Verdict.HoldsP]
          intro m hm
          by_contra hgt
          obtain ⟨y, hy⟩ := hm
          exact analyzeLinearY_alwaysFalse ha m (by omega) ⟨y, (extractLinearY_sound hex m y).mp hy⟩
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictLinearY1]
        cases hex : extractLinearY a b with
        | none => simp only [Verdict.Holds, Verdict.HoldsP]
        | some pq =>
          rcases pq with ⟨P, Q⟩
          dsimp only
          cases ha : analyzeLinearY P Q with
          | unknown => simp only [Verdict.Holds, Verdict.HoldsP]
          | alwaysTrue B =>
            simp only [Verdict.Holds, Verdict.HoldsP]
            intro m hm
            by_contra hgt
            obtain ⟨y, hy⟩ := analyzeLinearY_alwaysTrue ha m (by omega)
            exact hm ⟨y, (extractLinearY_sound hex m y).mpr hy⟩
          | alwaysFalse B =>
            simp only [Verdict.Holds, Verdict.HoldsP]
            refine ⟨?_, ?_⟩
            · rintro ⟨m, _, huniq⟩
              have h1 : Sat (.not (.ex (.eq a b))) (B + 1) := by
                rintro ⟨y, hy⟩
                exact analyzeLinearY_alwaysFalse ha (B + 1) (by omega)
                  ⟨y, (extractLinearY_sound hex (B + 1) y).mp hy⟩
              have h2 : Sat (.not (.ex (.eq a b))) (B + 2) := by
                rintro ⟨y, hy⟩
                exact analyzeLinearY_alwaysFalse ha (B + 2) (by omega)
                  ⟨y, (extractLinearY_sound hex (B + 2) y).mp hy⟩
              have e1 := huniq (B + 1) h1
              have e2 := huniq (B + 2) h2
              omega
            · intro w hw; simp only [Option.some.injEq] at hw; subst hw
              rintro ⟨y, hy⟩
              exact analyzeLinearY_alwaysFalse ha (B + 1) (by omega)
                ⟨y, (extractLinearY_sound hex (B + 1) y).mp hy⟩
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 3. Symbolic Polynomial Identity Witness (`exNotExPolyIdentDecider`) -/

private def bivCandidateTerms : List (Term 1) :=
  let v0 : Term 1 := .var ⟨0, by omega⟩ -- y1
  let v1 : Term 1 := .var ⟨1, by omega⟩ -- x
  let one : Term 1 := .succ .zero
  let two : Term 1 := .succ one
  [ .zero, one, two,
    v0, v1,
    .succ v0, .succ v1,
    .add v0 v0, .add v1 v1, .add v0 v1,
    .mul v0 v0, .mul v1 v1, .mul v0 v1,
    .succ (.add v0 v1), .succ (.mul v0 v0), .succ (.mul v1 v1), .succ (.mul v0 v1),
    .mul v0 (.succ v0), .mul v1 (.succ v1),
    .mul v0 (.succ v1), .mul v1 (.succ v0),
    .add (.mul v0 v0) v0, .add (.mul v1 v1) v1,
    .add (.mul v0 v0) v1, .add (.mul v1 v1) v0,
    .mul v0 (.add v0 v1), .mul v1 (.add v0 v1) ]

private def uniCandidateTerms : List (Term 0) :=
  let x : Term 0 := .var ⟨0, by omega⟩
  let one : Term 0 := .succ .zero
  let two : Term 0 := .succ one
  [ .zero, one, two, .succ two,
    x, .succ x, .succ (.succ x),
    .add x x, .succ (.add x x),
    .mul x x, .succ (.mul x x), .add (.mul x x) x,
    .mul x (.succ x), .mul (.succ x) (.succ x),
    .mul x (.mul x x) ]

private def isBivPolyIdentEq (a b : Term 1) : Bool :=
  allZeroPolys (BivPoly.sub a.toBivPoly b.toBivPoly)

private theorem isBivPolyIdentEq_sound (a b : Term 1) (h : isBivPolyIdentEq a b = true)
    (x y1 : Nat) : a.eval (extendEnv y1 (fun _ => x)) = b.eval (extendEnv y1 (fun _ => x)) := by
  have hz := allZeroPolys_sound _ h (x : Int) (y1 : Int)
  rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
  omega

private def isUniPolyIdentEq (a b : Term 0) : Bool :=
  match polyOfTerm a, polyOfTerm b with
  | some pa, some pb => (Poly.trim (Poly.sub pa pb)).isEmpty
  | _, _ => false

private theorem isUniPolyIdentEq_sound (a b : Term 0) (h : isUniPolyIdentEq a b = true) (x : Nat) :
    a.eval (fun _ => x) = b.eval (fun _ => x) := by
  unfold isUniPolyIdentEq at h
  cases ha : polyOfTerm a with
  | none => simp [ha] at h
  | some pa =>
    cases hb : polyOfTerm b with
    | none => simp [ha, hb] at h
    | some pb =>
      simp only [ha, hb, List.isEmpty_iff] at h
      have hz : Poly.eval (Poly.trim (Poly.sub pa pb)) (x : Int) = 0 := by rw [h]; rfl
      rw [Poly.eval_trim, Poly.eval_sub,
        polyOfTerm_eval a pa x (fun _ => x) rfl ha,
        polyOfTerm_eval b pb x (fun _ => x) rfl hb] at hz
      omega

private def verdictExNotExPolyIdent : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) =>
    if bivCandidateTerms.any fun r => isBivPolyIdentEq (subst0T r a) (subst0T r b) then
      .unsat
    else .unknown
  | .not (.ex (.eq a b)) =>
    if uniCandidateTerms.any fun r => isUniPolyIdentEq (subst0T r a) (subst0T r b) then
      .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExNotExPolyIdent_sound (φ : Formula 0) :
    (verdictExNotExPolyIdent φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictExNotExPolyIdent]
          split
          · rename_i hany
            simp only [List.any_eq_true] at hany
            obtain ⟨r, _, hr⟩ := hany
            intro x ⟨y1, hne⟩
            have heq := isBivPolyIdentEq_sound _ _ hr x y1
            rw [eval_subst0T, eval_subst0T] at heq
            exact hne ⟨r.eval (extendEnv y1 (fun _ => x)), heq⟩
          · trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictExNotExPolyIdent]
        split
        · rename_i hany
          simp only [List.any_eq_true] at hany
          obtain ⟨r, _, hr⟩ := hany
          intro x hne
          have heq := isUniPolyIdentEq_sound _ _ hr x
          rw [eval_subst0T, eval_subst0T] at heq
          exact hne ⟨r.eval (fun _ => x), heq⟩
        · trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 4. Deep Recursive Simplifier (`deepSimplifyDecider`) -/

private def tautF {d : Nat} : Formula d := .eq .zero .zero
private def contraF {d : Nat} : Formula d := .not (.eq .zero .zero)

private def isStrictPos {d : Nat} : Term d → Bool
  | .zero | .var _ => false
  | .succ _ => true
  | .add a b => isStrictPos a || isStrictPos b
  | .mul a b => isStrictPos a && isStrictPos b

private theorem isStrictPos_sound {d : Nat} (t : Term d) (h : isStrictPos t = true)
    (env : Fin (d + 1) → Nat) : 0 < t.eval env := by
  induction t with
  | zero | var _ => simp [isStrictPos] at h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [isStrictPos, Bool.or_eq_true] at h
    rcases h with ha | hb
    · have := iha ha; simp [Term.eval]; omega
    · have := ihb hb; simp [Term.eval]; omega
  | mul a b iha ihb =>
    simp only [isStrictPos, Bool.and_eq_true] at h
    exact Nat.mul_pos (iha h.1) (ihb h.2)

private def simpTerm {d : Nat} : Term d → Term d
  | .zero => .zero
  | .var i => .var i
  | .succ t => .succ (simpTerm t)
  | .add a b =>
    match simpTerm a, simpTerm b with
    | .zero, b' => b'
    | a', .zero => a'
    | .succ a', b' => .succ (.add a' b')
    | a', .succ b' => .succ (.add a' b')
    | a', b' => .add a' b'
  | .mul a b =>
    match simpTerm a, simpTerm b with
    | .zero, _ => .zero
    | _, .zero => .zero
    | .succ .zero, b' => b'
    | a', .succ .zero => a'
    | a', b' => .mul a' b'

private theorem simpTerm_eval {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    (simpTerm t).eval env = t.eval env := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ t ih => simp [simpTerm, Term.eval, ih]
  | add a b iha ihb =>
    simp only [simpTerm, Term.eval, ← iha, ← ihb]
    cases simpTerm a <;> cases simpTerm b <;> simp [Term.eval] <;> omega
  | mul a b iha ihb =>
    simp only [simpTerm, Term.eval, ← iha, ← ihb]
    cases simpTerm a with
    | zero => simp [Term.eval]
    | succ u =>
      cases u with
      | zero => cases simpTerm b <;> simp [Term.eval]
      | _ =>
        cases simpTerm b with
        | zero => simp [Term.eval]
        | succ v => cases v <;> simp [Term.eval]
        | _ => rfl
    | var _ | add _ _ | mul _ _ =>
      cases simpTerm b with
      | zero => simp [Term.eval]
      | succ v => cases v <;> simp [Term.eval]
      | var _ | add _ _ | mul _ _ => rfl

private def simpEqZero {d : Nat} (recur : Term d → Term d → Formula d) (t : Term d) : Formula d :=
  if isStrictPos t then contraF
  else match t with
  | .add u v => .and (recur .zero u) (recur .zero v)
  | .mul u v =>
    if isStrictPos u then recur .zero v
    else if isStrictPos v then recur .zero u
    else .eq .zero (.mul u v)
  | _ => .eq .zero t

private theorem simpEqZero_eval {d : Nat} (recur : Term d → Term d → Formula d)
    (hrec : ∀ a b env, (recur a b).eval env ↔ a.eval env = b.eval env)
    (t : Term d) (env : Fin (d + 1) → Nat) :
    (simpEqZero recur t).eval env ↔ 0 = t.eval env := by
  unfold simpEqZero
  split
  · rename_i hp
    have hpos := isStrictPos_sound t hp env
    simp only [contraF, Formula.eval]
    exact ⟨fun h => absurd trivial h, fun h => by omega⟩
  · cases t with
    | add u v =>
      simp only [Formula.eval, hrec, Term.eval]
      omega
    | mul u v =>
      dsimp only
      split
      · rename_i hpu
        have hu := isStrictPos_sound u hpu env
        rw [hrec]; simp only [Term.eval]
        constructor
        · intro hv; rw [← hv]; simp
        · intro hmul; rcases Nat.mul_eq_zero.mp hmul.symm with h0 | h0 <;> omega
      · split
        · rename_i _ hpv
          have hv := isStrictPos_sound v hpv env
          rw [hrec]; simp only [Term.eval]
          constructor
          · intro hu; rw [← hu]; simp
          · intro hmul; rcases Nat.mul_eq_zero.mp hmul.symm with h0 | h0 <;> omega
        · rfl
    | zero | var _ | succ _ => rfl

private def simpEq {d : Nat} : Nat → Term d → Term d → Formula d
  | 0, a, b => if a == b then tautF else .eq a b
  | fuel + 1, a, b =>
    if a == b then tautF
    else match a, b with
    | .succ a', .succ b' => simpEq fuel a' b'
    | .zero, b' => simpEqZero (simpEq fuel) b'
    | a', .zero => simpEqZero (simpEq fuel) a'
    | .add a1 a2, .add b1 b2 =>
      if a1 == b1 then simpEq fuel a2 b2
      else if a2 == b2 then simpEq fuel a1 b1
      else if a1 == b2 then simpEq fuel a2 b1
      else if a2 == b1 then simpEq fuel a1 b2
      else .eq (.add a1 a2) (.add b1 b2)
    | .add a1 a2, b' =>
      if a1 == b' then simpEq fuel a2 .zero
      else if a2 == b' then simpEq fuel a1 .zero
      else .eq (.add a1 a2) b'
    | a', .add b1 b2 =>
      if a' == b1 then simpEq fuel .zero b2
      else if a' == b2 then simpEq fuel .zero b1
      else .eq a' (.add b1 b2)
    | .succ a', b' =>
      if a' == b' then contraF else .eq (.succ a') b'
    | a', .succ b' =>
      if a' == b' then contraF else .eq a' (.succ b')
    | a', b' => .eq a' b'

private theorem simpEq_eval {d : Nat} :
    ∀ (fuel : Nat) (a b : Term d) (env : Fin (d + 1) → Nat),
      (simpEq fuel a b).eval env ↔ a.eval env = b.eval env
  | 0, a, b, env => by
    unfold simpEq
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [tautF, Formula.eval]
    · rfl
  | fuel + 1, a, b, env => by
    unfold simpEq
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [tautF, Formula.eval]
    · cases a <;> cases b <;> dsimp only
      all_goals try rfl
      all_goals try (rw [simpEq_eval fuel]; simp [Term.eval])
      all_goals try (rw [simpEqZero_eval (simpEq fuel) (simpEq_eval fuel)]; first | exact Iff.rfl | exact eq_comm)
      all_goals try (
        split
        · rename_i h; simp only [beq_iff_eq] at h; subst h
          first
          | (simp [Term.eval, contraF, Formula.eval]; omega)
          | (simp only [Term.eval, simpEq_eval fuel]; omega)
        · first
          | (split
             · rename_i h2; simp only [beq_iff_eq] at h2; subst h2
               simp only [Term.eval, simpEq_eval fuel]; omega
             · first
               | (split
                  · rename_i h3; simp only [beq_iff_eq] at h3; subst h3
                    simp only [Term.eval, simpEq_eval fuel]; omega
                  · split
                    · rename_i h4; simp only [beq_iff_eq] at h4; subst h4
                      simp only [Term.eval, simpEq_eval fuel]; omega
                    · rfl)
               | rfl)
          | rfl)
      all_goals (
        split
        · try (rename_i h; simp only [beq_iff_eq] at h; subst h)
          simp [contraF, Formula.eval, Term.eval]
        · rfl)

private def instTerms (d : Nat) : List (Term d) :=
  .zero :: .succ .zero :: (List.finRange (d + 1)).map .var

private def extractVar0Eq {d : Nat} (a b : Term (d + 1)) : Option (Term d) :=
  if a == .var ⟨0, Nat.zero_lt_succ (d + 1)⟩ && !b.usesVarAt 0 then some (subst0T .zero b)
  else if b == .var ⟨0, Nat.zero_lt_succ (d + 1)⟩ && !a.usesVarAt 0 then some (subst0T .zero a)
  else none

private theorem extractVar0Eq_sound {d : Nat} {a b : Term (d + 1)} {t : Term d}
    (h : extractVar0Eq a b = some t) (env : Fin (d + 1) → Nat) (v : Nat) :
    (a.eval (extendEnv v env) = b.eval (extendEnv v env)) ↔ v = t.eval env := by
  unfold extractVar0Eq at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨rfl, hnu⟩
    rw [eval_subst0T]
    have heq := eval_insEnv_of_not_usesVarAt_term 0 (Nat.zero_le d) v 0 env b hnu
    rw [insEnv_zero, insEnv_zero] at heq
    simp only [Term.eval, extendEnv, heq]
  · split at h
    · rename_i _ hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      rcases hc with ⟨rfl, hnu⟩
      rw [eval_subst0T]
      have heq := eval_insEnv_of_not_usesVarAt_term 0 (Nat.zero_le d) v 0 env a hnu
      rw [insEnv_zero, insEnv_zero] at heq
      simp only [Term.eval, extendEnv, heq, eq_comm]
    · cases h

/-- Recursive existential-substitution extractor through nested `.and` trees.
    Pure structural recursion on `fuel : Nat` (no `WellFounded.fix`). -/
private def extractExSubst {d : Nat} : Nat → Formula (d + 1) → Option (Term d × Option (Formula (d + 1)))
  | 0, _ => none
  | _ + 1, .eq a b =>
    match extractVar0Eq a b with
    | some t => some (t, none)
    | none => none
  | fuel + 1, .and c1 c2 =>
    match extractExSubst fuel c1 with
    | some (t, none) => some (t, some c2)
    | some (t, some r1) => some (t, some (.and r1 c2))
    | none =>
      match extractExSubst fuel c2 with
      | some (t, none) => some (t, some c1)
      | some (t, some r2) => some (t, some (.and c1 r2))
      | none => none
  | _ + 1, _ => none

private theorem extractExSubst_sound {d : Nat} :
    ∀ (fuel : Nat) (f : Formula (d + 1)) (env : Fin (d + 1) → Nat),
      (∀ t, extractExSubst fuel f = some (t, none) →
        ∀ v, f.eval (extendEnv v env) ↔ v = t.eval env) ∧
      (∀ t rest, extractExSubst fuel f = some (t, some rest) →
        ∀ v, f.eval (extendEnv v env) ↔ v = t.eval env ∧ rest.eval (extendEnv v env))
  | 0, _, _ =>
    ⟨fun _ h => by simp [extractExSubst] at h, fun _ _ h => by simp [extractExSubst] at h⟩
  | _ + 1, .eq a b, env => by
    refine ⟨?_, ?_⟩
    · intro t h v
      simp only [extractExSubst] at h
      cases hx : extractVar0Eq a b with
      | none => simp [hx] at h
      | some t' =>
        simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact extractVar0Eq_sound hx env v
    · intro t rest h
      simp only [extractExSubst] at h
      cases hx : extractVar0Eq a b <;> simp [hx] at h
  | fuel + 1, .and c1 c2, env => by
    have ih1 := extractExSubst_sound fuel c1 env
    have ih2 := extractExSubst_sound fuel c2 env
    refine ⟨?_, ?_⟩
    · intro t h
      simp only [extractExSubst] at h
      cases h1 : extractExSubst fuel c1 with
      | some p => rcases p with ⟨t1, m1⟩; cases m1 <;> simp [h1] at h
      | none =>
        cases h2 : extractExSubst fuel c2 with
        | some p => rcases p with ⟨t2, m2⟩; cases m2 <;> simp [h1, h2] at h
        | none => simp [h1, h2] at h
    · intro t rest h v
      simp only [extractExSubst] at h
      cases h1 : extractExSubst fuel c1 with
      | some p =>
        rcases p with ⟨t1, m1⟩
        cases m1 with
        | none =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Formula.eval, ih1.1 t1 h1 v]
        | some r1 =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Formula.eval, ih1.2 t1 r1 h1 v, and_assoc]
      | none =>
        cases h2 : extractExSubst fuel c2 with
        | some p =>
          rcases p with ⟨t2, m2⟩
          cases m2 with
          | none =>
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [Formula.eval, ih2.1 t2 h2 v, and_comm]
          | some r2 =>
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [Formula.eval, ih2.2 t2 r2 h2 v]
            tauto
        | none => simp [h1, h2] at h
  | _ + 1, .not _, _ =>
    ⟨fun _ h => by simp [extractExSubst] at h, fun _ _ h => by simp [extractExSubst] at h⟩
  | _ + 1, .ex _, _ =>
    ⟨fun _ h => by simp [extractExSubst] at h, fun _ _ h => by simp [extractExSubst] at h⟩

private theorem extractExSubst_none_eval {d : Nat} {fuel : Nat} {f : Formula (d + 1)} {t : Term d}
    (h : extractExSubst fuel f = some (t, none)) (env : Fin (d + 1) → Nat) :
    ∃ v, f.eval (extendEnv v env) :=
  ⟨t.eval env, ((extractExSubst_sound fuel f env).1 t h (t.eval env)).mpr rfl⟩

private theorem extractExSubst_some_eval {d : Nat} {fuel : Nat} {f rest : Formula (d + 1)} {t : Term d}
    (h : extractExSubst fuel f = some (t, some rest)) (env : Fin (d + 1) → Nat) :
    (subst0F t rest).eval env ↔ ∃ v, f.eval (extendEnv v env) := by
  rw [eval_subst0F]
  have hs := (extractExSubst_sound fuel f env).2 t rest h
  constructor
  · intro hr; exact ⟨t.eval env, (hs (t.eval env)).mpr ⟨rfl, hr⟩⟩
  · rintro ⟨v, hf⟩; obtain ⟨rfl, hr⟩ := (hs v).mp hf; exact hr

private def simplifyF : Nat → {d : Nat} → Formula d → Formula d
  | 0, _, f => f
  | fuel + 1, _, .eq a b => simpEq 6 (simpTerm a) (simpTerm b)
  | fuel + 1, d, .not f =>
    let s := simplifyF fuel f
    if s == tautF then contraF
    else if s == contraF then tautF
    else match s with
    | .not g => g
    | .ex ebody =>
      if (instTerms d).any fun t => simplifyF fuel (subst0F t ebody) == tautF then contraF
      else match ebody with
      | .not (.eq a b) =>
        if simpEq 6 (simpTerm (subst0T .zero a)) (simpTerm (subst0T .zero b)) == contraF ||
           simpEq 6 (simpTerm (subst0T (.succ .zero) a)) (simpTerm (subst0T (.succ .zero) b)) == contraF
        then contraF
        else .not (.ex ebody)
      | .not (.and a b) =>
        -- Universal scope extrusion: ¬∃y. ¬(a ∧ b) ↔ (∀y. a) ∧ (∀y. b)
        if !a.usesVarAt 0 then
          simplifyF fuel (.and (subst0F .zero a) (.not (.ex (.not b))))
        else if !b.usesVarAt 0 then
          simplifyF fuel (.and (.not (.ex (.not a))) (subst0F .zero b))
        else .not (.ex ebody)
      | _ => .not (.ex ebody)
    | _ => .not s
  | fuel + 1, _, .and a b =>
    let sa := simplifyF fuel a
    if sa == contraF then contraF
    else
      let sb := simplifyF fuel b
      if sb == contraF then contraF
      else if sa == tautF then sb
      else if sb == tautF then sa
      else if sa == sb then sa
      else if sa == .not sb || sb == .not sa then contraF
      else .and sa sb
  | fuel + 1, d, .ex body =>
    let sb := simplifyF fuel body
    if sb == tautF then tautF
    else if sb == contraF then contraF
    else if !sb.usesVarAt 0 then subst0F .zero sb
    else match extractExSubst 8 sb with
    | some (_, none) => tautF
    | some (t, some rest) => simplifyF fuel (subst0F t rest)
    | none =>
      match sb with
      | .and c1 c2 =>
        -- Existential scope extrusion: ∃y. (c1 ∧ c2) when one side doesn't use y
        if !c1.usesVarAt 0 then
          simplifyF fuel (.and (subst0F .zero c1) (.ex c2))
        else if !c2.usesVarAt 0 then
          simplifyF fuel (.and (.ex c1) (subst0F .zero c2))
        else if (instTerms d).any fun t => simplifyF fuel (subst0F t sb) == tautF then tautF
        else .ex sb
      | .ex inner =>
        -- Swappable ∃y1 ∃y2: if swapping y1, y2 exposes a var0 = t substitution, eliminate!
        match extractExSubst 8 (swap01F inner) with
        | some (_, none) => tautF
        | some (t, some rest) => simplifyF fuel (.ex (subst0F t rest))
        | none =>
          if (instTerms d).any fun t => simplifyF fuel (subst0F t sb) == tautF then tautF
          else .ex sb
      | _ =>
        if (instTerms d).any fun t => simplifyF fuel (subst0F t sb) == tautF then tautF
        else .ex sb

private theorem simplifyF_eval :
    ∀ (fuel : Nat) {d : Nat} (f : Formula d) (env : Fin (d + 1) → Nat),
      (simplifyF fuel f).eval env ↔ f.eval env
  | 0, _, _, _ => Iff.rfl
  | _fuel + 1, _, .eq a b, env => by
    simp only [simplifyF, simpEq_eval, simpTerm_eval, Formula.eval]
  | fuel + 1, d, .not f, env => by
    simp only [simplifyF]
    have ihf := simplifyF_eval fuel f env
    split
    · rename_i ht; simp only [beq_iff_eq] at ht; rw [ht] at ihf
      simp [contraF, tautF, Formula.eval] at ihf ⊢; exact ihf
    · split
      · rename_i _ hc; simp only [beq_iff_eq] at hc; rw [hc] at ihf
        simp [contraF, tautF, Formula.eval] at ihf ⊢; exact ihf
      · generalize hs : simplifyF fuel f = s at ihf
        cases s with
        | not g =>
          simp only [Formula.eval] at ihf ⊢
          exact ⟨fun hg hf => ihf.mpr hf hg, fun hnf => Classical.byContradiction fun hng => hnf (ihf.mp hng)⟩
        | ex ebody =>
          dsimp only
          split
          · rename_i hany
            simp only [List.any_eq_true, beq_iff_eq] at hany
            obtain ⟨t, _, ht⟩ := hany
            have hinst := simplifyF_eval fuel (subst0F t ebody) env
            rw [ht] at hinst
            have hsat : ebody.eval (extendEnv (t.eval env) env) :=
              (eval_subst0F t ebody env).mp (hinst.mp rfl)
            simp only [contraF, Formula.eval] at ihf ⊢
            exact ⟨fun h => absurd trivial h, fun hnf => absurd (ihf.mp ⟨t.eval env, hsat⟩) hnf⟩
          · cases ebody with
            | not inner =>
              cases inner with
              | eq a b =>
                dsimp only
                split
                · rename_i hc
                  simp only [Bool.or_eq_true, beq_iff_eq] at hc
                  simp only [contraF, Formula.eval] at ihf ⊢
                  refine ⟨fun h => absurd trivial h, fun hnf => ?_⟩
                  rcases hc with h0 | h1
                  · have he0 := simpEq_eval 6 (simpTerm (subst0T .zero a)) (simpTerm (subst0T .zero b)) env
                    rw [h0] at he0
                    simp only [contraF, Formula.eval, simpTerm_eval, eval_subst0T, Term.eval] at he0
                    exact absurd (he0.mpr (Classical.byContradiction fun hne => hnf (ihf.mp ⟨0, hne⟩))) (by simp)
                  · have he1 := simpEq_eval 6 (simpTerm (subst0T (.succ .zero) a)) (simpTerm (subst0T (.succ .zero) b)) env
                    rw [h1] at he1
                    simp only [contraF, Formula.eval, simpTerm_eval, eval_subst0T, Term.eval] at he1
                    exact absurd (he1.mpr (Classical.byContradiction fun hne => hnf (ihf.mp ⟨1, hne⟩))) (by simp)
                · simp only [Formula.eval]; exact not_congr ihf
              | and a b =>
                dsimp only
                split
                · rename_i hnu
                  simp only [Bool.not_eq_true'] at hnu
                  rw [simplifyF_eval fuel]
                  simp only [Formula.eval] at ihf ⊢
                  rw [← ihf]
                  constructor
                  · rintro ⟨ha, hnb⟩ ⟨v, hnab⟩
                    exact hnab ⟨(eval_subst0F_of_not_usesVar0 a hnu v env).mp ha,
                      Classical.byContradiction fun hbv => hnb ⟨v, hbv⟩⟩
                  · intro hnex
                    refine ⟨(eval_subst0F_of_not_usesVar0 a hnu 0 env).mpr
                      (Classical.byContradiction fun ha => hnex ⟨0, fun ⟨ha', _⟩ => ha ha'⟩), ?_⟩
                    rintro ⟨v, hbv⟩
                    exact hnex ⟨v, fun ⟨_, hb'⟩ => hbv hb'⟩
                · split
                  · rename_i _ hnu
                    simp only [Bool.not_eq_true'] at hnu
                    rw [simplifyF_eval fuel]
                    simp only [Formula.eval] at ihf ⊢
                    rw [← ihf]
                    constructor
                    · rintro ⟨hna, hb⟩ ⟨v, hnab⟩
                      exact hnab ⟨Classical.byContradiction fun hav => hna ⟨v, hav⟩,
                        (eval_subst0F_of_not_usesVar0 b hnu v env).mp hb⟩
                    · intro hnex
                      refine ⟨?_, (eval_subst0F_of_not_usesVar0 b hnu 0 env).mpr
                        (Classical.byContradiction fun hb => hnex ⟨0, fun ⟨_, hb'⟩ => hb hb'⟩)⟩
                      rintro ⟨v, hav⟩
                      exact hnex ⟨v, fun ⟨ha', _⟩ => hav ha'⟩
                  · simp only [Formula.eval]; exact not_congr ihf
              | not _ | ex _ => simp only [Formula.eval]; exact not_congr ihf
            | eq _ _ | and _ _ | ex _ => simp only [Formula.eval]; exact not_congr ihf
        | eq _ _ | and _ _ => simp only [Formula.eval]; exact not_congr ihf
  | fuel + 1, _, .and a b, env => by
    simp only [simplifyF]
    have iha := simplifyF_eval fuel a env
    have ihb := simplifyF_eval fuel b env
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc] at iha
      simp [contraF, Formula.eval] at iha ⊢; intro ha _; exact iha ha
    · split
      · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc] at ihb
        simp [contraF, Formula.eval] at ihb ⊢; intro _ hb; exact ihb hb
      · split
        · rename_i ht; simp only [beq_iff_eq] at ht; rw [ht] at iha
          simp only [tautF, Formula.eval] at iha ⊢
          exact ⟨fun h => ⟨iha.mp trivial, ihb.mp h⟩, fun h => ihb.mpr h.2⟩
        · split
          · rename_i ht; simp only [beq_iff_eq] at ht; rw [ht] at ihb
            simp only [tautF, Formula.eval] at ihb ⊢
            exact ⟨fun h => ⟨iha.mp h, ihb.mp trivial⟩, fun h => iha.mpr h.1⟩
          · split
            · rename_i heq; simp only [beq_iff_eq] at heq; rw [← heq] at ihb
              simp only [Formula.eval]
              exact ⟨fun h => ⟨iha.mp h, ihb.mp h⟩, fun h => iha.mpr h.1⟩
            · split
              · rename_i hneg
                simp only [Bool.or_eq_true, beq_iff_eq] at hneg
                simp only [contraF, Formula.eval]
                refine ⟨fun h => absurd trivial h, fun ⟨ha, hb⟩ => ?_⟩
                rcases hneg with h1 | h2
                · have h1' := iha.mpr ha; rw [h1] at h1'; exact absurd (h1' (ihb.mpr hb)) (by simp)
                · have h2' := ihb.mpr hb; rw [h2] at h2'; exact absurd (h2' (iha.mpr ha)) (by simp)
              · simp only [Formula.eval]; exact and_congr iha ihb
  | fuel + 1, d, .ex body, env => by
    simp only [simplifyF]
    have ihb : ∀ v, (simplifyF fuel body).eval (extendEnv v env) ↔ body.eval (extendEnv v env) :=
      fun v => simplifyF_eval fuel body (extendEnv v env)
    split
    · rename_i ht; simp only [beq_iff_eq] at ht
      simp only [tautF, Formula.eval]
      exact ⟨fun _ => ⟨0, (ihb 0).mp (by rw [ht]; rfl)⟩, fun _ => trivial⟩
    · split
      · rename_i _ hc; simp only [beq_iff_eq] at hc
        simp only [contraF, Formula.eval]
        exact ⟨fun h => absurd trivial h, fun ⟨v, hv⟩ => by have := (ihb v).mpr hv; rw [hc] at this; exact absurd (this rfl) (by simp)⟩
      · split
        · rename_i _ _ hnu
          simp only [Bool.not_eq_true'] at hnu
          simp only [Formula.eval]
          constructor
          · intro h0; exact ⟨0, (ihb 0).mp ((eval_subst0F_of_not_usesVar0 _ hnu 0 env).mp h0)⟩
          · rintro ⟨v, hv⟩; exact (eval_subst0F_of_not_usesVar0 _ hnu v env).mpr ((ihb v).mpr hv)
        · generalize hsb : simplifyF fuel body = sb at ihb
          cases hex : extractExSubst 8 sb with
          | some p =>
            rcases p with ⟨t, mrest⟩
            cases mrest with
            | none =>
              simp only [tautF, Formula.eval]
              exact ⟨fun _ => by obtain ⟨v, hv⟩ := extractExSubst_none_eval hex env; exact ⟨v, (ihb v).mp hv⟩,
                fun _ => trivial⟩
            | some rest =>
              rw [simplifyF_eval fuel, extractExSubst_some_eval hex env]
              exact exists_congr ihb
          | none =>
            cases sb with
            | and c1 c2 =>
              dsimp only
              split
              · rename_i hnu
                simp only [Bool.not_eq_true'] at hnu
                rw [simplifyF_eval fuel]
                simp only [Formula.eval]
                constructor
                · rintro ⟨hc1, v, hc2⟩
                  exact ⟨v, (ihb v).mp ⟨(eval_subst0F_of_not_usesVar0 c1 hnu v env).mp hc1, hc2⟩⟩
                · rintro ⟨v, hv⟩
                  have ⟨hc1, hc2⟩ := (ihb v).mpr hv
                  exact ⟨(eval_subst0F_of_not_usesVar0 c1 hnu v env).mpr hc1, v, hc2⟩
              · split
                · rename_i _ hnu
                  simp only [Bool.not_eq_true'] at hnu
                  rw [simplifyF_eval fuel]
                  simp only [Formula.eval]
                  constructor
                  · rintro ⟨⟨v, hc1⟩, hc2⟩
                    exact ⟨v, (ihb v).mp ⟨hc1, (eval_subst0F_of_not_usesVar0 c2 hnu v env).mp hc2⟩⟩
                  · rintro ⟨v, hv⟩
                    have ⟨hc1, hc2⟩ := (ihb v).mpr hv
                    exact ⟨⟨v, hc1⟩, (eval_subst0F_of_not_usesVar0 c2 hnu v env).mpr hc2⟩
                · split
                  · rename_i hany
                    simp only [List.any_eq_true, beq_iff_eq] at hany
                    obtain ⟨t, _, ht⟩ := hany
                    have hinst := simplifyF_eval fuel (subst0F t (.and c1 c2)) env
                    rw [ht] at hinst
                    simp only [tautF, Formula.eval]
                    exact ⟨fun _ => ⟨t.eval env, (ihb (t.eval env)).mp ((eval_subst0F t _ env).mp (hinst.mp rfl))⟩,
                      fun _ => trivial⟩
                  · simp only [Formula.eval]; exact exists_congr ihb
            | ex inner =>
              dsimp only
              cases hsw : extractExSubst 8 (swap01F inner) with
              | some p =>
                rcases p with ⟨t, mrest⟩
                cases mrest with
                | none =>
                  simp only [tautF, Formula.eval]
                  refine ⟨fun _ => ?_, fun _ => trivial⟩
                  obtain ⟨v1, hv1⟩ := extractExSubst_none_eval hsw (extendEnv 0 env)
                  exact ⟨v1, (ihb v1).mp ⟨0, (eval_swap01F inner v1 0 env).mp hv1⟩⟩
                | some rest =>
                  rw [simplifyF_eval fuel]
                  simp only [Formula.eval]
                  constructor
                  · rintro ⟨v2, hsub⟩
                    obtain ⟨v1, hv1⟩ := (extractExSubst_some_eval hsw (extendEnv v2 env)).mp hsub
                    exact ⟨v1, (ihb v1).mp ⟨v2, (eval_swap01F inner v1 v2 env).mp hv1⟩⟩
                  · rintro ⟨v1, hv1⟩
                    obtain ⟨v2, hv2⟩ := (ihb v1).mpr hv1
                    exact ⟨v2, (extractExSubst_some_eval hsw (extendEnv v2 env)).mpr
                      ⟨v1, (eval_swap01F inner v1 v2 env).mpr hv2⟩⟩
              | none =>
                dsimp only
                split
                · rename_i hany
                  simp only [List.any_eq_true, beq_iff_eq] at hany
                  obtain ⟨t, _, ht⟩ := hany
                  have hinst := simplifyF_eval fuel (subst0F t (.ex inner)) env
                  rw [ht] at hinst
                  simp only [tautF, Formula.eval]
                  exact ⟨fun _ => ⟨t.eval env, (ihb (t.eval env)).mp ((eval_subst0F t _ env).mp (hinst.mp rfl))⟩,
                    fun _ => trivial⟩
                · simp only [Formula.eval]; exact exists_congr ihb
            | eq a b =>
              dsimp only
              split
              · rename_i hany
                simp only [List.any_eq_true, beq_iff_eq] at hany
                obtain ⟨t, _, ht⟩ := hany
                have hinst := simplifyF_eval fuel (subst0F t (.eq a b)) env
                rw [ht] at hinst
                simp only [tautF, Formula.eval]
                exact ⟨fun _ => ⟨t.eval env, (ihb (t.eval env)).mp ((eval_subst0F t (.eq a b) env).mp (hinst.mp rfl))⟩,
                  fun _ => trivial⟩
              · simp only [Formula.eval]; exact exists_congr ihb
            | not g =>
              dsimp only
              split
              · rename_i hany
                simp only [List.any_eq_true, beq_iff_eq] at hany
                obtain ⟨t, _, ht⟩ := hany
                have hinst := simplifyF_eval fuel (subst0F t (.not g)) env
                rw [ht] at hinst
                simp only [tautF, Formula.eval]
                exact ⟨fun _ => ⟨t.eval env, (ihb (t.eval env)).mp ((eval_subst0F t (.not g) env).mp (hinst.mp rfl))⟩,
                  fun _ => trivial⟩
              · simp only [Formula.eval]; exact exists_congr ihb

private theorem verdict_holds_of_equiv {φ φ' : Formula 0} (heq : ∀ m, Sat φ' m ↔ Sat φ m)
    {v : Verdict} (hv : v.Holds φ') : v.Holds φ := by
  cases v with
  | unknown => trivial
  | unsat => intro m hm; exact hv m ((heq m).mpr hm)
  | constSat => intro m; exact (heq m).symm.trans ((hv m).trans (heq 0))
  | witness c => exact (heq c).mp hv
  | allLe b => intro m hm; exact hv m ((heq m).mpr hm)
  | notUnique opt =>
    refine ⟨fun ⟨m, hm, huniq⟩ => hv.1 ⟨m, (heq m).mpr hm, fun m' hm' => huniq m' ((heq m').mp hm')⟩,
            fun w hw => (heq w).mp (hv.2 w hw)⟩

/-! ## 5. General Depth-Polymorphic Modular Obstruction (`deepModDecider`) -/

private def evalMod {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) : Term d → Nat
  | .zero => 0
  | .var i => env i % m
  | .succ t => (evalMod m env t + 1) % m
  | .add a b => (evalMod m env a + evalMod m env b) % m
  | .mul a b => (evalMod m env a * evalMod m env b) % m

private theorem evalMod_sound {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (t : Term d) :
    evalMod m env t = t.eval env % m := by
  induction t with
  | zero => simp [evalMod, Term.eval]
  | var _ => rfl
  | succ t ih => simp [evalMod, Term.eval, ih, Nat.add_mod]
  | add a b iha ihb => simp [evalMod, Term.eval, iha, ihb, Nat.add_mod]
  | mul a b iha ihb => simp [evalMod, Term.eval, iha, ihb, Nat.mul_mod]

private theorem evalMod_ext {d : Nat} (m : Nat) (env1 env2 : Fin (d + 1) → Nat) (t : Term d)
    (heq : ∀ i, env1 i % m = env2 i % m) :
    evalMod m env1 t = evalMod m env2 t := by
  induction t with
  | zero => rfl
  | var i => exact heq i
  | succ t ih => simp [evalMod, ih]
  | add a b iha ihb => simp [evalMod, iha, ihb]
  | mul a b iha ihb => simp [evalMod, iha, ihb]

private def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allLt k p

private theorem allLt_sound (n : Nat) (p : Nat → Bool) (h : allLt n p = true) :
    ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro k hk
    by_cases he : k = m
    · subst he; exact h.1
    · exact ih h.2 k (by omega)

private def anyLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => p k || anyLt k p

private theorem anyLt_sound (n : Nat) (p : Nat → Bool) (h : anyLt n p = true) :
    ∃ k, k < n ∧ p k = true := by
  induction n with
  | zero => simp [anyLt] at h
  | succ m ih =>
    simp only [anyLt, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨m, by omega, h1⟩
    · obtain ⟨k, hk, hp⟩ := ih h2
      exact ⟨k, by omega, hp⟩

private def noSolMod1 {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (a b : Term (d + 1)) : Bool :=
  m > 0 && allLt m (fun y => evalMod m (extendEnv y env) a != evalMod m (extendEnv y env) b)

private theorem noSolMod1_sound {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (a b : Term (d + 1))
    (h : noSolMod1 m env a b = true) :
    ¬ ∃ y, a.eval (extendEnv y env) = b.eval (extendEnv y env) := by
  simp only [noSolMod1, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨y, hy⟩
  have hlt : y % m < m := Nat.mod_lt y h.1
  have hne := allLt_sound m _ h.2 (y % m) hlt
  simp only [bne_iff_ne] at hne
  have heq : ∀ i, extendEnv (y % m) env i % m = extendEnv y env i % m := by
    intro ⟨iv, hi⟩
    cases iv with
    | zero => simp [extendEnv, Nat.mod_mod]
    | succ j => rfl
  have ha := evalMod_ext m _ _ a heq
  have hb := evalMod_ext m _ _ b heq
  exact hne (by rw [ha, hb, evalMod_sound, evalMod_sound, hy])

private def noSolMod2 {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (a b : Term (d + 2)) : Bool :=
  m > 0 && allLt m (fun y1 => noSolMod1 m (extendEnv y1 env) a b)

private theorem noSolMod2_sound {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (a b : Term (d + 2))
    (h : noSolMod2 m env a b = true) :
    ¬ ∃ y1 y2, a.eval (extendEnv y2 (extendEnv y1 env)) = b.eval (extendEnv y2 (extendEnv y1 env)) := by
  simp only [noSolMod2, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨y1, y2, hy⟩
  have h1 := allLt_sound m _ h.2 (y1 % m) (Nat.mod_lt y1 h.1)
  have hno := noSolMod1_sound m (extendEnv (y1 % m) env) a b h1
  -- reduce modulo m on y1 too
  simp only [noSolMod1, Bool.and_eq_true, decide_eq_true_eq] at h1
  have hne := allLt_sound m _ h1.2 (y2 % m) (Nat.mod_lt y2 h.1)
  simp only [bne_iff_ne] at hne
  have heq : ∀ i, extendEnv (y2 % m) (extendEnv (y1 % m) env) i % m =
      extendEnv y2 (extendEnv y1 env) i % m := by
    intro ⟨iv, hi⟩
    match iv with
    | 0 => simp [extendEnv, Nat.mod_mod]
    | 1 => simp [extendEnv, Nat.mod_mod]
    | j + 2 => rfl
  have ha := evalMod_ext m _ _ a heq
  have hb := evalMod_ext m _ _ b heq
  exact hne (by rw [ha, hb, evalMod_sound, evalMod_sound, hy])

private def noSolMod3 {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (a b : Term (d + 3)) : Bool :=
  m > 0 && allLt m (fun y1 => noSolMod2 m (extendEnv y1 env) a b)

private theorem noSolMod3_sound {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (a b : Term (d + 3))
    (h : noSolMod3 m env a b = true) :
    ¬ ∃ y1 y2 y3,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 env))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 env))) := by
  simp only [noSolMod3, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨y1, y2, y3, hy⟩
  have h1 := allLt_sound m _ h.2 (y1 % m) (Nat.mod_lt y1 h.1)
  simp only [noSolMod2, Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := allLt_sound m _ h1.2 (y2 % m) (Nat.mod_lt y2 h.1)
  simp only [noSolMod1, Bool.and_eq_true, decide_eq_true_eq] at h2
  have hne := allLt_sound m _ h2.2 (y3 % m) (Nat.mod_lt y3 h.1)
  simp only [bne_iff_ne] at hne
  have heq : ∀ i, extendEnv (y3 % m) (extendEnv (y2 % m) (extendEnv (y1 % m) env)) i % m =
      extendEnv y3 (extendEnv y2 (extendEnv y1 env)) i % m := by
    intro ⟨iv, hi⟩
    match iv with
    | 0 => simp [extendEnv, Nat.mod_mod]
    | 1 => simp [extendEnv, Nat.mod_mod]
    | 2 => simp [extendEnv, Nat.mod_mod]
    | j + 3 => rfl
  have ha := evalMod_ext m _ _ a heq
  have hb := evalMod_ext m _ _ b heq
  exact hne (by rw [ha, hb, evalMod_sound, evalMod_sound, hy])

private def verdictDeepMod : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    match findNatOpt 6 (fun x => [2, 3, 4, 5, 7, 8, 9, 11].any fun m => noSolMod1 m (fun _ => x) a b) with
    | some x => .witness x
    | none => .unknown
  | .not (.ex (.ex (.eq a b))) =>
    match findNatOpt 6 (fun x => [2, 3, 4, 5, 7, 8].any fun m => noSolMod2 m (fun _ => x) a b) with
    | some x => .witness x
    | none => .unknown
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    match findNatOpt 4 (fun x => [2, 3, 4, 5].any fun m => noSolMod3 m (fun _ => x) a b) with
    | some x => .witness x
    | none => .unknown
  | .ex (.not (.ex (.eq a b))) =>
    match findNatOpt 4 (fun x =>
      (findNatOpt 4 (fun y1 =>
        [2, 3, 4, 5, 7, 8].any fun m => noSolMod1 m (extendEnv y1 (fun _ => x)) a b)).isSome) with
    | some x => .witness x
    | none => .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    match findNatOpt 4 (fun x =>
      (findNatOpt 4 (fun y1 =>
        [2, 3, 4, 5, 7].any fun m => noSolMod2 m (extendEnv y1 (fun _ => x)) a b)).isSome) with
    | some x => .witness x
    | none => .unknown
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    match findNatOpt 3 (fun x =>
      (findNatOpt 3 (fun y1 =>
        (findNatOpt 3 (fun y2 =>
          [2, 3, 4, 5].any fun m => noSolMod1 m (extendEnv y2 (extendEnv y1 (fun _ => x))) a b)).isSome)).isSome) with
    | some x => .witness x
    | none => .unknown
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if [2, 3, 4, 5, 7].any (fun m => m > 0 && allLt m (fun x => anyLt m (fun y1 => noSolMod1 m (extendEnv y1 (fun _ => x)) a b))) then
      .unsat
    else .unknown
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    if [2, 3, 4].any (fun m => m > 0 && allLt m (fun x => anyLt m (fun y1 => noSolMod2 m (extendEnv y1 (fun _ => x)) a b))) then
      .unsat
    else .unknown
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    if [2, 3, 4].any (fun m => m > 0 && allLt m (fun x => allLt m (fun y1 => anyLt m (fun y2 => noSolMod1 m (extendEnv y2 (extendEnv y1 (fun _ => x))) a b)))) then
      .unsat
    else .unknown
  | .ex (.eq a b) =>
    if [11, 13, 16].any (fun m => m > 0 && allLt m (fun x => noSolMod1 m (fun _ => x) a b)) then
      .unsat
    else .unknown
  | .ex (.ex (.eq a b)) =>
    if [2, 3, 4, 5, 7, 8].any (fun m => m > 0 && allLt m (fun x => noSolMod2 m (fun _ => x) a b)) then
      .unsat
    else .unknown
  | .ex (.ex (.ex (.eq a b))) =>
    if [2, 3, 4].any (fun m => m > 0 && allLt m (fun x => noSolMod3 m (fun _ => x) a b)) then
      .unsat
    else .unknown
  | _ => .unknown

private theorem noSolMod1_of_mod_env {d : Nat} (m : Nat) (hm : m > 0)
    (env1 env2 : Fin (d + 1) → Nat) (heq : ∀ i, env1 i % m = env2 i % m)
    (a b : Term (d + 1)) (h : noSolMod1 m env1 a b = true) :
    ¬ ∃ y, a.eval (extendEnv y env2) = b.eval (extendEnv y env2) := by
  simp only [noSolMod1, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨y, hy⟩
  have hne := allLt_sound m _ h.2 (y % m) (Nat.mod_lt y hm)
  simp only [bne_iff_ne] at hne
  have heq' : ∀ i, extendEnv (y % m) env1 i % m = extendEnv y env2 i % m := by
    intro ⟨iv, hi⟩
    cases iv with
    | zero => simp [extendEnv, Nat.mod_mod]
    | succ j => exact heq ⟨j, Nat.lt_of_succ_lt_succ hi⟩
  have ha := evalMod_ext m _ _ a heq'
  have hb := evalMod_ext m _ _ b heq'
  exact hne (by rw [ha, hb, evalMod_sound, evalMod_sound, hy])

private theorem noSolMod2_of_mod_env {d : Nat} (m : Nat) (hm : m > 0)
    (env1 env2 : Fin (d + 1) → Nat) (heq : ∀ i, env1 i % m = env2 i % m)
    (a b : Term (d + 2)) (h : noSolMod2 m env1 a b = true) :
    ¬ ∃ y1 y2, a.eval (extendEnv y2 (extendEnv y1 env2)) = b.eval (extendEnv y2 (extendEnv y1 env2)) := by
  simp only [noSolMod2, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨y1, y2, hy⟩
  have h1 := allLt_sound m _ h.2 (y1 % m) (Nat.mod_lt y1 hm)
  exact noSolMod1_of_mod_env m hm (extendEnv (y1 % m) env1) (extendEnv y1 env2) (by
    intro ⟨iv, hi⟩
    cases iv with
    | zero => simp [extendEnv, Nat.mod_mod]
    | succ j => exact heq ⟨j, Nat.lt_of_succ_lt_succ hi⟩) a b h1 ⟨y2, hy⟩

private theorem noSolMod3_of_mod_env {d : Nat} (m : Nat) (hm : m > 0)
    (env1 env2 : Fin (d + 1) → Nat) (heq : ∀ i, env1 i % m = env2 i % m)
    (a b : Term (d + 3)) (h : noSolMod3 m env1 a b = true) :
    ¬ ∃ y1 y2 y3,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 env2))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 env2))) := by
  simp only [noSolMod3, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨y1, y2, y3, hy⟩
  have h1 := allLt_sound m _ h.2 (y1 % m) (Nat.mod_lt y1 hm)
  exact noSolMod2_of_mod_env m hm (extendEnv (y1 % m) env1) (extendEnv y1 env2) (by
    intro ⟨iv, hi⟩
    cases iv with
    | zero => simp [extendEnv, Nat.mod_mod]
    | succ j => exact heq ⟨j, Nat.lt_of_succ_lt_succ hi⟩) a b h1 ⟨y2, y3, hy⟩

private theorem verdictDeepMod_sound (φ : Formula 0) : (verdictDeepMod φ).Holds φ := by
  cases φ with
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictDeepMod]
        cases hf : findNatOpt 6 _ with
        | none => trivial
        | some x =>
          have hx := findNatOpt_sound _ _ hf
          simp only [List.any_eq_true] at hx
          obtain ⟨m, _, hm⟩ := hx
          exact noSolMod1_sound m (fun _ => x) a b hm
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictDeepMod]
          cases hf : findNatOpt 6 _ with
          | none => trivial
          | some x =>
            have hx := findNatOpt_sound _ _ hf
            simp only [List.any_eq_true] at hx
            obtain ⟨m, _, hm⟩ := hx
            exact noSolMod2_sound m (fun _ => x) a b hm
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictDeepMod]
            cases hf : findNatOpt 4 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              simp only [List.any_eq_true] at hx
              obtain ⟨m, _, hm⟩ := hx
              exact noSolMod3_sound m (fun _ => x) a b hm
          | _ => trivial
        | _ => trivial
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictDeepMod]
            split
            · rename_i hany
              simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
              obtain ⟨m, _, hm, hall⟩ := hany
              intro x hsat
              obtain ⟨y1, _, hno⟩ := anyLt_sound m _ (allLt_sound m _ hall (x % m) (Nat.mod_lt x hm))
              have hne : ¬ ∃ y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
                  b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) :=
                noSolMod1_of_mod_env m hm (extendEnv y1 (fun _ => x % m)) (extendEnv y1 (fun _ => x)) (by
                  intro ⟨iv, hi⟩
                  cases iv with
                  | zero => rfl
                  | succ j => simp [extendEnv, Nat.mod_mod]) a b hno
              exact hsat ⟨y1, hne⟩
            · trivial
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictDeepMod]
              split
              · rename_i hany
                simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
                obtain ⟨m, _, hm, hall⟩ := hany
                intro x hsat
                obtain ⟨y1, _, hno⟩ := anyLt_sound m _ (allLt_sound m _ hall (x % m) (Nat.mod_lt x hm))
                have hne : ¬ ∃ y2 y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
                    b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) :=
                  noSolMod2_of_mod_env m hm (extendEnv y1 (fun _ => x % m)) (extendEnv y1 (fun _ => x)) (by
                    intro ⟨iv, hi⟩
                    cases iv with
                    | zero => rfl
                    | succ j => simp [extendEnv, Nat.mod_mod]) a b hno
                exact hsat ⟨y1, hne⟩
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | ex f =>
    cases f with
    | eq a b =>
      simp only [verdictDeepMod]
      split
      · rename_i hany
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
        obtain ⟨m, _, hm, hall⟩ := hany
        intro x ⟨y1, hy⟩
        have hno := allLt_sound m _ hall (x % m) (Nat.mod_lt x hm)
        exact noSolMod1_of_mod_env m hm (fun _ => x % m) (fun _ => x)
          (fun _ => Nat.mod_mod x m) a b hno ⟨y1, hy⟩
      · trivial
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictDeepMod]
          cases hf : findNatOpt 4 _ with
          | none => trivial
          | some x =>
            have hx := findNatOpt_sound _ _ hf
            simp only [Option.isSome_iff_exists] at hx
            obtain ⟨y1, hy1⟩ := hx
            have hm := findNatOpt_sound _ _ hy1
            simp only [List.any_eq_true] at hm
            obtain ⟨m, _, hno⟩ := hm
            exact ⟨y1, noSolMod1_sound m (extendEnv y1 (fun _ => x)) a b hno⟩
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictDeepMod]
            cases hf : findNatOpt 4 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              simp only [Option.isSome_iff_exists] at hx
              obtain ⟨y1, hy1⟩ := hx
              have hm := findNatOpt_sound _ _ hy1
              simp only [List.any_eq_true] at hm
              obtain ⟨m, _, hno⟩ := hm
              exact ⟨y1, noSolMod2_sound m (extendEnv y1 (fun _ => x)) a b hno⟩
          | _ => trivial
        | not i =>
          cases i with
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictDeepMod]
              split
              · rename_i hany
                simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
                obtain ⟨m, _, hm, hall⟩ := hany
                intro x ⟨y1, hsat⟩
                have hall1 := allLt_sound m _ hall (x % m) (Nat.mod_lt x hm)
                obtain ⟨y2, _, hno⟩ := anyLt_sound m _ (allLt_sound m _ hall1 (y1 % m) (Nat.mod_lt y1 hm))
                have hne : ¬ ∃ y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
                    b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) :=
                  noSolMod1_of_mod_env m hm (extendEnv y2 (extendEnv (y1 % m) (fun _ => x % m)))
                    (extendEnv y2 (extendEnv y1 (fun _ => x))) (by
                      intro ⟨iv, hi⟩
                      match iv with
                      | 0 => rfl
                      | 1 => simp [extendEnv, Nat.mod_mod]
                      | j + 2 => simp [extendEnv, Nat.mod_mod]) a b hno
                exact hsat ⟨y2, hne⟩
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictDeepMod]
        split
        · rename_i hany
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
          obtain ⟨m, _, hm, hall⟩ := hany
          intro x ⟨y1, y2, hy⟩
          have hno := allLt_sound m _ hall (x % m) (Nat.mod_lt x hm)
          exact noSolMod2_of_mod_env m hm (fun _ => x % m) (fun _ => x)
            (fun _ => Nat.mod_mod x m) a b hno ⟨y1, y2, hy⟩
        · trivial
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictDeepMod]
          split
          · rename_i hany
            simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
            obtain ⟨m, _, hm, hall⟩ := hany
            intro x ⟨y1, y2, y3, hy⟩
            have hno := allLt_sound m _ hall (x % m) (Nat.mod_lt x hm)
            exact noSolMod3_of_mod_env m hm (fun _ => x % m) (fun _ => x)
              (fun _ => Nat.mod_mod x m) a b hno ⟨y1, y2, y3, hy⟩
          · trivial
        | _ => trivial
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictDeepMod]
            cases hf : findNatOpt 3 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              simp only [Option.isSome_iff_exists] at hx
              obtain ⟨y1, hy1⟩ := hx
              have hy1' := findNatOpt_sound _ _ hy1
              simp only [Option.isSome_iff_exists] at hy1'
              obtain ⟨y2, hy2⟩ := hy1'
              have hm := findNatOpt_sound _ _ hy2
              simp only [List.any_eq_true] at hm
              obtain ⟨m, _, hno⟩ := hm
              exact ⟨y1, y2, noSolMod1_sound m (extendEnv y2 (extendEnv y1 (fun _ => x))) a b hno⟩
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 6. Universal & Existential Overshoot (`overshootDecider`) -/

/-- True if `t.eval env ≥ env ⟨k, hk⟩` for all `env`. -/
private def termGeVar {d : Nat} (k : Nat) : Term d → Bool
  | .zero => false
  | .var i => i.val == k
  | .succ t => termGeVar k t
  | .add a b => termGeVar k a || termGeVar k b
  | .mul a b => (termGeVar k a && isStrictPos b) || (termGeVar k b && isStrictPos a)

private theorem termGeVar_sound {d : Nat} (k : Nat) (hk : k < d + 1) (t : Term d)
    (h : termGeVar k t = true) (env : Fin (d + 1) → Nat) :
    env ⟨k, hk⟩ ≤ t.eval env := by
  induction t with
  | zero => simp [termGeVar] at h
  | var i =>
    simp only [termGeVar, beq_iff_eq] at h
    have hi : i = ⟨k, hk⟩ := Fin.ext h
    rw [hi]; exact Nat.le_refl _
  | succ t ih =>
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVar, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hpb⟩ | ⟨hb, hpa⟩
    · have := iha ha; have := isStrictPos_sound b hpb env
      calc env ⟨k, hk⟩ = env ⟨k, hk⟩ * 1 := (Nat.mul_one _).symm
        _ ≤ a.eval env * b.eval env := Nat.mul_le_mul ‹_› (by omega)
    · have := ihb hb; have := isStrictPos_sound a hpa env
      calc env ⟨k, hk⟩ = 1 * env ⟨k, hk⟩ := (Nat.one_mul _).symm
        _ ≤ a.eval env * b.eval env := Nat.mul_le_mul (by omega) ‹_›

/-- True if `t` uses no variable with index `≤ k`. -/
private def noVarLe {d : Nat} (k : Nat) : Term d → Bool
  | .zero => true
  | .var i => decide (k < i.val)
  | .succ t => noVarLe k t
  | .add a b => noVarLe k a && noVarLe k b
  | .mul a b => noVarLe k a && noVarLe k b

private theorem eval_eq_of_noVarLe {d : Nat} (k : Nat) (t : Term d) (h : noVarLe k t = true)
    (env1 env2 : Fin (d + 1) → Nat) (hagree : ∀ i : Fin (d + 1), k < i.val → env1 i = env2 i) :
    t.eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [noVarLe, decide_eq_true_eq] at h
    exact hagree i h
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [noVarLe, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [noVarLe, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

private def hasOvershoot {d : Nat} (k : Nat) (a b : Term d) : Bool :=
  (noVarLe k a && termGeVar k b) || (noVarLe k b && termGeVar k a)

private theorem hasOvershoot_1 {d : Nat} (a b : Term (d + 2)) (h : hasOvershoot 1 a b = true)
    (env : Fin (d + 1) → Nat) :
    ∃ y1, ∀ y2, a.eval (extendEnv y2 (extendEnv y1 env)) ≠ b.eval (extendEnv y2 (extendEnv y1 env)) := by
  simp only [hasOvershoot, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hna, hgb⟩ | ⟨hnb, hga⟩
  · refine ⟨a.eval (extendEnv 0 (extendEnv 0 env)) + 1, fun y2 => ?_⟩
    have ha := eval_eq_of_noVarLe 1 a hna
      (extendEnv y2 (extendEnv (a.eval (extendEnv 0 (extendEnv 0 env)) + 1) env))
      (extendEnv 0 (extendEnv 0 env)) (by
        intro ⟨iv, hi⟩ hgt
        simp only [] at hgt
        cases iv with
        | zero => simp at hgt
        | succ j => cases j with | zero => simp at hgt | succ _ => rfl)
    have hb := termGeVar_sound 1 (by omega) b hgb
      (extendEnv y2 (extendEnv (a.eval (extendEnv 0 (extendEnv 0 env)) + 1) env))
    simp only [extendEnv] at hb
    omega
  · refine ⟨b.eval (extendEnv 0 (extendEnv 0 env)) + 1, fun y2 => ?_⟩
    have hb := eval_eq_of_noVarLe 1 b hnb
      (extendEnv y2 (extendEnv (b.eval (extendEnv 0 (extendEnv 0 env)) + 1) env))
      (extendEnv 0 (extendEnv 0 env)) (by
        intro ⟨iv, hi⟩ hgt
        simp only [] at hgt
        cases iv with
        | zero => simp at hgt
        | succ j => cases j with | zero => simp at hgt | succ _ => rfl)
    have ha := termGeVar_sound 1 (by omega) a hga
      (extendEnv y2 (extendEnv (b.eval (extendEnv 0 (extendEnv 0 env)) + 1) env))
    simp only [extendEnv] at ha
    omega

private theorem hasOvershoot_2 {d : Nat} (a b : Term (d + 3)) (h : hasOvershoot 2 a b = true)
    (env : Fin (d + 1) → Nat) :
    ∃ y1, ∀ y2 y3,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 env))) ≠
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 env))) := by
  simp only [hasOvershoot, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hna, hgb⟩ | ⟨hnb, hga⟩
  · refine ⟨a.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) + 1, fun y2 y3 => ?_⟩
    have ha := eval_eq_of_noVarLe 2 a hna
      (extendEnv y3 (extendEnv y2 (extendEnv (a.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) + 1) env)))
      (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) (by
        intro ⟨iv, hi⟩ hgt
        cases iv with
        | zero => simp at hgt
        | succ j => cases j with
          | zero => simp at hgt
          | succ m => cases m with | zero => simp at hgt | succ _ => rfl)
    have hb := termGeVar_sound 2 (by omega) b hgb
      (extendEnv y3 (extendEnv y2 (extendEnv (a.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) + 1) env)))
    simp only [extendEnv] at hb
    omega
  · refine ⟨b.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) + 1, fun y2 y3 => ?_⟩
    have hb := eval_eq_of_noVarLe 2 b hnb
      (extendEnv y3 (extendEnv y2 (extendEnv (b.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) + 1) env)))
      (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) (by
        intro ⟨iv, hi⟩ hgt
        cases iv with
        | zero => simp at hgt
        | succ j => cases j with
          | zero => simp at hgt
          | succ m => cases m with | zero => simp at hgt | succ _ => rfl)
    have ha := termGeVar_sound 2 (by omega) a hga
      (extendEnv y3 (extendEnv y2 (extendEnv (b.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 env))) + 1) env)))
    simp only [extendEnv] at ha
    omega

private def verdictOvershoot : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if hasOvershoot 1 a b then .unsat else .unknown
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    if hasOvershoot 2 a b then .unsat else .unknown
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    if hasOvershoot 1 a b then .witness 0 else .unknown
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    if hasOvershoot 1 a b then .unsat else .unknown
  | .ex (.not (.ex (.eq a b))) =>
    if hasOvershoot 1 a b then .witness 0 else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if hasOvershoot 2 a b then .witness 0 else .unknown
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    if hasOvershoot 1 a b then .witness 0 else .unknown
  | _ => .unknown

private theorem verdictOvershoot_sound (φ : Formula 0) : (verdictOvershoot φ).Holds φ := by
  cases φ with
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictOvershoot]
            split
            · rename_i ho
              intro x hsat
              obtain ⟨y1, hy1⟩ := hasOvershoot_1 a b ho (fun _ => x)
              exact hsat ⟨y1, fun ⟨y2, heq⟩ => hy1 y2 heq⟩
            · trivial
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictOvershoot]
              split
              · rename_i ho
                intro x hsat
                obtain ⟨y1, hy1⟩ := hasOvershoot_2 a b ho (fun _ => x)
                exact hsat ⟨y1, fun ⟨y2, y3, heq⟩ => hy1 y2 y3 heq⟩
              · trivial
            | _ => trivial
          | not j =>
            cases j with
            | ex k =>
              cases k with
              | eq a b =>
                simp only [verdictOvershoot]
                split
                · rename_i ho
                  intro ⟨y1, hsat⟩
                  obtain ⟨y2, hy2⟩ := hasOvershoot_1 a b ho (extendEnv y1 (fun _ => 0))
                  exact hsat ⟨y2, fun ⟨y3, heq⟩ => hy2 y3 heq⟩
                · trivial
              | _ => trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictOvershoot]
          split
          · rename_i ho
            obtain ⟨y1, hy1⟩ := hasOvershoot_1 a b ho (fun _ => 0)
            exact ⟨y1, fun ⟨y2, heq⟩ => hy1 y2 heq⟩
          · trivial
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictOvershoot]
            split
            · rename_i ho
              obtain ⟨y1, hy1⟩ := hasOvershoot_2 a b ho (fun _ => 0)
              exact ⟨y1, fun ⟨y2, y3, heq⟩ => hy1 y2 y3 heq⟩
            · trivial
          | _ => trivial
        | not i =>
          cases i with
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictOvershoot]
              split
              · rename_i ho
                intro x ⟨y1, hsat⟩
                obtain ⟨y2, hy2⟩ := hasOvershoot_1 a b ho (extendEnv y1 (fun _ => x))
                exact hsat ⟨y2, fun ⟨y3, heq⟩ => hy2 y3 heq⟩
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictOvershoot]
            split
            · rename_i ho
              obtain ⟨y2, hy2⟩ := hasOvershoot_1 a b ho (extendEnv 0 (fun _ => 0))
              exact ⟨0, y2, fun ⟨y3, heq⟩ => hy2 y3 heq⟩
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 7. Universal Instantiation & Conjunction Upper-Bound Filter (`univInstAndConjDecider`) -/

private def verdictToUpperBound : Verdict → Option (Option Nat)
  | .unsat => some none
  | .allLe b => some (some b)
  | _ => none

private theorem verdictToUpperBound_sound {φ : Formula 0} {v : Verdict} (hv : v.Holds φ) :
    (verdictToUpperBound v = some none → ∀ m, ¬ Sat φ m) ∧
    (∀ b, verdictToUpperBound v = some (some b) → ∀ m, Sat φ m → m ≤ b) := by
  cases v with
  | unsat => exact ⟨fun _ => hv, fun _ h => by simp [verdictToUpperBound] at h⟩
  | allLe b' =>
    refine ⟨fun h => by simp [verdictToUpperBound] at h, fun b h => ?_⟩
    simp only [verdictToUpperBound, Option.some.injEq] at h; subst h; exact hv
  | unknown | constSat | witness _ | notUnique _ =>
    exact ⟨fun h => by simp [verdictToUpperBound] at h, fun _ h => by simp [verdictToUpperBound] at h⟩

private def baseUpperBound (φ : Formula 0) : Option (Option Nat) :=
  if φ == contraF then some none
  else
    match verdictToUpperBound (polyQFDecider.run φ) with
    | some r => some r
    | none =>
      match verdictToUpperBound (polyPosDecider.run φ) with
      | some r => some r
      | none =>
        match verdictToUpperBound (verdictLinearY1 φ) with
        | some r => some r
        | none =>
          match verdictToUpperBound (verdictDeepMod φ) with
          | some r => some r
          | none => verdictToUpperBound (verdictOvershoot φ)

private theorem baseUpperBound_sound (φ : Formula 0) :
    (baseUpperBound φ = some none → ∀ m, ¬ Sat φ m) ∧
    (∀ b, baseUpperBound φ = some (some b) → ∀ m, Sat φ m → m ≤ b) := by
  unfold baseUpperBound
  split
  · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    exact ⟨fun _ m hm => hm rfl, fun _ h => by cases h⟩
  · cases h1 : verdictToUpperBound (polyQFDecider.run φ) with
    | some r =>
      dsimp only
      exact ⟨fun h => by
          simp only [Option.some.injEq] at h; subst h
          exact (verdictToUpperBound_sound (polyQFDecider.sound φ)).1 h1,
        fun b h => by
          simp only [Option.some.injEq] at h; subst h
          exact (verdictToUpperBound_sound (polyQFDecider.sound φ)).2 b h1⟩
    | none =>
      dsimp only
      cases h2 : verdictToUpperBound (polyPosDecider.run φ) with
      | some r =>
        dsimp only
        exact ⟨fun h => by
            simp only [Option.some.injEq] at h; subst h
            exact (verdictToUpperBound_sound (polyPosDecider.sound φ)).1 h2,
          fun b h => by
            simp only [Option.some.injEq] at h; subst h
            exact (verdictToUpperBound_sound (polyPosDecider.sound φ)).2 b h2⟩
      | none =>
        dsimp only
        cases h3 : verdictToUpperBound (verdictLinearY1 φ) with
        | some r =>
          dsimp only
          exact ⟨fun h => by
              simp only [Option.some.injEq] at h; subst h
              exact (verdictToUpperBound_sound (verdictLinearY1_sound φ)).1 h3,
            fun b h => by
              simp only [Option.some.injEq] at h; subst h
              exact (verdictToUpperBound_sound (verdictLinearY1_sound φ)).2 b h3⟩
        | none =>
          dsimp only
          cases h4 : verdictToUpperBound (verdictDeepMod φ) with
          | some r =>
            dsimp only
            exact ⟨fun h => by
                simp only [Option.some.injEq] at h; subst h
                exact (verdictToUpperBound_sound (verdictDeepMod_sound φ)).1 h4,
              fun b h => by
                simp only [Option.some.injEq] at h; subst h
                exact (verdictToUpperBound_sound (verdictDeepMod_sound φ)).2 b h4⟩
          | none =>
            dsimp only
            exact verdictToUpperBound_sound (verdictOvershoot_sound φ)

private def univInstTerms0 : List (Term 0) :=
  [.zero, .succ .zero, .succ (.succ .zero), .var ⟨0, by omega⟩, .succ (.var ⟨0, by omega⟩)]

private def findFirstOpt {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as =>
    match f a with
    | some b => some b
    | none => findFirstOpt f as

private theorem findFirstOpt_sound {α β : Type} (f : α → Option β) (l : List α) {b : β}
    (h : findFirstOpt f l = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp [findFirstOpt] at h
  | cons a as ih =>
    simp only [findFirstOpt] at h
    cases hf : f a with
    | some b' =>
      simp only [hf, Option.some.injEq] at h; subst h
      exact ⟨a, List.mem_cons_self, hf⟩
    | none =>
      simp only [hf] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private def univInstTerms1 : List (Term 1) :=
  [.zero, .succ .zero, .var ⟨0, by omega⟩, .var ⟨1, by omega⟩]

private def proveUpperBound : Nat → Formula 0 → Option (Option Nat)
  | 0, φ => baseUpperBound φ
  | fuel + 1, φ =>
    match baseUpperBound φ with
    | some r => some r
    | none =>
      match φ with
      | .and a b =>
        match proveUpperBound fuel a with
        | some r => some r
        | none => proveUpperBound fuel b
      | .not (.ex body) =>
        findFirstOpt (fun t => proveUpperBound fuel (simplifyF 6 (.not (subst0F t body)))) univInstTerms0
      | .ex (.not (.ex body)) =>
        findFirstOpt (fun t => proveUpperBound fuel (simplifyF 6 (.ex (.not (subst0F t body))))) univInstTerms1
      | .ex (.and a b) =>
        match proveUpperBound fuel (simplifyF 6 (.ex a)) with
        | some r => some r
        | none => proveUpperBound fuel (simplifyF 6 (.ex b))
      | _ => none

private theorem proveUpperBound_sound :
    ∀ (fuel : Nat) (φ : Formula 0),
      (proveUpperBound fuel φ = some none → ∀ m, ¬ Sat φ m) ∧
      (∀ b, proveUpperBound fuel φ = some (some b) → ∀ m, Sat φ m → m ≤ b)
  | 0, φ => baseUpperBound_sound φ
  | fuel + 1, φ => by
    unfold proveUpperBound
    cases hb : baseUpperBound φ with
    | some r =>
      dsimp only
      exact ⟨fun h => by
          simp only [Option.some.injEq] at h; subst h
          exact (baseUpperBound_sound φ).1 hb,
        fun b h => by
          simp only [Option.some.injEq] at h; subst h
          exact (baseUpperBound_sound φ).2 b hb⟩
    | none =>
      dsimp only
      cases φ with
      | and a b =>
        dsimp only
        cases ha : proveUpperBound fuel a with
        | some r =>
          dsimp only
          exact ⟨fun h => by
              simp only [Option.some.injEq] at h; subst h
              intro m hm; exact (proveUpperBound_sound fuel a).1 ha m hm.1,
            fun bd h => by
              simp only [Option.some.injEq] at h; subst h
              intro m hm; exact (proveUpperBound_sound fuel a).2 bd ha m hm.1⟩
        | none =>
          dsimp only
          exact ⟨fun h m hm => (proveUpperBound_sound fuel b).1 h m hm.2,
            fun bd h m hm => (proveUpperBound_sound fuel b).2 bd h m hm.2⟩
      | not f =>
        cases f with
        | ex body =>
          dsimp only
          refine ⟨?_, ?_⟩
          · intro h m hm
            obtain ⟨t, _, ht⟩ := findFirstOpt_sound _ _ h
            have hinst : Sat (simplifyF 6 (.not (subst0F t body))) m := by
              rw [Sat, simplifyF_eval 6]
              intro hbody
              exact hm ⟨t.eval (fun _ => m), (eval_subst0F t body (fun _ => m)).mp hbody⟩
            exact (proveUpperBound_sound fuel _).1 ht m hinst
          · intro bd h m hm
            obtain ⟨t, _, ht⟩ := findFirstOpt_sound _ _ h
            have hinst : Sat (simplifyF 6 (.not (subst0F t body))) m := by
              rw [Sat, simplifyF_eval 6]
              intro hbody
              exact hm ⟨t.eval (fun _ => m), (eval_subst0F t body (fun _ => m)).mp hbody⟩
            exact (proveUpperBound_sound fuel _).2 bd ht m hinst
        | _ => exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
      | eq _ _ => exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
      | ex g =>
        cases g with
        | not inner =>
          cases inner with
          | ex body =>
            dsimp only
            refine ⟨?_, ?_⟩
            · intro h m ⟨y1, hno⟩
              obtain ⟨t, _, ht⟩ := findFirstOpt_sound _ _ h
              have hinst : Sat (simplifyF 6 (.ex (.not (subst0F t body)))) m := by
                rw [Sat, simplifyF_eval 6]
                refine ⟨y1, fun hbody => ?_⟩
                exact hno ⟨t.eval (extendEnv y1 (fun _ => m)), (eval_subst0F t body (extendEnv y1 (fun _ => m))).mp hbody⟩
              exact (proveUpperBound_sound fuel _).1 ht m hinst
            · intro bd h m ⟨y1, hno⟩
              obtain ⟨t, _, ht⟩ := findFirstOpt_sound _ _ h
              have hinst : Sat (simplifyF 6 (.ex (.not (subst0F t body)))) m := by
                rw [Sat, simplifyF_eval 6]
                refine ⟨y1, fun hbody => ?_⟩
                exact hno ⟨t.eval (extendEnv y1 (fun _ => m)), (eval_subst0F t body (extendEnv y1 (fun _ => m))).mp hbody⟩
              exact (proveUpperBound_sound fuel _).2 bd ht m hinst
          | eq _ _ | not _ | and _ _ => exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
        | and a b =>
          dsimp only
          cases ha : proveUpperBound fuel (simplifyF 6 (.ex a)) with
          | some r =>
            dsimp only
            exact ⟨fun h => by
                simp only [Option.some.injEq] at h; subst h
                intro m ⟨y1, h1, _⟩
                have hs : Sat (simplifyF 6 (.ex a)) m := (simplifyF_eval 6 (.ex a) (fun _ => m)).mpr ⟨y1, h1⟩
                exact (proveUpperBound_sound fuel _).1 ha m hs,
              fun bd h => by
                simp only [Option.some.injEq] at h; subst h
                intro m ⟨y1, h1, _⟩
                have hs : Sat (simplifyF 6 (.ex a)) m := (simplifyF_eval 6 (.ex a) (fun _ => m)).mpr ⟨y1, h1⟩
                exact (proveUpperBound_sound fuel _).2 bd ha m hs⟩
          | none =>
            dsimp only
            exact ⟨fun h m ⟨y1, _, h2⟩ =>
                (proveUpperBound_sound fuel _).1 h m ((simplifyF_eval 6 (.ex b) (fun _ => m)).mpr ⟨y1, h2⟩),
              fun bd h m ⟨y1, _, h2⟩ =>
                (proveUpperBound_sound fuel _).2 bd h m ((simplifyF_eval 6 (.ex b) (fun _ => m)).mpr ⟨y1, h2⟩)⟩
        | eq _ _ | ex _ => exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩

private def verdictUnivInstAndConj (φ : Formula 0) : Verdict :=
  match proveUpperBound 3 φ with
  | some none => .unsat
  | some (some b) => .allLe b
  | none => .unknown

private theorem verdictUnivInstAndConj_sound (φ : Formula 0) :
    (verdictUnivInstAndConj φ).Holds φ := by
  unfold verdictUnivInstAndConj
  cases hp : proveUpperBound 3 φ with
  | none => trivial
  | some r =>
    cases r with
    | none => exact (proveUpperBound_sound 3 φ).1 hp
    | some b => exact (proveUpperBound_sound 3 φ).2 b hp

/-! ## 8. Universal-Equality Over-Approximation (`relaxUnivEqDecider`) -/

/-- Monotone over-approximation of positive formulas:
    replaces `¬∃y1..yk. ¬(a = b)` (`∀y1..yk. a = b`) with a conjunction of concrete
    `{0, 1}` corner instantiations, preserving `f.eval env → (relaxPos f).eval env`. -/
private def relaxPos : {d : Nat} → Formula d → Formula d
  | _, .eq a b => .eq a b
  | _, .and a b => .and (relaxPos a) (relaxPos b)
  | _, .ex body => .ex (relaxPos body)
  | _, .not (.ex (.not (.eq a b))) =>
    .and (subst0F .zero (.eq a b)) (subst0F (.succ .zero) (.eq a b))
  | _, .not (.ex (.ex (.not (.eq a b)))) =>
    let f00 := subst0F .zero (subst0F .zero (.eq a b))
    let f11 := subst0F (.succ .zero) (subst0F (.succ .zero) (.eq a b))
    let f10 := subst0F (.succ .zero) (subst0F .zero (.eq a b))
    .and f00 (.and f11 f10)
  | _, .not (.ex (.ex (.ex (.not (.eq a b))))) =>
    let f000 := subst0F .zero (subst0F .zero (subst0F .zero (.eq a b)))
    let f111 := subst0F (.succ .zero) (subst0F (.succ .zero) (subst0F (.succ .zero) (.eq a b)))
    let f100 := subst0F (.succ .zero) (subst0F .zero (subst0F .zero (.eq a b)))
    .and f000 (.and f111 f100)
  | _, .not f => .not f

private theorem relaxPos_sound :
    ∀ {d : Nat} (f : Formula d) (env : Fin (d + 1) → Nat),
      f.eval env → (relaxPos f).eval env
  | _, .eq _ _, _, h => h
  | _, .and a b, env, h => ⟨relaxPos_sound a env h.1, relaxPos_sound b env h.2⟩
  | _, .ex body, env, h => by obtain ⟨v, hv⟩ := h; exact ⟨v, relaxPos_sound body (extendEnv v env) hv⟩
  | _, .not (.ex (.not (.eq a b))), env, h => by
    simp only [relaxPos, Formula.eval, eval_subst0F, Term.eval]
    exact ⟨Classical.byContradiction fun h0 => h ⟨0, h0⟩,
           Classical.byContradiction fun h1 => h ⟨1, h1⟩⟩
  | _, .not (.ex (.ex (.not (.eq a b)))), env, h => by
    simp only [relaxPos, Formula.eval, eval_subst0F, Term.eval]
    refine ⟨Classical.byContradiction fun h00 => h ⟨0, 0, h00⟩,
            Classical.byContradiction fun h11 => h ⟨1, 1, h11⟩,
            Classical.byContradiction fun h10 => h ⟨1, 0, h10⟩⟩
  | _, .not (.ex (.ex (.ex (.not (.eq a b))))), env, h => by
    simp only [relaxPos, Formula.eval, eval_subst0F, Term.eval]
    refine ⟨Classical.byContradiction fun h000 => h ⟨0, 0, 0, h000⟩,
            Classical.byContradiction fun h111 => h ⟨1, 1, 1, h111⟩,
            Classical.byContradiction fun h100 => h ⟨1, 0, 0, h100⟩⟩
  | _, .not (.eq _ _), _, h => h
  | _, .not (.not _), _, h => h
  | _, .not (.and _ _), _, h => h
  | _, .not (.ex (.eq _ _)), _, h => h
  | _, .not (.ex (.and _ _)), _, h => h
  | _, .not (.ex (.not (.not _))), _, h => h
  | _, .not (.ex (.not (.and _ _))), _, h => h
  | _, .not (.ex (.not (.ex _))), _, h => h
  | _, .not (.ex (.ex (.eq _ _))), _, h => h
  | _, .not (.ex (.ex (.and _ _))), _, h => h
  | _, .not (.ex (.ex (.not (.not _)))), _, h => h
  | _, .not (.ex (.ex (.not (.and _ _)))), _, h => h
  | _, .not (.ex (.ex (.not (.ex _)))), _, h => h
  | _, .not (.ex (.ex (.ex (.eq _ _)))), _, h => h
  | _, .not (.ex (.ex (.ex (.and _ _)))), _, h => h
  | _, .not (.ex (.ex (.ex (.ex _)))), _, h => h
  | _, .not (.ex (.ex (.ex (.not (.not _))))), _, h => h
  | _, .not (.ex (.ex (.ex (.not (.and _ _))))), _, h => h
  | _, .not (.ex (.ex (.ex (.not (.ex _))))), _, h => h

private def checkRelaxedUpperBound (φ : Formula 0) : Option (Option Nat) :=
  let r := relaxPos φ
  if r == φ then none
  else
    let s := simplifyF 8 r
    proveUpperBound 2 s

private theorem checkRelaxedUpperBound_sound (φ : Formula 0) :
    (checkRelaxedUpperBound φ = some none → ∀ m, ¬ Sat φ m) ∧
    (∀ b, checkRelaxedUpperBound φ = some (some b) → ∀ m, Sat φ m → m ≤ b) := by
  unfold checkRelaxedUpperBound
  dsimp only
  split
  · exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  · refine ⟨fun h m hm => ?_, fun b h m hm => ?_⟩
    · have hs : Sat (simplifyF 8 (relaxPos φ)) m :=
        (simplifyF_eval 8 (relaxPos φ) (fun _ => m)).mpr (relaxPos_sound φ (fun _ => m) hm)
      exact (proveUpperBound_sound 2 _).1 h m hs
    · have hs : Sat (simplifyF 8 (relaxPos φ)) m :=
        (simplifyF_eval 8 (relaxPos φ) (fun _ => m)).mpr (relaxPos_sound φ (fun _ => m) hm)
      exact (proveUpperBound_sound 2 _).2 b h m hs

private def verdictRelaxUnivEq (φ : Formula 0) : Verdict :=
  match checkRelaxedUpperBound φ with
  | some none => .unsat
  | some (some b) => .allLe b
  | none =>
    match φ with
    | .not inner =>
      match checkRelaxedUpperBound inner with
      | some none => .witness 0
      | some (some b) => .notUnique (some (b + 1))
      | none => .unknown
    | _ => .unknown

private theorem verdictRelaxUnivEq_sound (φ : Formula 0) : (verdictRelaxUnivEq φ).Holds φ := by
  unfold verdictRelaxUnivEq
  cases h1 : checkRelaxedUpperBound φ with
  | some r =>
    cases r with
    | none => exact (checkRelaxedUpperBound_sound φ).1 h1
    | some b => exact (checkRelaxedUpperBound_sound φ).2 b h1
  | none =>
    dsimp only
    cases φ with
    | not inner =>
      dsimp only
      cases h2 : checkRelaxedUpperBound inner with
      | none => simp only [Verdict.Holds, Verdict.HoldsP]
      | some r =>
        cases r with
        | none => exact (checkRelaxedUpperBound_sound inner).1 h2 0
        | some b =>
          simp only [Verdict.Holds, Verdict.HoldsP]
          refine ⟨?_, ?_⟩
          · rintro ⟨m, _, huniq⟩
            have h1' : Sat (.not inner) (b + 1) := fun hi => by
              have := (checkRelaxedUpperBound_sound inner).2 b h2 (b + 1) hi; omega
            have h2' : Sat (.not inner) (b + 2) := fun hi => by
              have := (checkRelaxedUpperBound_sound inner).2 b h2 (b + 2) hi; omega
            have e1 := huniq (b + 1) h1'
            have e2 := huniq (b + 2) h2'
            omega
          · intro w hw; simp only [Option.some.injEq] at hw; subst hw
            intro hi
            have := (checkRelaxedUpperBound_sound inner).2 b h2 (b + 1) hi; omega
    | eq _ _ | and _ _ | ex _ => trivial

/-! ## 9. Parametric Pair Polynomial Identity & Free-`x` Shift (`pairPolyIdentDecider`) -/

/-- Replace the free variable `Fin.last d` (`x`) with `S(x)` throughout a term. -/
private def shiftFreeXTerm {d : Nat} : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then .succ (.var i) else .var i
  | .succ t => .succ (shiftFreeXTerm t)
  | .add a b => .add (shiftFreeXTerm a) (shiftFreeXTerm b)
  | .mul a b => .mul (shiftFreeXTerm a) (shiftFreeXTerm b)

private def shiftFreeXEnv {d : Nat} (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == d then env i + 1 else env i

private theorem eval_shiftFreeXTerm {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    (shiftFreeXTerm t).eval env = t.eval (shiftFreeXEnv env) := by
  induction t with
  | zero => rfl
  | var i =>
    by_cases h : (i.val == d) = true <;> simp [shiftFreeXTerm, shiftFreeXEnv, Term.eval, h]
  | succ t ih => simp [shiftFreeXTerm, Term.eval, ih]
  | add a b iha ihb => simp [shiftFreeXTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [shiftFreeXTerm, Term.eval, iha, ihb]

private theorem shiftFreeXEnv_extend {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    shiftFreeXEnv (extendEnv v env) = extendEnv v (shiftFreeXEnv env) := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => simp [shiftFreeXEnv, extendEnv]
  | succ j => simp [shiftFreeXEnv, extendEnv]

private def uniPairCands : List (Term 0) :=
  let x : Term 0 := .var ⟨0, by omega⟩
  let one : Term 0 := .succ .zero
  let two : Term 0 := .succ one
  let x2 : Term 0 := .add x x
  let x3 : Term 0 := .add x2 x
  let x4 : Term 0 := .add x2 x2
  [ .zero, one, two,
    x, .succ x, .succ (.succ x),
    x2, .succ x2, .succ (.succ x2), .succ (.succ (.succ x2)), .succ (.succ (.succ (.succ x2))),
    x3, .succ x3, .succ (.succ x3), .succ (.succ (.succ x3)),
    x4, .succ x4, .succ (.succ x4), .succ (.succ (.succ x4)), .succ (.succ (.succ (.succ x4))),
    .mul x x, .succ (.mul x x), .mul x (.succ x) ]

private def bivPairCands1 : List (Term 1) :=
  let v0 : Term 1 := .var ⟨0, by omega⟩ -- y1
  let v1 : Term 1 := .var ⟨1, by omega⟩ -- x
  let one : Term 1 := .succ .zero
  let two : Term 1 := .succ one
  [ .zero, one, two, v0, v1, .succ v0, .succ v1, .add v0 v0, .add v1 v1, .add v0 v1 ]

private def bivPairCands2 : List (Term 1) :=
  let v0 : Term 1 := .var ⟨0, by omega⟩ -- y1
  let v1 : Term 1 := .var ⟨1, by omega⟩ -- x
  let one : Term 1 := .succ .zero
  let two : Term 1 := .succ one
  [ .zero, one, two, v0, v1, .succ v0, .succ v1, .succ (.succ v0), .succ (.succ v1),
    .add v0 v0, .add v1 v1, .add v0 v1,
    .mul v0 v0, .mul v1 v1, .mul v0 v1,
    .succ (.add v0 v0), .succ (.add v1 v1), .succ (.add v0 v1),
    .add (.mul v0 v0) (.succ v0), .add (.mul v1 v1) (.succ v1) ]

private def hasUniPairIdent (a b : Term 2) : Bool :=
  uniPairCands.any fun r2 =>
    let a1 := subst0T (lift0Term r2) a
    let b1 := subst0T (lift0Term r2) b
    uniPairCands.any fun r1 => isUniPolyIdentEq (subst0T r1 a1) (subst0T r1 b1)

private theorem hasUniPairIdent_sound (a b : Term 2) (h : hasUniPairIdent a b = true) (x : Nat) :
    ∃ y1 y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
             b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  simp only [hasUniPairIdent, List.any_eq_true] at h
  obtain ⟨r2, _, r1, _, hid⟩ := h
  have heq := isUniPolyIdentEq_sound _ _ hid x
  rw [eval_subst0T, eval_subst0T, eval_subst0T, eval_subst0T, eval_lift0Term] at heq
  exact ⟨r1.eval (fun _ => x), r2.eval (fun _ => x), heq⟩

private def hasBivPairIdent (a b : Term 3) : Bool :=
  (bivPairCands1.any fun r3 =>
    let a1 := subst0T (lift0Term r3) a
    let b1 := subst0T (lift0Term r3) b
    bivPairCands2.any fun r2 => isBivPolyIdentEq (subst0T r2 a1) (subst0T r2 b1)) ||
  (bivPairCands2.any fun r3 =>
    let a1 := subst0T (lift0Term r3) a
    let b1 := subst0T (lift0Term r3) b
    bivPairCands1.any fun r2 => isBivPolyIdentEq (subst0T r2 a1) (subst0T r2 b1))

private theorem hasBivPairIdent_sound (a b : Term 3) (h : hasBivPairIdent a b = true) (x y1 : Nat) :
    ∃ y2 y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
             b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  simp only [hasBivPairIdent, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨r3, _, r2, _, hid⟩ | ⟨r3, _, r2, _, hid⟩
  · have heq := isBivPolyIdentEq_sound _ _ hid x y1
    rw [eval_subst0T, eval_subst0T, eval_subst0T, eval_subst0T, eval_lift0Term] at heq
    exact ⟨r2.eval (extendEnv y1 (fun _ => x)), r3.eval (extendEnv y1 (fun _ => x)), heq⟩
  · have heq := isBivPolyIdentEq_sound _ _ hid x y1
    rw [eval_subst0T, eval_subst0T, eval_subst0T, eval_subst0T, eval_lift0Term] at heq
    exact ⟨r2.eval (extendEnv y1 (fun _ => x)), r3.eval (extendEnv y1 (fun _ => x)), heq⟩

private def verdictPairPolyIdent : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    if hasUniPairIdent a b then .unsat
    else if hasUniPairIdent (shiftFreeXTerm a) (shiftFreeXTerm b) then .allLe 0
    else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if hasBivPairIdent a b then .unsat
    else if hasBivPairIdent (shiftFreeXTerm a) (shiftFreeXTerm b) then .allLe 0
    else .unknown
  | .ex (.not (.ex (.eq a b))) =>
    let a1 := shiftFreeXTerm a
    let b1 := shiftFreeXTerm b
    if bivCandidateTerms.any fun r => isBivPolyIdentEq (subst0T r a1) (subst0T r b1) then
      .allLe 0
    else .unknown
  | _ => .unknown

private theorem verdictPairPolyIdent_sound (φ : Formula 0) : (verdictPairPolyIdent φ).Holds φ := by
  cases φ with
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictPairPolyIdent]
          split
          · rename_i h0
            intro x hsat; exact hsat (hasUniPairIdent_sound a b h0 x)
          · split
            · rename_i _ h1
              intro x hsat
              cases x with
              | zero => exact Nat.le_refl 0
              | succ m =>
                exfalso
                obtain ⟨y1, y2, heq⟩ := hasUniPairIdent_sound _ _ h1 m
                rw [eval_shiftFreeXTerm, eval_shiftFreeXTerm,
                  shiftFreeXEnv_extend, shiftFreeXEnv_extend] at heq
                have hfe : shiftFreeXEnv (fun _ : Fin 1 => m) = (fun _ : Fin 1 => m + 1) := by
                  funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
                rw [hfe] at heq
                exact hsat ⟨y1, y2, heq⟩
            · trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictPairPolyIdent]
            split
            · rename_i h0
              intro x ⟨y1, hsat⟩; exact hsat (hasBivPairIdent_sound a b h0 x y1)
            · split
              · rename_i _ h1
                intro x ⟨y1, hsat⟩
                cases x with
                | zero => exact Nat.le_refl 0
                | succ m =>
                  exfalso
                  obtain ⟨y2, y3, heq⟩ := hasBivPairIdent_sound _ _ h1 m y1
                  rw [eval_shiftFreeXTerm, eval_shiftFreeXTerm,
                    shiftFreeXEnv_extend, shiftFreeXEnv_extend, shiftFreeXEnv_extend] at heq
                  have hfe : shiftFreeXEnv (fun _ : Fin 1 => m) = (fun _ : Fin 1 => m + 1) := by
                    funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
                  rw [hfe] at heq
                  exact hsat ⟨y2, y3, heq⟩
              · trivial
          | _ => trivial
        | eq a b =>
          simp only [verdictPairPolyIdent]
          split
          · rename_i hany
            simp only [List.any_eq_true] at hany
            obtain ⟨r, _, hr⟩ := hany
            intro x ⟨y1, hsat⟩
            cases x with
            | zero => exact Nat.le_refl 0
            | succ m =>
              exfalso
              have heq := isBivPolyIdentEq_sound _ _ hr m y1
              rw [eval_subst0T, eval_subst0T, eval_shiftFreeXTerm, eval_shiftFreeXTerm,
                shiftFreeXEnv_extend, shiftFreeXEnv_extend] at heq
              have hfe : shiftFreeXEnv (fun _ : Fin 1 => m) = (fun _ : Fin 1 => m + 1) := by
                funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
              rw [hfe] at heq
              exact hsat ⟨r.eval (extendEnv y1 (fun _ => m)), heq⟩
          · trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 10. Polynomial Remainder Theorem Divisibility (`remDivisibilityDecider`) -/

private theorem poly_eval_sub_dvd (p : Poly) (a b : Int) :
    (a - b) ∣ (Poly.eval p a - Poly.eval p b) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons c cs ih =>
    simp only [Poly.eval]
    have h1 : (c + a * Poly.eval cs a) - (c + b * Poly.eval cs b) =
        (a - b) * Poly.eval cs a + b * (Poly.eval cs a - Poly.eval cs b) := by
      rw [Int.sub_mul, Int.mul_sub]; omega
    rw [h1]
    exact Int.dvd_add (Int.dvd_mul_right _ _) (Int.dvd_mul_of_dvd_right ih)

private theorem bivPoly_eval_sub_dvd_x (p : BivPoly) (x1 x2 y : Int) :
    (x1 - x2) ∣ (BivPoly.eval p x1 y - BivPoly.eval p x2 y) := by
  induction p with
  | nil => simp [BivPoly.eval]
  | cons c cs ih =>
    simp only [BivPoly.eval]
    have h1 : (Poly.eval c x1 + y * BivPoly.eval cs x1 y) - (Poly.eval c x2 + y * BivPoly.eval cs x2 y) =
        (Poly.eval c x1 - Poly.eval c x2) + y * (BivPoly.eval cs x1 y - BivPoly.eval cs x2 y) := by
      rw [Int.mul_sub]; omega
    rw [h1]
    exact Int.dvd_add (poly_eval_sub_dvd c x1 x2) (Int.dvd_mul_of_dvd_right ih)

private theorem bivPoly_eval_sub_dvd_y (p : BivPoly) (x y1 y2 : Int) :
    (y1 - y2) ∣ (BivPoly.eval p x y1 - BivPoly.eval p x y2) := by
  induction p with
  | nil => simp [BivPoly.eval]
  | cons c cs ih =>
    simp only [BivPoly.eval]
    have h1 : (Poly.eval c x + y1 * BivPoly.eval cs x y1) - (Poly.eval c x + y2 * BivPoly.eval cs x y2) =
        (y1 - y2) * BivPoly.eval cs x y1 + y2 * (BivPoly.eval cs x y1 - BivPoly.eval cs x y2) := by
      rw [Int.sub_mul, Int.mul_sub]; omega
    rw [h1]
    exact Int.dvd_add (Int.dvd_mul_right _ _) (Int.dvd_mul_of_dvd_right ih)

/-- Evaluate a `BivPoly` at fixed `x = x0`, yielding a `Poly` in `y`. -/
private def bivEvalX (x0 : Int) : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.eval p x0 :: bivEvalX x0 ps

private theorem eval_bivEvalX (x0 : Int) (p : BivPoly) (y : Int) :
    Poly.eval (bivEvalX x0 p) y = BivPoly.eval p x0 y := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [bivEvalX, Poly.eval, BivPoly.eval, ih]

/-- Evaluate a `BivPoly` at fixed `y = y0`, yielding a `Poly` in `x`. -/
private def bivEvalY (y0 : Int) : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.add p (Poly.scale y0 (bivEvalY y0 ps))

private theorem eval_bivEvalY (y0 : Int) (p : BivPoly) (x : Int) :
    Poly.eval (bivEvalY y0 p) x = BivPoly.eval p x y0 := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [bivEvalY, Poly.eval_add, Poly.eval_scale, BivPoly.eval, ih]

/-- For `y = 0..n`, compute max Cauchy root bound on `x` if every `bivEvalY y diff` is non-zero. -/
private def maxXBoundForYLe (diff : BivPoly) : Nat → Option Nat
  | 0 =>
    let p := Poly.trim (bivEvalY 0 diff)
    match p with
    | [] => none
    | _ => some (Poly.bound p)
  | n + 1 =>
    let p := Poly.trim (bivEvalY (n + 1 : Int) diff)
    match p, maxXBoundForYLe diff n with
    | _ :: _, some b => some (max (Poly.bound p) b)
    | _, _ => none

private theorem maxXBoundForYLe_sound (diff : BivPoly) :
    ∀ (n B : Nat), maxXBoundForYLe diff n = some B →
      ∀ (x y : Nat), y ≤ n → BivPoly.eval diff (x : Int) (y : Int) = 0 → x ≤ B
  | 0, B, h, x, y, hy, hz => by
    have hy0 : y = 0 := by omega
    subst hy0
    simp only [maxXBoundForYLe] at h
    generalize hp : Poly.trim (bivEvalY 0 diff) = pt at h
    cases pt with
    | nil => simp at h
    | cons c cs =>
      simp only [Option.some.injEq] at h; subst h
      by_contra hgt
      have hne : Poly.trim (bivEvalY 0 diff) ≠ [] := by rw [hp]; simp
      have htr := Poly.trim_isTrimmedNonEmpty _ hne; rw [hp] at htr
      have hnz := Poly.eval_ne_zero_above_bound (c :: cs) htr x (by omega)
      rw [← hp, Poly.eval_trim, eval_bivEvalY] at hnz
      exact hnz hz
  | n + 1, B, h, x, y, hy, hz => by
    simp only [maxXBoundForYLe] at h
    generalize hp : Poly.trim (bivEvalY (n + 1 : Int) diff) = pt at h
    cases pt with
    | nil => simp at h
    | cons c cs =>
      cases hm : maxXBoundForYLe diff n with
      | none => simp [hm] at h
      | some b =>
        simp only [hm, Option.some.injEq] at h; subst h
        by_cases htop : y = n + 1
        · subst htop
          by_contra hgt
          have hne : Poly.trim (bivEvalY (n + 1 : Int) diff) ≠ [] := by rw [hp]; simp
          have htr := Poly.trim_isTrimmedNonEmpty _ hne; rw [hp] at htr
          have hnz := Poly.eval_ne_zero_above_bound (c :: cs) htr x (by omega)
          rw [← hp, Poly.eval_trim, eval_bivEvalY] at hnz
          exact hnz (by simpa using hz)
        · have := maxXBoundForYLe_sound diff n b hm x y (by omega) hz
          omega

private def checkRemDivX (diff : BivPoly) (s : Nat) : Option Nat :=
  match Poly.trim (bivEvalX (-(s : Int)) diff) with
  | [c] => if c != 0 then some (c.natAbs) else none
  | _ => none

private theorem checkRemDivX_sound (diff : BivPoly) (s B : Nat) (h : checkRemDivX diff s = some B)
    (x y : Nat) (hz : BivPoly.eval diff (x : Int) (y : Int) = 0) : x ≤ B := by
  unfold checkRemDivX at h
  generalize hp : Poly.trim (bivEvalX (-(s : Int)) diff) = pt at h
  cases pt with
  | nil => simp at h
  | cons c cs =>
    cases cs with
    | cons _ _ => simp at h
    | nil =>
      dsimp only at h
      split at h
      · rename_i hnz
        simp only [bne_iff_ne] at hnz
        simp only [Option.some.injEq] at h; subst h
        have hdvd := bivPoly_eval_sub_dvd_x diff (x : Int) (-(s : Int)) (y : Int)
        have hval : BivPoly.eval diff (-(s : Int)) (y : Int) = c := by
          rw [← eval_bivEvalX, ← Poly.eval_trim, hp]; simp [Poly.eval]
        rw [hz, hval] at hdvd
        have hdvd' : ((x + s : Nat) : Int) ∣ c := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨-k, ?_⟩
          have hxs : ((x + s : Nat) : Int) = (x : Int) - (-(s : Int)) := by omega
          rw [hxs, Int.mul_neg]; omega
        have hdvdNat : (x + s) ∣ c.natAbs := Int.natCast_dvd.mp hdvd'
        have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hnz
        have hle := Nat.le_of_dvd hpos hdvdNat
        omega
      · cases h

private def checkRemDivY (diff : BivPoly) (s : Nat) : Option Nat :=
  match Poly.trim (bivEvalY (-(s : Int)) diff) with
  | [c] =>
    if c != 0 && c.natAbs ≤ 16 then
      maxXBoundForYLe diff c.natAbs
    else none
  | _ => none

private theorem checkRemDivY_sound (diff : BivPoly) (s B : Nat) (h : checkRemDivY diff s = some B)
    (x y : Nat) (hz : BivPoly.eval diff (x : Int) (y : Int) = 0) : x ≤ B := by
  unfold checkRemDivY at h
  generalize hp : Poly.trim (bivEvalY (-(s : Int)) diff) = pt at h
  cases pt with
  | nil => simp at h
  | cons c cs =>
    cases cs with
    | cons _ _ => simp at h
    | nil =>
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
        have hdvd := bivPoly_eval_sub_dvd_y diff (x : Int) (y : Int) (-(s : Int))
        have hval : BivPoly.eval diff (x : Int) (-(s : Int)) = c := by
          rw [← eval_bivEvalY, ← Poly.eval_trim, hp]; simp [Poly.eval]
        rw [hz, hval] at hdvd
        have hdvd' : ((y + s : Nat) : Int) ∣ c := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨-k, ?_⟩
          have hys : ((y + s : Nat) : Int) = (y : Int) - (-(s : Int)) := by omega
          rw [hys, Int.mul_neg]; omega
        have hdvdNat : (y + s) ∣ c.natAbs := Int.natCast_dvd.mp hdvd'
        have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc.1
        have hle : y ≤ c.natAbs := by have := Nat.le_of_dvd hpos hdvdNat; omega
        exact maxXBoundForYLe_sound diff c.natAbs B h x y hle hz
      · cases h

private def verdictRemDivisibility : Formula 0 → Verdict
  | .ex (.eq a b) =>
    let diff := BivPoly.sub a.toBivPoly b.toBivPoly
    match findFirstOpt (checkRemDivX diff) [0, 1, 2, 3] with
    | some B => .allLe B
    | none =>
      match findFirstOpt (checkRemDivY diff) [0, 1, 2, 3] with
      | some B => .allLe B
      | none => .unknown
  | _ => .unknown

private theorem verdictRemDivisibility_sound (φ : Formula 0) :
    (verdictRemDivisibility φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | eq a b =>
      simp only [verdictRemDivisibility]
      set diff := BivPoly.sub a.toBivPoly b.toBivPoly
      cases h1 : findFirstOpt (checkRemDivX diff) [0, 1, 2, 3] with
      | some B =>
        simp only [Verdict.Holds, Verdict.HoldsP]
        obtain ⟨s, _, hs⟩ := findFirstOpt_sound _ _ h1
        intro x ⟨y, hy⟩
        have hz : BivPoly.eval diff (x : Int) (y : Int) = 0 := by
          simp only [Formula.eval] at hy
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
        exact checkRemDivX_sound diff s B hs x y hz
      | none =>
        dsimp only
        cases h2 : findFirstOpt (checkRemDivY diff) [0, 1, 2, 3] with
        | none => simp only [Verdict.Holds, Verdict.HoldsP]
        | some B =>
          simp only [Verdict.Holds, Verdict.HoldsP]
          obtain ⟨s, _, hs⟩ := findFirstOpt_sound _ _ h2
          intro x ⟨y, hy⟩
          have hz : BivPoly.eval diff (x : Int) (y : Int) = 0 := by
            simp only [Formula.eval] at hy
            rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
          exact checkRemDivY_sound diff s B hs x y hz
    | _ => trivial
  | _ => trivial

/-! ## 11. Trivariate Polynomial Identity (`triPolyIdentDecider`) -/

private abbrev TriPoly := List BivPoly

private def triEval : TriPoly → Int → Int → Int → Int
  | [], _, _, _ => 0
  | p :: ps, x, y1, y2 => BivPoly.eval p x y1 + y2 * triEval ps x y1 y2

private def triAdd : TriPoly → TriPoly → TriPoly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => BivPoly.add a b :: triAdd ps qs

private def triNeg : TriPoly → TriPoly
  | [] => []
  | p :: ps => BivPoly.neg p :: triNeg ps

private def triSub (p q : TriPoly) : TriPoly :=
  triAdd p (triNeg q)

private def triScaleBiv (c : BivPoly) : TriPoly → TriPoly
  | [] => []
  | p :: ps => BivPoly.mul c p :: triScaleBiv c ps

private def triMul : TriPoly → TriPoly → TriPoly
  | [], _ => []
  | a :: ps, q => triAdd (triScaleBiv a q) ([] :: triMul ps q)

private theorem triEval_add (p q : TriPoly) (x y1 y2 : Int) :
    triEval (triAdd p q) x y1 y2 = triEval p x y1 y2 + triEval q x y1 y2 := by
  induction p generalizing q with
  | nil => simp [triAdd, triEval]
  | cons a ps ih =>
    cases q with
    | nil => simp [triAdd, triEval]
    | cons b qs =>
      simp only [triAdd, triEval, BivPoly.eval_add, ih qs, Int.mul_add]; omega

private theorem triEval_neg (p : TriPoly) (x y1 y2 : Int) :
    triEval (triNeg p) x y1 y2 = -triEval p x y1 y2 := by
  induction p with
  | nil => simp [triNeg, triEval]
  | cons a ps ih =>
    simp only [triNeg, triEval, BivPoly.eval_neg, ih, Int.mul_neg]; omega

private theorem triEval_sub (p q : TriPoly) (x y1 y2 : Int) :
    triEval (triSub p q) x y1 y2 = triEval p x y1 y2 - triEval q x y1 y2 := by
  simp only [triSub, triEval_add, triEval_neg]; omega

private theorem triEval_scaleBiv (c : BivPoly) (p : TriPoly) (x y1 y2 : Int) :
    triEval (triScaleBiv c p) x y1 y2 = BivPoly.eval c x y1 * triEval p x y1 y2 := by
  induction p with
  | nil => simp [triScaleBiv, triEval]
  | cons a ps ih =>
    simp only [triScaleBiv, triEval, BivPoly.eval_mul, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm y2 (BivPoly.eval c x y1), Int.mul_assoc]

private theorem triEval_mul (p q : TriPoly) (x y1 y2 : Int) :
    triEval (triMul p q) x y1 y2 = triEval p x y1 y2 * triEval q x y1 y2 := by
  induction p with
  | nil => simp [triMul, triEval]
  | cons a ps ih =>
    simp only [triMul, triEval_add, triEval_scaleBiv, triEval, ih]
    rw [BivPoly.eval, Int.zero_add, Int.add_mul, Int.mul_assoc]

/-- Convert `Term 2` (`var 0 = y2, var 1 = y1, var 2 = x`) to a `TriPoly`. -/
private def termToTriPoly : Term 2 → TriPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [[1]]]         -- y2
  | .var ⟨1, _⟩ => [[[], [1]]]         -- y1
  | .var ⟨2, _⟩ => [[[0, 1]]]          -- x
  | .succ t => triAdd [[[1]]] (termToTriPoly t)
  | .add a b => triAdd (termToTriPoly a) (termToTriPoly b)
  | .mul a b => triMul (termToTriPoly a) (termToTriPoly b)

private theorem eval_termToTriPoly (t : Term 2) (x y1 y2 : Nat) :
    triEval (termToTriPoly t) (x : Int) (y1 : Int) (y2 : Int) =
      (t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => simp [termToTriPoly, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1, _ => simp [termToTriPoly, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 2, _ => simp [termToTriPoly, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToTriPoly, triEval_add, ih, Term.eval]
    simp [triEval, BivPoly.eval, Poly.eval]; omega
  | add a b iha ihb =>
    simp only [termToTriPoly, triEval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termToTriPoly, triEval_mul, iha, ihb, Term.eval, Int.natCast_mul]

private def allZeroBivPolys : TriPoly → Bool
  | [] => true
  | p :: ps => allZeroPolys p && allZeroBivPolys ps

private theorem allZeroBivPolys_sound (ps : TriPoly) (h : allZeroBivPolys ps = true) (x y1 y2 : Int) :
    triEval ps x y1 y2 = 0 := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    simp only [allZeroBivPolys, Bool.and_eq_true] at h
    simp [triEval, allZeroPolys_sound p h.1 x y1, ih h.2]

private def isTriPolyIdentEq (a b : Term 2) : Bool :=
  allZeroBivPolys (triSub (termToTriPoly a) (termToTriPoly b))

private theorem isTriPolyIdentEq_sound (a b : Term 2) (h : isTriPolyIdentEq a b = true) (x y1 y2 : Nat) :
    a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
    b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  have hz := allZeroBivPolys_sound _ h (x : Int) (y1 : Int) (y2 : Int)
  rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hz
  omega

private def triCandidateTerms : List (Term 2) :=
  let v0 : Term 2 := .var ⟨0, by omega⟩ -- y2
  let v1 : Term 2 := .var ⟨1, by omega⟩ -- y1
  let v2 : Term 2 := .var ⟨2, by omega⟩ -- x
  let one : Term 2 := .succ .zero
  let two : Term 2 := .succ one
  [ .zero, one, two,
    v0, v1, v2,
    .succ v0, .succ v1, .succ v2,
    .add v0 v1, .add v0 v2, .add v1 v2,
    .add v0 v0, .add v1 v1, .add v2 v2,
    .mul v0 v1, .mul v0 v2, .mul v1 v2,
    .mul v0 v0, .mul v1 v1, .mul v2 v2 ]

private def triPairCands : List (Term 2) :=
  let v0 : Term 2 := .var ⟨0, by omega⟩
  let v1 : Term 2 := .var ⟨1, by omega⟩
  let v2 : Term 2 := .var ⟨2, by omega⟩
  let one : Term 2 := .succ .zero
  [ .zero, one, .succ one, v0, v1, v2, .succ v0, .succ v1, .succ v2, .add v0 v1, .mul v0 v1 ]

private def hasTriPairIdent (a b : Term 4) : Bool :=
  triPairCands.any fun r4 =>
    let a1 := subst0T (lift0Term r4) a
    let b1 := subst0T (lift0Term r4) b
    triPairCands.any fun r3 => isTriPolyIdentEq (subst0T r3 a1) (subst0T r3 b1)

private theorem hasTriPairIdent_sound (a b : Term 4) (h : hasTriPairIdent a b = true) (x y1 y2 : Nat) :
    ∃ y3 y4, a.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
             b.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
  simp only [hasTriPairIdent, List.any_eq_true] at h
  obtain ⟨r4, _, r3, _, hid⟩ := h
  have heq := isTriPolyIdentEq_sound _ _ hid x y1 y2
  rw [eval_subst0T, eval_subst0T, eval_subst0T, eval_subst0T, eval_lift0Term] at heq
  exact ⟨r3.eval (extendEnv y2 (extendEnv y1 (fun _ => x))),
         r4.eval (extendEnv y2 (extendEnv y1 (fun _ => x))), heq⟩

private def verdictTriPolyIdent : Formula 0 → Verdict
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    if triCandidateTerms.any fun r => isTriPolyIdentEq (subst0T r a) (subst0T r b) then
      .unsat
    else
      let a1 := shiftFreeXTerm a
      let b1 := shiftFreeXTerm b
      if triCandidateTerms.any fun r => isTriPolyIdentEq (subst0T r a1) (subst0T r b1) then
        .allLe 0
      else .unknown
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) =>
    if hasTriPairIdent a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictTriPolyIdent_sound (φ : Formula 0) : (verdictTriPolyIdent φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictTriPolyIdent]
            split
            · rename_i hany
              simp only [List.any_eq_true] at hany
              obtain ⟨r, _, hr⟩ := hany
              intro x ⟨y1, y2, hne⟩
              have heq := isTriPolyIdentEq_sound _ _ hr x y1 y2
              rw [eval_subst0T, eval_subst0T] at heq
              exact hne ⟨r.eval (extendEnv y2 (extendEnv y1 (fun _ => x))), heq⟩
            · split
              · rename_i _ hany
                simp only [List.any_eq_true] at hany
                obtain ⟨r, _, hr⟩ := hany
                intro x ⟨y1, y2, hne⟩
                cases x with
                | zero => exact Nat.le_refl 0
                | succ m =>
                  exfalso
                  have heq := isTriPolyIdentEq_sound _ _ hr m y1 y2
                  rw [eval_subst0T, eval_subst0T, eval_shiftFreeXTerm, eval_shiftFreeXTerm,
                    shiftFreeXEnv_extend, shiftFreeXEnv_extend, shiftFreeXEnv_extend] at heq
                  have hfe : shiftFreeXEnv (fun _ : Fin 1 => m) = (fun _ : Fin 1 => m + 1) := by
                    funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
                  rw [hfe] at heq
                  exact hne ⟨r.eval (extendEnv y2 (extendEnv y1 (fun _ => m))), heq⟩
              · trivial
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictTriPolyIdent]
              split
              · rename_i h0
                intro x ⟨y1, y2, hne⟩
                exact hne (hasTriPairIdent_sound a b h0 x y1 y2)
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 12. Fixed-Outer-Var 2-Var BivPoly UNSAT Witness (`fixedXUnsat2Decider`) -/

/-- Convert `Term (d + 2)` into a `BivPoly` in `(var 1, var 0)` (`(y1, y2)`),
    evaluating all outer vars `i.val ≥ 2` using `env : Fin (d + 1) → Nat`. -/
private def termToBivPolyAt {d : Nat} (env : Fin (d + 1) → Nat) : Term (d + 2) → BivPoly
  | .zero => []
  | .var i =>
    match i with
    | ⟨0, _⟩ => [[], [1]] -- y2
    | ⟨1, _⟩ => [[0, 1]]  -- y1
    | ⟨j + 2, hj⟩ => [[(env ⟨j, by omega⟩ : Int)]]
  | .succ t => BivPoly.add [[1]] (termToBivPolyAt env t)
  | .add a b => BivPoly.add (termToBivPolyAt env a) (termToBivPolyAt env b)
  | .mul a b => BivPoly.mul (termToBivPolyAt env a) (termToBivPolyAt env b)

private theorem eval_termToBivPolyAt {d : Nat} (env : Fin (d + 1) → Nat) (t : Term (d + 2)) (y1 y2 : Nat) :
    BivPoly.eval (termToBivPolyAt env t) (y1 : Int) (y2 : Int) =
      (t.eval (extendEnv y2 (extendEnv y1 env)) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => simp [termToBivPolyAt, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1, _ => simp [termToBivPolyAt, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | j + 2, hj => simp [termToBivPolyAt, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToBivPolyAt, BivPoly.eval_add, ih, Term.eval]
    simp [BivPoly.eval, Poly.eval]; omega
  | add a b iha ihb =>
    simp only [termToBivPolyAt, BivPoly.eval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termToBivPolyAt, BivPoly.eval_mul, iha, ihb, Term.eval, Int.natCast_mul]

/-- Prove `∀ z : Nat, Poly.eval p z ≠ 0` using Cauchy root bound (`≤ 16`) + finite check. -/
private def polyNoNatRoot (p : Poly) : Bool :=
  let pt := Poly.trim p
  match pt with
  | [] => false
  | _ =>
    let B := Poly.bound pt
    B ≤ 16 && allLt (B + 1) (fun z => Poly.eval pt (z : Int) != 0)

private theorem polyNoNatRoot_sound (p : Poly) (h : polyNoNatRoot p = true) (z : Nat) :
    Poly.eval p (z : Int) ≠ 0 := by
  unfold polyNoNatRoot at h
  generalize hp : Poly.trim p = pt at h
  cases pt with
  | nil => simp at h
  | cons c cs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← Poly.eval_trim, hp]
    by_cases hle : z ≤ Poly.bound (c :: cs)
    · have hne := allLt_sound (Poly.bound (c :: cs) + 1) _ h.2 z (by omega)
      simp only [bne_iff_ne] at hne
      exact hne
    · have hne : Poly.trim p ≠ [] := by rw [hp]; simp
      have htr := Poly.trim_isTrimmedNonEmpty p hne; rw [hp] at htr
      exact Poly.eval_ne_zero_above_bound (c :: cs) htr z (by omega)

/-- Prove `∀ y1 y2 : Nat, BivPoly.eval diff y1 y2 ≠ 0` via:
    1) Remainder Theorem bound on `y1` (`y1 ≤ B1 ≤ 12`) + `polyNoNatRoot (bivEvalX y1 diff)`
    2) Remainder Theorem bound on `y2` (`y2 ≤ B2 ≤ 12`) + `polyNoNatRoot (bivEvalY y2 diff)`
    3) All-nonneg-coeffs + positive constant term (or negated). -/
private def bivPosConst : BivPoly → Bool
  | [] => false
  | p :: ps =>
    match p with
    | [] => false
    | c :: cs => decide (0 < c) && Poly.allNonNeg cs && ps.all Poly.allNonNeg

private theorem poly_eval_nonneg_of_allNonNeg (p : Poly) (h : Poly.allNonNeg p = true) (x : Nat) :
    0 ≤ Poly.eval p (x : Int) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons c cs ih =>
    simp only [Poly.allNonNeg, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcs := ih h.2
    have hmul : 0 ≤ (x : Int) * Poly.eval cs (x : Int) := Int.mul_nonneg (Int.natCast_nonneg x) hcs
    simp only [Poly.eval]; omega

private theorem biv_eval_nonneg_of_all (ps : BivPoly) (h : ps.all Poly.allNonNeg = true) (x y : Nat) :
    0 ≤ BivPoly.eval ps (x : Int) (y : Int) := by
  induction ps with
  | nil => simp [BivPoly.eval]
  | cons p qs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hp := poly_eval_nonneg_of_allNonNeg p h.1 x
    have hq := ih h.2
    have hmul : 0 ≤ (y : Int) * BivPoly.eval qs (x : Int) (y : Int) := Int.mul_nonneg (Int.natCast_nonneg y) hq
    simp only [BivPoly.eval]; omega

private theorem bivPosConst_sound (p : BivPoly) (h : bivPosConst p = true) (x y : Nat) :
    0 < BivPoly.eval p (x : Int) (y : Int) := by
  cases p with
  | nil => simp [bivPosConst] at h
  | cons p0 ps =>
    cases p0 with
    | nil => simp [bivPosConst] at h
    | cons c cs =>
      simp only [bivPosConst, Bool.and_eq_true, decide_eq_true_eq] at h
      have hcs := poly_eval_nonneg_of_allNonNeg cs h.1.2 x
      have hps := biv_eval_nonneg_of_all ps h.2 x y
      have hm1 : 0 ≤ (x : Int) * Poly.eval cs (x : Int) := Int.mul_nonneg (Int.natCast_nonneg x) hcs
      have hm2 : 0 ≤ (y : Int) * BivPoly.eval ps (x : Int) (y : Int) := Int.mul_nonneg (Int.natCast_nonneg y) hps
      simp only [BivPoly.eval, Poly.eval]; omega

private def checkRemDivYOnly (diff : BivPoly) (s : Nat) : Option Nat :=
  match Poly.trim (bivEvalY (-(s : Int)) diff) with
  | [c] => if c != 0 then some c.natAbs else none
  | _ => none

private theorem checkRemDivYOnly_sound (diff : BivPoly) (s B : Nat)
    (h : checkRemDivYOnly diff s = some B) (x y : Nat)
    (hz : BivPoly.eval diff (x : Int) (y : Int) = 0) : y ≤ B := by
  unfold checkRemDivYOnly at h
  generalize hp : Poly.trim (bivEvalY (-(s : Int)) diff) = pt at h
  cases pt with
  | nil => simp at h
  | cons c cs =>
    cases cs with
    | cons _ _ => simp at h
    | nil =>
      dsimp only at h
      split at h
      · rename_i hnz
        simp only [bne_iff_ne] at hnz
        simp only [Option.some.injEq] at h; subst h
        have hdvd := bivPoly_eval_sub_dvd_y diff (x : Int) (y : Int) (-(s : Int))
        have hval : BivPoly.eval diff (x : Int) (-(s : Int)) = c := by
          rw [← eval_bivEvalY, ← Poly.eval_trim, hp]; simp [Poly.eval]
        rw [hz, hval] at hdvd
        have hdvd' : ((y + s : Nat) : Int) ∣ c := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨-k, ?_⟩
          have hys : ((y + s : Nat) : Int) = (y : Int) - (-(s : Int)) := by omega
          rw [hys, Int.mul_neg]; omega
        have hdvdNat : (y + s) ∣ c.natAbs := Int.natCast_dvd.mp hdvd'
        have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hnz
        have hle := Nat.le_of_dvd hpos hdvdNat
        omega
      · cases h

/-- If `p` is a `BivPoly` whose non-constant coefficients are all `≥ 0`, constant term is `-C`
    with `0 ≤ C ≤ 12`, and `p` has a positive pure-`x` term (deg ≥ 1) and a positive pure-`y` term (deg ≥ 1),
    then `p(x, y) = 0 → x ≤ C ∧ y ≤ C`. -/
private def polyHasPosNonConst : Poly → Bool
  | [] => false
  | _ :: cs => cs.any (fun c => decide (0 < c))

private theorem poly_ge_x_of_hasPosNonConst (p : Poly) (hnn : Poly.allNonNeg p = true)
    (hpos : polyHasPosNonConst p = true) (x : Nat) :
    (x : Int) ≤ Poly.eval p (x : Int) - (p.headD 0) := by
  cases p with
  | nil => simp [polyHasPosNonConst] at hpos
  | cons c cs =>
    simp only [List.headD, Poly.eval]
    simp only [Poly.allNonNeg, Bool.and_eq_true] at hnn
    simp only [polyHasPosNonConst] at hpos
    have hcs : ∀ (q : Poly), Poly.allNonNeg q = true → q.any (fun d => decide (0 < d)) = true →
        ∀ (z : Nat), z > 0 → (1 : Int) ≤ Poly.eval q (z : Int) := by
      intro q hq hqa z hz
      induction q with
      | nil => simp at hqa
      | cons d ds ih =>
        simp only [Poly.allNonNeg, Bool.and_eq_true, decide_eq_true_eq] at hq
        simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hqa
        rcases hqa with hd | hds
        · have hnn2 := poly_eval_nonneg_of_allNonNeg ds hq.2 z
          have hm : 0 ≤ (z : Int) * Poly.eval ds (z : Int) := Int.mul_nonneg (Int.natCast_nonneg z) hnn2
          simp only [Poly.eval]; omega
        · have h1 := ih hq.2 hds
          have hm : (z : Int) ≤ (z : Int) * Poly.eval ds (z : Int) := by
            calc (z : Int) = (z : Int) * 1 := (Int.mul_one _).symm
              _ ≤ (z : Int) * Poly.eval ds (z : Int) := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg z)
          simp only [Poly.eval]; omega
    cases x with
    | zero => simp
    | succ m =>
      have h1 := hcs cs hnn.2 hpos (m + 1) (by omega)
      have hm : ((m + 1 : Nat) : Int) ≤ ((m + 1 : Nat) : Int) * Poly.eval cs ((m + 1 : Nat) : Int) := by
        calc ((m + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) * 1 := (Int.mul_one _).symm
          _ ≤ ((m + 1 : Nat) : Int) * Poly.eval cs ((m + 1 : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)
      omega

private def bivHasPosPureY : BivPoly → Bool
  | [] => false
  | _ :: ps => ps.any (fun p => match p with | c :: _ => decide (0 < c) | [] => false)

private theorem biv_ge_y_of_hasPosPureY (p : BivPoly)
    (hnn : p.tail.all Poly.allNonNeg = true) (hpos : bivHasPosPureY p = true) (x y : Nat) :
    (y : Int) ≤ BivPoly.eval p (x : Int) (y : Int) - Poly.eval (p.headD []) (x : Int) := by
  cases p with
  | nil => simp [bivHasPosPureY] at hpos
  | cons p0 ps =>
    simp only [List.headD, BivPoly.eval]
    simp only [List.tail_cons] at hnn
    simp only [bivHasPosPureY] at hpos
    have hps : ∀ (qs : BivPoly), qs.all Poly.allNonNeg = true →
        qs.any (fun p => match p with | c :: _ => decide (0 < c) | [] => false) = true →
        ∀ (z : Nat), z > 0 → (1 : Int) ≤ BivPoly.eval qs (x : Int) (z : Int) := by
      intro qs hq hqa z hz
      induction qs with
      | nil => simp at hqa
      | cons q rs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hq
        simp only [List.any_cons, Bool.or_eq_true] at hqa
        rcases hqa with hq1 | hrs
        · cases q with
          | nil => simp at hq1
          | cons d ds =>
            simp only [decide_eq_true_eq] at hq1
            simp only [Poly.allNonNeg, Bool.and_eq_true] at hq
            have hds := poly_eval_nonneg_of_allNonNeg ds hq.1.2 x
            have hrs_nn := biv_eval_nonneg_of_all rs hq.2 x z
            have hm1 : 0 ≤ (x : Int) * Poly.eval ds (x : Int) := Int.mul_nonneg (Int.natCast_nonneg x) hds
            have hm2 : 0 ≤ (z : Int) * BivPoly.eval rs (x : Int) (z : Int) := Int.mul_nonneg (Int.natCast_nonneg z) hrs_nn
            simp only [BivPoly.eval, Poly.eval]; omega
        · have h1 := ih hq.2 hrs
          have hq_nn := poly_eval_nonneg_of_allNonNeg q hq.1 x
          have hm : (z : Int) ≤ (z : Int) * BivPoly.eval rs (x : Int) (z : Int) := by
            calc (z : Int) = (z : Int) * 1 := (Int.mul_one _).symm
              _ ≤ (z : Int) * BivPoly.eval rs (x : Int) (z : Int) := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg z)
          simp only [BivPoly.eval]; omega
    cases y with
    | zero => simp
    | succ m =>
      have h1 := hps ps hnn hpos (m + 1) (by omega)
      have hm : ((m + 1 : Nat) : Int) ≤ ((m + 1 : Nat) : Int) * BivPoly.eval ps (x : Int) ((m + 1 : Nat) : Int) := by
        calc ((m + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) * 1 := (Int.mul_one _).symm
          _ ≤ ((m + 1 : Nat) : Int) * BivPoly.eval ps (x : Int) ((m + 1 : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)
      omega

private def bivMonotoneNoSol (p : BivPoly) : Bool :=
  match p with
  | (c :: cs) :: ps =>
    if c ≤ 0 && c.natAbs ≤ 12 && Poly.allNonNeg cs && ps.all Poly.allNonNeg &&
       polyHasPosNonConst (0 :: cs) && bivHasPosPureY ((0 :: cs) :: ps) then
      let B := c.natAbs
      allLt (B + 1) (fun y1 => allLt (B + 1) (fun y2 => BivPoly.eval ((c :: cs) :: ps) (y1 : Int) (y2 : Int) != 0))
    else false
  | _ => false

private theorem bivMonotoneNoSol_sound (p : BivPoly) (h : bivMonotoneNoSol p = true) (y1 y2 : Nat) :
    BivPoly.eval p (y1 : Int) (y2 : Int) ≠ 0 := by
  cases p with
  | nil => simp [bivMonotoneNoSol] at h
  | cons p0 ps =>
    cases p0 with
    | nil => simp [bivMonotoneNoSol] at h
    | cons c cs =>
      simp only [bivMonotoneNoSol] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hc0, _⟩, hcs_nn⟩, hps_nn⟩, hpx⟩, hpy⟩
        intro hz
        have hps_ge := biv_eval_nonneg_of_all ps hps_nn y1 y2
        have hm_ps : 0 ≤ (y2 : Int) * BivPoly.eval ps (y1 : Int) (y2 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg y2) hps_ge
        have hcs_ge := poly_eval_nonneg_of_allNonNeg cs hcs_nn y1
        have hm_cs : 0 ≤ (y1 : Int) * Poly.eval cs (y1 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg y1) hcs_ge
        have hy1_le : y1 ≤ c.natAbs := by
          have hgx := poly_ge_x_of_hasPosNonConst (0 :: cs)
            (by simp [Poly.allNonNeg, hcs_nn]) hpx y1
          simp only [List.headD, Poly.eval, Int.zero_add, Int.sub_zero] at hgx
          simp only [BivPoly.eval, Poly.eval] at hz
          omega
        have hy2_le : y2 ≤ c.natAbs := by
          have hgy := biv_ge_y_of_hasPosPureY ((0 :: cs) :: ps)
            (by simp [hps_nn]) hpy y1 y2
          simp only [List.headD, BivPoly.eval, Poly.eval, Int.zero_add] at hgy
          simp only [BivPoly.eval, Poly.eval] at hz
          omega
        have h1 := allLt_sound (c.natAbs + 1) _ h y1 (by omega)
        have h2 := allLt_sound (c.natAbs + 1) _ h1 y2 (by omega)
        simp only [bne_iff_ne] at h2
        exact h2 hz
      · cases h

private def bivNoNatSol (diff : BivPoly) : Bool :=
  bivPosConst diff || bivPosConst (BivPoly.neg diff) ||
  bivMonotoneNoSol diff || bivMonotoneNoSol (BivPoly.neg diff) ||
  ([0, 1, 2, 3].any fun s =>
    match checkRemDivX diff s with
    | some B1 => B1 ≤ 12 && allLt (B1 + 1) (fun y1 => polyNoNatRoot (bivEvalX (y1 : Int) diff))
    | none => false) ||
  ([0, 1, 2, 3].any fun s =>
    match checkRemDivYOnly diff s with
    | some B2 => B2 ≤ 12 && allLt (B2 + 1) (fun y2 => polyNoNatRoot (bivEvalY (y2 : Int) diff))
    | none => false)

private theorem bivNoNatSol_sound (diff : BivPoly) (h : bivNoNatSol diff = true) (y1 y2 : Nat) :
    BivPoly.eval diff (y1 : Int) (y2 : Int) ≠ 0 := by
  unfold bivNoNatSol at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((h1 | h2) | hm1) | hm2) | h3) | h4
  · have := bivPosConst_sound diff h1 y1 y2; omega
  · have := bivPosConst_sound (BivPoly.neg diff) h2 y1 y2
    rw [BivPoly.eval_neg] at this; omega
  · exact bivMonotoneNoSol_sound diff hm1 y1 y2
  · have := bivMonotoneNoSol_sound (BivPoly.neg diff) hm2 y1 y2
    rw [BivPoly.eval_neg] at this; omega
  · simp only [List.any_eq_true] at h3
    obtain ⟨s, _, hs⟩ := h3
    cases hrx : checkRemDivX diff s with
    | none => simp [hrx] at hs
    | some B1 =>
      simp only [hrx, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro hz
      have hle := checkRemDivX_sound diff s B1 hrx y1 y2 hz
      have hnr := allLt_sound (B1 + 1) _ hs.2 y1 (by omega)
      have hne := polyNoNatRoot_sound (bivEvalX (y1 : Int) diff) hnr y2
      rw [eval_bivEvalX] at hne
      exact hne hz
  · simp only [List.any_eq_true] at h4
    obtain ⟨s, _, hs⟩ := h4
    cases hry : checkRemDivYOnly diff s with
    | none => simp [hry] at hs
    | some B2 =>
      simp only [hry, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro hz
      have hle := checkRemDivYOnly_sound diff s B2 hry y1 y2 hz
      have hnr := allLt_sound (B2 + 1) _ hs.2 y2 (by omega)
      have hne := polyNoNatRoot_sound (bivEvalY (y2 : Int) diff) hnr y1
      rw [eval_bivEvalY] at hne
      exact hne hz

private def noSolBivAt {d : Nat} (env : Fin (d + 1) → Nat) (a b : Term (d + 2)) : Bool :=
  bivNoNatSol (BivPoly.sub (termToBivPolyAt env a) (termToBivPolyAt env b))

private theorem noSolBivAt_sound {d : Nat} (env : Fin (d + 1) → Nat) (a b : Term (d + 2))
    (h : noSolBivAt env a b = true) :
    ¬ ∃ y1 y2, a.eval (extendEnv y2 (extendEnv y1 env)) = b.eval (extendEnv y2 (extendEnv y1 env)) := by
  rintro ⟨y1, y2, heq⟩
  have hne := bivNoNatSol_sound _ h y1 y2
  rw [BivPoly.eval_sub, eval_termToBivPolyAt, eval_termToBivPolyAt] at hne
  exact hne (by omega)

private def verdictFixedXUnsat2 : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    match findNatOpt 7 (fun x => noSolBivAt (fun _ => x) a b) with
    | some x => .witness x
    | none => .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    match findNatOpt 5 (fun x =>
      (findNatOpt 5 (fun y1 => noSolBivAt (extendEnv y1 (fun _ => x)) a b)).isSome) with
    | some x => .witness x
    | none => .unknown
  | _ => .unknown

private theorem verdictFixedXUnsat2_sound (φ : Formula 0) : (verdictFixedXUnsat2 φ).Holds φ := by
  cases φ with
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictFixedXUnsat2]
          cases hf : findNatOpt 7 _ with
          | none => trivial
          | some x => exact noSolBivAt_sound (fun _ => x) a b (findNatOpt_sound _ _ hf)
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictFixedXUnsat2]
            cases hf : findNatOpt 5 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              simp only [Option.isSome_iff_exists] at hx
              obtain ⟨y1, hy1⟩ := hx
              exact ⟨y1, noSolBivAt_sound (extendEnv y1 (fun _ => x)) a b (findNatOpt_sound _ _ hy1)⟩
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 13. Conjunction BivPoly Resultant Elimination (`bivEqPairElimDecider`) & Fixed-`x` Alternating Witness (`altFixedXWitnessDecider`) -/

/-- Substitute `c1 * y = -c0` into `p(x, y)` after multiplying by `c1^(p.length)`:
    returns `R(x)` such that `c0(x) + c1(x) * y = 0 ∧ p(x, y) = 0 → R(x) = 0`. -/
private def elimLinearY (c0 c1 : Poly) : BivPoly → Poly
  | [] => []
  | [a0] => a0
  | a0 :: rest =>
    -- a0 + y * rest; multiply by c1^rest.length:
    -- c1^rest.length * a0 + (c1 * y) * (c1^(rest.length - 1) * rest)
    -- Simply: c1 * (elimLinearY rest) is degree-1 smaller; let's compute via Horner!
    Poly.add (Poly.mul (Poly.scale 1 a0) (c1)) (Poly.mul (Poly.neg c0) (elimLinearY c0 c1 rest))

-- Actually, exact Horner power tracking: returns `(R, pow)` where `R(x) = c1(x)^pow * p(x, y)` whenever `c0 + c1*y = 0`.
private def elimLinAux (c0 c1 : Poly) : BivPoly → Poly × Poly
  | [] => ([], [1])
  | a0 :: rest =>
    let (rRest, c1Pow) := elimLinAux c0 c1 rest
    -- rRest = c1Pow * rest(x, y), so c1 * (c1Pow * (a0 + y * rest)) = (c1 * c1Pow) * a0 + (c1 * y) * rRest
    (Poly.add (Poly.mul (Poly.mul c1 c1Pow) a0) (Poly.mul (Poly.neg c0) rRest), Poly.mul c1 c1Pow)

private theorem elimLinAux_sound (c0 c1 : Poly) (p : BivPoly) (x y : Int)
    (hlin : Poly.eval c0 x + y * Poly.eval c1 x = 0) :
    Poly.eval (elimLinAux c0 c1 p).1 x =
      Poly.eval (elimLinAux c0 c1 p).2 x * BivPoly.eval p x y := by
  induction p with
  | nil => simp [elimLinAux, Poly.eval, BivPoly.eval]
  | cons a0 rest ih =>
    simp only [elimLinAux, Poly.eval_add, Poly.eval_mul, Poly.eval_neg, BivPoly.eval]
    rw [ih]
    have hcy : -Poly.eval c0 x = y * Poly.eval c1 x := by omega
    rw [hcy]
    set A := Poly.eval a0 x
    set C1 := Poly.eval c1 x
    set P := Poly.eval (elimLinAux c0 c1 rest).2 x
    set R := BivPoly.eval rest x y
    rw [Int.mul_add]
    have h1 : y * C1 * (P * R) = C1 * P * (y * R) := by
      rw [Int.mul_comm y C1, Int.mul_assoc C1 y (P * R),
        ← Int.mul_assoc y P R, Int.mul_comm y P, Int.mul_assoc P y R, ← Int.mul_assoc]
    rw [h1]

private def extractLinBiv (d : BivPoly) : Option (Poly × Poly) :=
  match d with
  | [c0, c1] => some (c0, c1)
  | c0 :: c1 :: rest => if allZeroPolys rest then some (c0, c1) else none
  | _ => none

private theorem extractLinBiv_sound (d : BivPoly) (c0 c1 : Poly)
    (h : extractLinBiv d = some (c0, c1)) (x y : Int) :
    BivPoly.eval d x y = Poly.eval c0 x + y * Poly.eval c1 x := by
  unfold extractLinBiv at h
  cases d with
  | nil => simp at h
  | cons a0 rest0 =>
    cases rest0 with
    | nil => simp at h
    | cons a1 rest =>
      cases rest with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [BivPoly.eval]
      | cons a2 rest2 =>
        dsimp only at h
        split at h
        · rename_i hz
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hzr := allZeroPolys_sound (a2 :: rest2) hz x y
          change Poly.eval a0 x + y * (Poly.eval a1 x + y * BivPoly.eval (a2 :: rest2) x y) = _
          rw [hzr, Int.mul_zero, Int.add_zero]
        · cases h

/-- Given two `BivPoly`s `d1, d2` in `(x, y)`, eliminate `y` to get a univariate `Poly` in `x`
    that vanishes whenever `d1(x, y) = 0 ∧ d2(x, y) = 0`. Handles linear + general, or two quadratics! -/
private def elimPairBiv (d1 d2 : BivPoly) : Option Poly :=
  match extractLinBiv d2 with
  | some (c0, c1) => some (elimLinAux c0 c1 d1).1
  | none =>
    match extractLinBiv d1 with
    | some (c0, c1) => some (elimLinAux c0 c1 d2).1
    | none =>
      -- Both degree 2 in y: cancel y^2 via `c2_2 * d1 - c2_1 * d2`!
      match d1, d2 with
      | _ :: _ :: c2_1 :: r1, _ :: _ :: c2_2 :: r2 =>
        if allZeroPolys r1 && allZeroPolys r2 then
          let lin := BivPoly.sub (BivPoly.scalePoly c2_2 d1) (BivPoly.scalePoly c2_1 d2)
          match extractLinBiv lin with
          | some (c0, c1) => some (elimLinAux c0 c1 d1).1
          | none => none
        else none
      | _, _ => none

private theorem elimPairBiv_sound (d1 d2 : BivPoly) (R : Poly)
    (h : elimPairBiv d1 d2 = some R) (x y : Int)
    (h1 : BivPoly.eval d1 x y = 0) (h2 : BivPoly.eval d2 x y = 0) :
    Poly.eval R x = 0 := by
  unfold elimPairBiv at h
  cases hl2 : extractLinBiv d2 with
  | some p =>
    rcases p with ⟨c0, c1⟩
    simp only [hl2, Option.some.injEq] at h; subst h
    have hlin := extractLinBiv_sound d2 c0 c1 hl2 x y
    rw [elimLinAux_sound c0 c1 d1 x y (by omega), h1, Int.mul_zero]
  | none =>
    simp only [hl2] at h
    cases hl1 : extractLinBiv d1 with
    | some p =>
      rcases p with ⟨c0, c1⟩
      simp only [hl1, Option.some.injEq] at h; subst h
      have hlin := extractLinBiv_sound d1 c0 c1 hl1 x y
      rw [elimLinAux_sound c0 c1 d2 x y (by omega), h2, Int.mul_zero]
    | none =>
      simp only [hl1] at h
      cases d1 with
      | nil => simp at h
      | cons a0 r10 =>
        cases r10 with
        | nil => simp at h
        | cons a1 r11 =>
          cases r11 with
          | nil => simp at h
          | cons c2_1 r1 =>
            cases d2 with
            | nil => simp at h
            | cons b0 r20 =>
              cases r20 with
              | nil => simp at h
              | cons b1 r21 =>
                cases r21 with
                | nil => simp at h
                | cons c2_2 r2 =>
                  dsimp only at h
                  split at h
                  · cases hl3 : extractLinBiv (BivPoly.sub (BivPoly.scalePoly c2_2 (a0 :: a1 :: c2_1 :: r1))
                        (BivPoly.scalePoly c2_1 (b0 :: b1 :: c2_2 :: r2))) with
                    | none => simp [hl3] at h
                    | some p =>
                      rcases p with ⟨c0, c1⟩
                      simp only [hl3, Option.some.injEq] at h; subst h
                      have hlin := extractLinBiv_sound _ c0 c1 hl3 x y
                      rw [BivPoly.eval_sub, BivPoly.eval_scalePoly, BivPoly.eval_scalePoly, h1, h2] at hlin
                      rw [elimLinAux_sound c0 c1 (a0 :: a1 :: c2_1 :: r1) x y (by simp at hlin; omega), h1, Int.mul_zero]
                  · cases h

private def verdictBivEqPairElim : Formula 0 → Verdict
  | .ex (.and (.eq a1 b1) (.eq a2 b2)) =>
    let d1 := BivPoly.sub a1.toBivPoly b1.toBivPoly
    let d2 := BivPoly.sub a2.toBivPoly b2.toBivPoly
    match elimPairBiv d1 d2 with
    | some R =>
      let Rt := Poly.trim R
      match Rt with
      | [] => .unknown
      | _ => .allLe (Poly.bound Rt)
    | none => .unknown
  | _ => .unknown

private theorem verdictBivEqPairElim_sound (φ : Formula 0) : (verdictBivEqPairElim φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | and c1 c2 =>
      cases c1 with
      | eq a1 b1 =>
        cases c2 with
        | eq a2 b2 =>
          simp only [verdictBivEqPairElim]
          set d1 := BivPoly.sub a1.toBivPoly b1.toBivPoly
          set d2 := BivPoly.sub a2.toBivPoly b2.toBivPoly
          cases he : elimPairBiv d1 d2 with
          | none => simp only [Verdict.Holds, Verdict.HoldsP]
          | some R =>
            dsimp only
            generalize hRt : Poly.trim R = Rt
            cases Rt with
            | nil => simp only [Verdict.Holds, Verdict.HoldsP]
            | cons c cs =>
              simp only [Verdict.Holds, Verdict.HoldsP]
              intro x ⟨y, h1, h2⟩
              by_contra hgt
              have hne : Poly.trim R ≠ [] := by rw [hRt]; simp
              have htr := Poly.trim_isTrimmedNonEmpty R hne; rw [hRt] at htr
              have hnz := Poly.eval_ne_zero_above_bound (c :: cs) htr x (by omega)
              rw [← hRt, Poly.eval_trim] at hnz
              have hd1 : BivPoly.eval d1 (x : Int) (y : Int) = 0 := by
                simp only [Formula.eval] at h1
                rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
              have hd2 : BivPoly.eval d2 (x : Int) (y : Int) = 0 := by
                simp only [Formula.eval] at h2
                rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
              exact hnz (elimPairBiv_sound d1 d2 R he (x : Int) (y : Int) hd1 hd2)
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-- Candidate `Term 0` functions of `y2` (for `∃y1. ∀y2. ∃y3. a ≠ b` and `∃y1. ∀y2. ∃y3. a = b` at fixed `x, y1`). -/
private def y2Cands : List (Term 0) :=
  let v : Term 0 := .var ⟨0, by omega⟩
  let one : Term 0 := .succ .zero
  [ .zero, one, .succ one, v, .succ v, .add v v, .succ (.add v v), .mul v v, .succ (.mul v v) ]

/-- Substitute `y3 := r(y2)` into `t : Term 3` at fixed outer `(x, y1)`, yielding a `Poly` in `y2`. -/
private def substY3ToPoly (x y1 : Nat) (r : Term 0) (t : Term 3) : Poly :=
  termToPolyVar0 (extendEnv y1 (fun _ => x)) (subst0T (lift0Term (lift0Term r)) t)

-- Simpler: evaluate `t : Term (d + 2)` at fixed outer `env`, with `var 1 = y`, `var 0 = r(y)` directly as a `Poly` in `y`!
private def termToPolySubst0 {d : Nat} (env : Fin (d + 1) → Nat) (pr : Poly) : Term (d + 2) → Poly
  | .zero => []
  | .var i =>
    match i with
    | ⟨0, _⟩ => pr
    | ⟨1, _⟩ => [0, 1]
    | ⟨j + 2, hj⟩ => [(env ⟨j, by omega⟩ : Int)]
  | .succ t => Poly.add (termToPolySubst0 env pr t) [1]
  | .add a b => Poly.add (termToPolySubst0 env pr a) (termToPolySubst0 env pr b)
  | .mul a b => Poly.mul (termToPolySubst0 env pr a) (termToPolySubst0 env pr b)

private theorem eval_termToPolySubst0 {d : Nat} (env : Fin (d + 1) → Nat) (r : Term 0) (pr : Poly)
    (hpr : ∀ y : Nat, Poly.eval pr (y : Int) = (r.eval (fun _ => y) : Int))
    (t : Term (d + 2)) (y : Nat) :
    Poly.eval (termToPolySubst0 env pr t) (y : Int) =
      (t.eval (extendEnv (r.eval (fun _ => y)) (extendEnv y env)) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => simp [termToPolySubst0, Term.eval, extendEnv, hpr y]
    | 1, _ => simp [termToPolySubst0, Poly.eval, Term.eval, extendEnv]
    | j + 2, hj => simp [termToPolySubst0, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToPolySubst0, Poly.eval_add, ih, Term.eval, Poly.eval, Int.mul_zero, Int.add_zero]; omega
  | add a b iha ihb =>
    simp only [termToPolySubst0, Poly.eval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termToPolySubst0, Poly.eval_mul, iha, ihb, Term.eval, Int.natCast_mul]

private def polyCands0 : List (Term 0) := y2Cands

private def provesForallExistsNeq {d : Nat} (env : Fin (d + 1) → Nat) (a b : Term (d + 2)) : Bool :=
  polyCands0.any fun r =>
    match polyOfTerm r with
    | some pr =>
      polyNoNatRoot (Poly.sub (termToPolySubst0 env pr a) (termToPolySubst0 env pr b))
    | none => false

private theorem provesForallExistsNeq_sound {d : Nat} (env : Fin (d + 1) → Nat) (a b : Term (d + 2))
    (h : provesForallExistsNeq env a b = true) :
    ∀ y1, ∃ y2, a.eval (extendEnv y2 (extendEnv y1 env)) ≠ b.eval (extendEnv y2 (extendEnv y1 env)) := by
  simp only [provesForallExistsNeq, List.any_eq_true] at h
  obtain ⟨r, _, hr⟩ := h
  cases hp : polyOfTerm r with
  | none => simp [hp] at hr
  | some pr =>
    simp only [hp] at hr
    intro y1
    refine ⟨r.eval (fun _ => y1), ?_⟩
    have hpr : ∀ y : Nat, Poly.eval pr (y : Int) = (r.eval (fun _ => y) : Int) :=
      fun y => polyOfTerm_eval r pr y (fun _ => y) rfl hp
    have hne := polyNoNatRoot_sound _ hr y1
    rw [Poly.eval_sub, eval_termToPolySubst0 env r pr hpr a y1,
      eval_termToPolySubst0 env r pr hpr b y1] at hne
    omega

private def provesForallExistsEq {d : Nat} (env : Fin (d + 1) → Nat) (a b : Term (d + 2)) : Bool :=
  polyCands0.any fun r =>
    match polyOfTerm r with
    | some pr =>
      (Poly.trim (Poly.sub (termToPolySubst0 env pr a) (termToPolySubst0 env pr b))).isEmpty
    | none => false

private theorem provesForallExistsEq_sound {d : Nat} (env : Fin (d + 1) → Nat) (a b : Term (d + 2))
    (h : provesForallExistsEq env a b = true) :
    ∀ y1, ∃ y2, a.eval (extendEnv y2 (extendEnv y1 env)) = b.eval (extendEnv y2 (extendEnv y1 env)) := by
  simp only [provesForallExistsEq, List.any_eq_true] at h
  obtain ⟨r, _, hr⟩ := h
  cases hp : polyOfTerm r with
  | none => simp [hp] at hr
  | some pr =>
    simp only [hp, List.isEmpty_iff] at hr
    intro y1
    refine ⟨r.eval (fun _ => y1), ?_⟩
    have hpr : ∀ y : Nat, Poly.eval pr (y : Int) = (r.eval (fun _ => y) : Int) :=
      fun y => polyOfTerm_eval r pr y (fun _ => y) rfl hp
    have hz : Poly.eval (Poly.trim (Poly.sub (termToPolySubst0 env pr a) (termToPolySubst0 env pr b))) (y1 : Int) = 0 := by
      rw [hr]; rfl
    rw [Poly.eval_trim, Poly.eval_sub, eval_termToPolySubst0 env r pr hpr a y1,
      eval_termToPolySubst0 env r pr hpr b y1] at hz
    omega

private def verdictAltFixedXWitness : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.not (.eq a b)))))) =>
    match findNatOpt 4 (fun x =>
      (findNatOpt 4 (fun y1 => provesForallExistsNeq (extendEnv y1 (fun _ => x)) a b)).isSome) with
    | some x => .witness x
    | none => .unknown
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    match findNatOpt 4 (fun x =>
      (findNatOpt 4 (fun y1 => provesForallExistsEq (extendEnv y1 (fun _ => x)) a b)).isSome) with
    | some x => .witness x
    | none => .unknown
  | .not (.ex (.not (.ex (.eq a b)))) =>
    match findNatOpt 5 (fun x => provesForallExistsEq (fun _ => x) a b) with
    | some x => .witness x
    | none => .unknown
  | .not (.ex (.not (.ex (.not (.eq a b))))) =>
    match findNatOpt 5 (fun x => provesForallExistsNeq (fun _ => x) a b) with
    | some x => .witness x
    | none => .unknown
  | _ => .unknown

private theorem verdictAltFixedXWitness_sound (φ : Formula 0) :
    (verdictAltFixedXWitness φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | not i =>
          cases i with
          | ex j =>
            cases j with
            | not k =>
              cases k with
              | eq a b =>
                simp only [verdictAltFixedXWitness]
                cases hf : findNatOpt 4 _ with
                | none => trivial
                | some x =>
                  have hx := findNatOpt_sound _ _ hf
                  simp only [Option.isSome_iff_exists] at hx
                  obtain ⟨y1, hy1⟩ := hx
                  have hp := provesForallExistsNeq_sound (extendEnv y1 (fun _ => x)) a b (findNatOpt_sound _ _ hy1)
                  exact ⟨y1, fun ⟨y2, hne⟩ => by obtain ⟨y3, h3⟩ := hp y2; exact hne ⟨y3, h3⟩⟩
              | _ => trivial
            | eq a b =>
              simp only [verdictAltFixedXWitness]
              cases hf : findNatOpt 4 _ with
              | none => trivial
              | some x =>
                have hx := findNatOpt_sound _ _ hf
                simp only [Option.isSome_iff_exists] at hx
                obtain ⟨y1, hy1⟩ := hx
                have hp := provesForallExistsEq_sound (extendEnv y1 (fun _ => x)) a b (findNatOpt_sound _ _ hy1)
                exact ⟨y1, fun ⟨y2, hne⟩ => by obtain ⟨y3, h3⟩ := hp y2; exact hne ⟨y3, h3⟩⟩
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictAltFixedXWitness]
            cases hf : findNatOpt 5 _ with
            | none => trivial
            | some x =>
              have hp := provesForallExistsEq_sound (fun _ => x) a b (findNatOpt_sound _ _ hf)
              exact fun ⟨y1, hne⟩ => by obtain ⟨y2, h2⟩ := hp y1; exact hne ⟨y2, h2⟩
          | not j =>
            cases j with
            | eq a b =>
              simp only [verdictAltFixedXWitness]
              cases hf : findNatOpt 5 _ with
              | none => trivial
              | some x =>
                have hp := provesForallExistsNeq_sound (fun _ => x) a b (findNatOpt_sound _ _ hf)
                exact fun ⟨y1, hne⟩ => by obtain ⟨y2, h2⟩ := hp y1; exact hne ⟨y2, h2⟩
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-- Replace `var k` with `S(var k)` in a term. -/
private def shiftVarAtTerm {d : Nat} (k : Nat) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == k then .succ (.var i) else .var i
  | .succ t => .succ (shiftVarAtTerm k t)
  | .add a b => .add (shiftVarAtTerm k a) (shiftVarAtTerm k b)
  | .mul a b => .mul (shiftVarAtTerm k a) (shiftVarAtTerm k b)

private def shiftVarAtEnv {d : Nat} (k : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == k then env i + 1 else env i

private theorem eval_shiftVarAtTerm {d : Nat} (k : Nat) (t : Term d) (env : Fin (d + 1) → Nat) :
    (shiftVarAtTerm k t).eval env = t.eval (shiftVarAtEnv k env) := by
  induction t with
  | zero => rfl
  | var i => by_cases h : (i.val == k) = true <;> simp [shiftVarAtTerm, shiftVarAtEnv, Term.eval, h]
  | succ t ih => simp [shiftVarAtTerm, Term.eval, ih]
  | add a b iha ihb => simp [shiftVarAtTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [shiftVarAtTerm, Term.eval, iha, ihb]

private theorem shiftVarAtEnv_succ_extend {d : Nat} (k : Nat) (v : Nat) (env : Fin (d + 1) → Nat) :
    shiftVarAtEnv (k + 1) (extendEnv v env) = extendEnv v (shiftVarAtEnv k env) := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => simp [shiftVarAtEnv, extendEnv]
  | succ j => simp [shiftVarAtEnv, extendEnv]

private theorem shiftVarAtEnv_zero_extend {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    shiftVarAtEnv 0 (extendEnv v env) = extendEnv (v + 1) env := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => simp [shiftVarAtEnv, extendEnv]
  | succ j => simp [shiftVarAtEnv, extendEnv]

/-! ## 14. Linear-in-`x` Solver, 0/≥1 Split Positivity & TriPoly Remainder Divisibility (`exEqExExExtraDecider`) -/

/-- Convert `Term 1` (`var 0 = y, var 1 = x`) into a `BivPoly` in `(y, x)` (swapped!). -/
private def termToBivPolySwap : Term 1 → BivPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[0, 1]]  -- y as first var
  | .var ⟨1, _⟩ => [[], [1]] -- x as second var
  | .succ t => BivPoly.add [[1]] (termToBivPolySwap t)
  | .add a b => BivPoly.add (termToBivPolySwap a) (termToBivPolySwap b)
  | .mul a b => BivPoly.mul (termToBivPolySwap a) (termToBivPolySwap b)

private theorem eval_termToBivPolySwap (t : Term 1) (x y : Nat) :
    BivPoly.eval (termToBivPolySwap t) (y : Int) (x : Int) = (t.eval (extendEnv y (fun _ => x)) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => simp [termToBivPolySwap, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1, _ => simp [termToBivPolySwap, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToBivPolySwap, BivPoly.eval_add, ih, Term.eval]
    simp [BivPoly.eval, Poly.eval]; omega
  | add a b iha ihb => simp only [termToBivPolySwap, BivPoly.eval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb => simp only [termToBivPolySwap, BivPoly.eval_mul, iha, ihb, Term.eval, Int.natCast_mul]

private def extractLinearX (a b : Term 1) : Option (Poly × Poly) :=
  let diff := BivPoly.sub (termToBivPolySwap a) (termToBivPolySwap b)
  match diff with
  | [] => some ([], [])
  | [c0] => some ([], Poly.trim (Poly.neg c0))
  | c0 :: c1 :: rest =>
    if allZeroPolys rest then
      let p := Poly.trim c1
      let q := Poly.trim (Poly.neg c0)
      if polyLead p < 0 then some (Poly.trim (Poly.neg p), Poly.trim (Poly.neg q))
      else some (p, q)
    else none

private theorem extractLinearX_sound {a b : Term 1} {P Q : Poly}
    (h : extractLinearX a b = some (P, Q)) (x y : Nat) :
    (a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x))) ↔
      Poly.eval P (y : Int) * (x : Int) = Poly.eval Q (y : Int) := by
  have hdiff : BivPoly.eval (BivPoly.sub (termToBivPolySwap a) (termToBivPolySwap b)) (y : Int) (x : Int) =
      (a.eval (extendEnv y (fun _ => x)) : Int) - (b.eval (extendEnv y (fun _ => x)) : Int) := by
    rw [BivPoly.eval_sub, eval_termToBivPolySwap, eval_termToBivPolySwap]
  unfold extractLinearX at h
  generalize hd : BivPoly.sub (termToBivPolySwap a) (termToBivPolySwap b) = diff at h hdiff
  cases diff with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [BivPoly.eval] at hdiff
    simp only [Poly.eval, Int.zero_mul]
    exact ⟨fun _ => trivial, fun _ => by omega⟩
  | cons c0 rest0 =>
    cases rest0 with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [BivPoly.eval, mul_zero, add_zero] at hdiff
      simp only [Poly.eval, Int.zero_mul, Poly.eval_trim, Poly.eval_neg]
      omega
    | cons c1 rest =>
      dsimp only at h
      split at h
      · rename_i hrest
        have hzr := allZeroPolys_sound rest hrest (y : Int) (x : Int)
        simp only [BivPoly.eval, hzr, mul_zero, add_zero] at hdiff
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Poly.eval_trim, Poly.eval_neg]
          rw [Int.neg_mul, Int.mul_comm (Poly.eval c1 (y : Int)) (x : Int)]
          omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Poly.eval_trim, Poly.eval_neg]
          rw [Int.mul_comm (Poly.eval c1 (y : Int)) (x : Int)]
          omega
      · cases h

private def triPosConst : TriPoly → Bool
  | [] => false
  | b :: bs => bivPosConst b && bs.all (fun p => p.all Poly.allNonNeg)

private theorem triPosConst_sound (p : TriPoly) (h : triPosConst p = true) (x y1 y2 : Nat) :
    0 < triEval p (x : Int) (y1 : Int) (y2 : Int) := by
  cases p with
  | nil => simp [triPosConst] at h
  | cons b bs =>
    simp only [triPosConst, Bool.and_eq_true] at h
    have hb := bivPosConst_sound b h.1 x y1
    have hbs : ∀ (qs : TriPoly), qs.all (fun q => q.all Poly.allNonNeg) = true →
        0 ≤ triEval qs (x : Int) (y1 : Int) (y2 : Int) := by
      intro qs hq
      induction qs with
      | nil => simp [triEval]
      | cons q rs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hq
        have h1 := biv_eval_nonneg_of_all q hq.1 x y1
        have h2 := ih hq.2
        have hm : 0 ≤ (y2 : Int) * triEval rs (x : Int) (y1 : Int) (y2 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg y2) h2
        simp only [triEval]; omega
    have h2 := hbs bs h.2
    have hm : 0 ≤ (y2 : Int) * triEval bs (x : Int) (y1 : Int) (y2 : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y2) h2
    simp only [triEval]; omega

/-- Evaluate a `TriPoly` at fixed `x = x0`, yielding a `BivPoly` in `(y1, y2)`. -/
private def triEvalX (x0 : Int) : TriPoly → BivPoly
  | [] => []
  | b :: bs => bivEvalX x0 b :: triEvalX x0 bs

private theorem eval_triEvalX (x0 : Int) (p : TriPoly) (y1 y2 : Int) :
    BivPoly.eval (triEvalX x0 p) y1 y2 = triEval p x0 y1 y2 := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [triEvalX, BivPoly.eval, eval_bivEvalX, triEval, ih]

private theorem triEval_sub_dvd_x (p : TriPoly) (x1 x2 y1 y2 : Int) :
    (x1 - x2) ∣ (triEval p x1 y1 y2 - triEval p x2 y1 y2) := by
  induction p with
  | nil => simp [triEval]
  | cons b bs ih =>
    simp only [triEval]
    have h1 : (BivPoly.eval b x1 y1 + y2 * triEval bs x1 y1 y2) -
              (BivPoly.eval b x2 y1 + y2 * triEval bs x2 y1 y2) =
        (BivPoly.eval b x1 y1 - BivPoly.eval b x2 y1) + y2 * (triEval bs x1 y1 y2 - triEval bs x2 y1 y2) := by
      rw [Int.mul_sub]; omega
    rw [h1]
    exact Int.dvd_add (bivPoly_eval_sub_dvd_x b x1 x2 y1) (Int.dvd_mul_of_dvd_right ih)

private def checkTriRemDivX (diff : TriPoly) (s : Nat) : Option Nat :=
  match triEvalX (-(s : Int)) diff with
  | p0 :: rest =>
    if allZeroPolys rest then
      match Poly.trim p0 with
      | [c] => if c != 0 then some c.natAbs else none
      | _ => none
    else none
  | [] => none

private theorem checkTriRemDivX_sound (diff : TriPoly) (s B : Nat)
    (h : checkTriRemDivX diff s = some B) (x y1 y2 : Nat)
    (hz : triEval diff (x : Int) (y1 : Int) (y2 : Int) = 0) : x ≤ B := by
  unfold checkTriRemDivX at h
  generalize he : triEvalX (-(s : Int)) diff = ev at h
  cases ev with
  | nil => simp at h
  | cons p0 rest =>
    dsimp only at h
    split at h
    · rename_i hrest
      generalize hp : Poly.trim p0 = pt at h
      cases pt with
      | nil => simp at h
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at h
        | nil =>
          dsimp only at h
          split at h
          · rename_i hnz
            simp only [bne_iff_ne] at hnz
            simp only [Option.some.injEq] at h; subst h
            have hdvd := triEval_sub_dvd_x diff (x : Int) (-(s : Int)) (y1 : Int) (y2 : Int)
            have hval : triEval diff (-(s : Int)) (y1 : Int) (y2 : Int) = c := by
              rw [← eval_triEvalX, he]
              have hzr := allZeroPolys_sound rest hrest (y1 : Int) (y2 : Int)
              simp only [BivPoly.eval, hzr, Int.mul_zero, Int.add_zero]
              rw [← Poly.eval_trim, hp]; simp [Poly.eval]
            rw [hz, hval] at hdvd
            have hdvd' : ((x + s : Nat) : Int) ∣ c := by
              obtain ⟨k, hk⟩ := hdvd
              refine ⟨-k, ?_⟩
              have hxs : ((x + s : Nat) : Int) = (x : Int) - (-(s : Int)) := by omega
              rw [hxs, Int.mul_neg]; omega
            have hdvdNat : (x + s) ∣ c.natAbs := Int.natCast_dvd.mp hdvd'
            have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hnz
            have hle := Nat.le_of_dvd hpos hdvdNat
            omega
          · cases h
    · cases h

private def bivEitherPos (a b : Term 1) : Bool :=
  let d := BivPoly.sub a.toBivPoly b.toBivPoly
  bivPosConst d || bivPosConst (BivPoly.neg d)

private theorem bivEitherPos_sound (a b : Term 1) (h : bivEitherPos a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [bivEitherPos, Bool.or_eq_true] at h
  intro heq
  have hz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) = 0 := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
  rcases h with h1 | h2
  · have := bivPosConst_sound _ h1 x y; omega
  · have := bivPosConst_sound _ h2 x y; rw [BivPoly.eval_neg] at this; omega

private def triEitherPos (a b : Term 2) : Bool :=
  let d := triSub (termToTriPoly a) (termToTriPoly b)
  triPosConst d || triPosConst (triNeg d)

private theorem triEitherPos_sound (a b : Term 2) (h : triEitherPos a b = true) (x y1 y2 : Nat) :
    a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
    b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  simp only [triEitherPos, Bool.or_eq_true] at h
  intro heq
  have hz : triEval (triSub (termToTriPoly a) (termToTriPoly b)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly]; omega
  rcases h with h1 | h2
  · have := triPosConst_sound _ h1 x y1 y2; omega
  · have := triPosConst_sound _ h2 x y1 y2; rw [triEval_neg] at this; omega

private def verdictExEqExExExtra : Formula 0 → Verdict
  | .ex (.eq a b) =>
    -- 1. 0 / >=1 split on y1: if y1=0 has no root and y1>=1 is bivPosConst -> UNSAT!
    if bivEitherPos (shiftVarAtTerm 0 a) (shiftVarAtTerm 0 b) then
      match polyOfTerm (subst0T .zero a), polyOfTerm (subst0T .zero b) with
      | some pa, some pb =>
        let pt := Poly.trim (Poly.sub pa pb)
        match pt with
        | [] => .unknown
        | _ => .allLe (Poly.bound pt)
      | _, _ => .unknown
    -- 2. x >= 1 split: if x>=1 is bivPosConst -> allLe 0!
    else if bivEitherPos (shiftVarAtTerm 1 a) (shiftVarAtTerm 1 b) then .allLe 0
    -- 3. Linear in x: P(y) * x = Q(y)
    else
      match extractLinearX a b with
      | some (P, Q) =>
        match analyzeLinearY P Q with
        | .alwaysFalse B =>
          if B ≤ 16 then
            match maxXBoundForYLe (BivPoly.sub a.toBivPoly b.toBivPoly) B with
            | some Bx => .allLe Bx
            | none => .unknown
          else .unknown
        | _ => .unknown
      | none => .unknown
  | .ex (.ex (.eq a b)) =>
    -- 1. TriPoly Remainder Theorem in x
    match findFirstOpt (checkTriRemDivX (triSub (termToTriPoly a) (termToTriPoly b))) [0, 1, 2, 3] with
    | some B => .allLe B
    | none =>
      -- 2. x >= 1 split: if x>=1 is triPosConst -> allLe 0!
      if triEitherPos (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b) then .allLe 0
      -- 3. y1 >= 1 and y2 >= 1 split: if y1=0 is bivEitherPos and y2=0 is bivEitherPos and (y1>=1, y2>=1) is triEitherPos -> UNSAT!
      else if bivEitherPos (subst0T .zero a) (subst0T .zero b) &&
              bivEitherPos (substTermAt 1 (by omega) .zero a) (substTermAt 1 (by omega) .zero b) &&
              triEitherPos (shiftVarAtTerm 0 (shiftVarAtTerm 1 a)) (shiftVarAtTerm 0 (shiftVarAtTerm 1 b)) then
        .unsat
      else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    -- 0 / >=1 split on y1 for ∃y1. ¬∃y2 ∃y3. a = b
    if hasUniPairIdent (substTermAt 2 (by omega) .zero a) (substTermAt 2 (by omega) .zero b) &&
       hasBivPairIdent (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b) then
      .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExEqExExExtra_sound (φ : Formula 0) :
    (verdictExEqExExExtra φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | eq a b =>
      simp only [verdictExEqExExExtra]
      split
      · rename_i hpos
        cases ha : polyOfTerm (subst0T .zero a) with
        | none => simp only [Verdict.Holds, Verdict.HoldsP]
        | some pa =>
          cases hb : polyOfTerm (subst0T .zero b) with
          | none => simp only [Verdict.Holds, Verdict.HoldsP]
          | some pb =>
            dsimp only
            generalize hp : Poly.trim (Poly.sub pa pb) = pt
            cases pt with
            | nil => simp only [Verdict.Holds, Verdict.HoldsP]
            | cons c cs =>
              simp only [Verdict.Holds, Verdict.HoldsP]
              intro x ⟨y, hy⟩
              cases y with
              | zero =>
                by_contra hgt
                have hne : Poly.trim (Poly.sub pa pb) ≠ [] := by rw [hp]; simp
                have htr := Poly.trim_isTrimmedNonEmpty _ hne; rw [hp] at htr
                have hnz := Poly.eval_ne_zero_above_bound (c :: cs) htr x (by omega)
                rw [← hp, Poly.eval_trim, Poly.eval_sub,
                  polyOfTerm_eval _ pa x (fun _ => x) rfl ha,
                  polyOfTerm_eval _ pb x (fun _ => x) rfl hb,
                  eval_subst0T, eval_subst0T] at hnz
                simp only [Term.eval] at hnz
                simp only [Formula.eval] at hy
                exact hnz (by omega)
              | succ y' =>
                exfalso
                have hne := bivEitherPos_sound _ _ hpos x y'
                rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm, shiftVarAtEnv_zero_extend] at hne
                exact hne hy
      · split
        · rename_i _ hpos
          intro x ⟨y, hy⟩
          cases x with
          | zero => exact Nat.le_refl 0
          | succ x' =>
            exfalso
            have hne := bivEitherPos_sound _ _ hpos x' y
            rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm, shiftVarAtEnv_succ_extend] at hne
            have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
              funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
            rw [hfe] at hne
            exact hne hy
        · cases hex : extractLinearX a b with
          | none => simp only [Verdict.Holds, Verdict.HoldsP]
          | some pq =>
            rcases pq with ⟨P, Q⟩
            dsimp only
            cases ha : analyzeLinearY P Q with
            | unknown => simp only [Verdict.Holds, Verdict.HoldsP]
            | alwaysTrue _ => simp only [Verdict.Holds, Verdict.HoldsP]
            | alwaysFalse B =>
              dsimp only
              split
              · cases hm : maxXBoundForYLe (BivPoly.sub a.toBivPoly b.toBivPoly) B with
                | none => simp only [Verdict.Holds, Verdict.HoldsP]
                | some Bx =>
                  simp only [Verdict.Holds, Verdict.HoldsP]
                  intro x ⟨y, hy⟩
                  have hyle : y ≤ B := by
                    by_contra hgt
                    exact analyzeLinearY_alwaysFalse ha y (by omega) ⟨x, (extractLinearX_sound hex x y).mp hy⟩
                  have hz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) = 0 := by
                    simp only [Formula.eval] at hy
                    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
                  exact maxXBoundForYLe_sound _ B Bx hm x y hyle hz
              · simp only [Verdict.Holds, Verdict.HoldsP]
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictExEqExExExtra]
        cases h1 : findFirstOpt (checkTriRemDivX (triSub (termToTriPoly a) (termToTriPoly b))) [0, 1, 2, 3] with
        | some B =>
          simp only [Verdict.Holds, Verdict.HoldsP]
          obtain ⟨s, _, hs⟩ := findFirstOpt_sound _ _ h1
          intro x ⟨y1, y2, hy⟩
          have hz : triEval (triSub (termToTriPoly a) (termToTriPoly b)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
            simp only [Formula.eval] at hy
            rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly]; omega
          exact checkTriRemDivX_sound _ s B hs x y1 y2 hz
        | none =>
          dsimp only
          split
          · rename_i hpos
            intro x ⟨y1, y2, hy⟩
            cases x with
            | zero => exact Nat.le_refl 0
            | succ x' =>
              exfalso
              have hne := triEitherPos_sound _ _ hpos x' y1 y2
              rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
                shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend] at hne
              have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
                funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
              rw [hfe] at hne
              exact hne hy
          · split
            · rename_i _ hcond
              simp only [Bool.and_eq_true] at hcond
              rcases hcond with ⟨⟨hy2_0, hy1_0⟩, hy12_pos⟩
              intro x ⟨y1, y2, hy⟩
              cases y2 with
              | zero =>
                have hne := bivEitherPos_sound _ _ hy2_0 x y1
                rw [eval_subst0T, eval_subst0T] at hne
                exact hne hy
              | succ y2' =>
                cases y1 with
                | zero =>
                  have hne := bivEitherPos_sound _ _ hy1_0 x (y2' + 1)
                  rw [eval_substTermAt, eval_substTermAt] at hne
                  have hinv : insEnv 1 (by omega) 0 (extendEnv (y2' + 1) (fun _ : Fin 1 => x)) =
                      extendEnv (y2' + 1) (extendEnv 0 (fun _ : Fin 1 => x)) := by
                    rw [insEnv_succ_extend 0 (Nat.zero_le 0), insEnv_zero]
                  simp only [Term.eval, hinv] at hne
                  exact hne hy
                | succ y1' =>
                  have hne := triEitherPos_sound _ _ hy12_pos x y1' y2'
                  rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
                    eval_shiftVarAtTerm, eval_shiftVarAtTerm,
                    shiftVarAtEnv_zero_extend, shiftVarAtEnv_succ_extend,
                    shiftVarAtEnv_zero_extend] at hne
                  exact hne hy
            · trivial
      | _ => trivial
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictExEqExExExtra]
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              intro x ⟨y1, hno⟩
              cases y1 with
              | zero =>
                obtain ⟨y2, y3, heq⟩ := hasUniPairIdent_sound _ _ hcond.1 x
                rw [eval_substTermAt, eval_substTermAt] at heq
                have hinv : insEnv 2 (by omega) 0 (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x))) =
                    extendEnv y3 (extendEnv y2 (extendEnv 0 (fun _ : Fin 1 => x))) := by
                  rw [insEnv_succ_extend 1 (by omega), insEnv_succ_extend 0 (by omega), insEnv_zero]
                simp only [Term.eval, hinv] at heq
                exact hno ⟨y2, y3, heq⟩
              | succ y1' =>
                obtain ⟨y2, y3, heq⟩ := hasBivPairIdent_sound _ _ hcond.2 x y1'
                rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
                  shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend,
                  shiftVarAtEnv_zero_extend] at heq
                exact hno ⟨y2, y3, heq⟩
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 15. Iteration 9: Nonzero-Coeff Disjunction/Alternation, `y≠x` Split, `x=t` Subst, Monomial-Div Linear-Solve -/

private def termToTriPolyAt {d : Nat} (env : Fin (d + 1) → Nat) : Term (d + 3) → TriPoly
  | .zero => []
  | .var i =>
    match i with
    | ⟨0, _⟩ => [[], [[1]]]
    | ⟨1, _⟩ => [[[], [1]]]
    | ⟨2, _⟩ => [[[0, 1]]]
    | ⟨j + 3, hj⟩ => [[[(env ⟨j, by omega⟩ : Int)]]]
  | .succ t => triAdd (termToTriPolyAt env t) [[[1]]]
  | .add a b => triAdd (termToTriPolyAt env a) (termToTriPolyAt env b)
  | .mul a b => triMul (termToTriPolyAt env a) (termToTriPolyAt env b)

private theorem eval_termToTriPolyAt {d : Nat} (env : Fin (d + 1) → Nat) (t : Term (d + 3))
    (u v w : Nat) :
    triEval (termToTriPolyAt env t) (u : Int) (v : Int) (w : Int) =
    (t.eval (extendEnv w (extendEnv v (extendEnv u env))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => simp [termToTriPolyAt, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1 => simp [termToTriPolyAt, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 2 => simp [termToTriPolyAt, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | j + 3 => simp [termToTriPolyAt, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToTriPolyAt, triEval_add, ih, triEval, BivPoly.eval, Poly.eval, Term.eval]
    omega
  | add a b iha ihb =>
    simp only [termToTriPolyAt, triEval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termToTriPolyAt, triEval_mul, iha, ihb, Term.eval]; push_cast; ring

private def triEvalToPoly (p : TriPoly) (x y1 : Int) : Poly :=
  p.map (fun b => BivPoly.eval b x y1)

private theorem eval_triEvalToPoly (p : TriPoly) (x y1 y2 : Int) :
    Poly.eval (triEvalToPoly p x y1) y2 = triEval p x y1 y2 := by
  induction p with
  | nil => rfl
  | cons b ps ih => unfold triEvalToPoly at *; simp only [List.map_cons, Poly.eval, triEval, ih]

private theorem poly_trim_ne_nil_of_mem_ne_zero (p : Poly) (c : Int) (hm : c ∈ p) (hcz : c ≠ 0) :
    Poly.trim p ≠ [] := by
  induction p with
  | nil => cases hm
  | cons a as ih =>
    intro htr
    simp only [Poly.trim] at htr
    rcases List.mem_cons.mp hm with rfl | hmem
    · cases h1 : Poly.trim as with
      | nil =>
        rw [h1] at htr
        have hbf : (c == 0) = false := beq_eq_false_iff_ne.mpr hcz
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at htr
        cases htr
      | cons _ _ =>
        rw [h1] at htr; cases htr
    · have hne := ih hmem
      cases h1 : Poly.trim as with
      | nil => exact hne h1
      | cons _ _ => rw [h1] at htr; cases htr

private def triHasNonZeroCoeff (p : TriPoly) : Bool :=
  p.any bivNoNatSol

private theorem triHasNonZeroCoeff_trim_ne_nil (p : TriPoly) (h : triHasNonZeroCoeff p = true)
    (u v : Nat) : Poly.trim (triEvalToPoly p (u : Int) (v : Int)) ≠ [] := by
  simp only [triHasNonZeroCoeff, List.any_eq_true] at h
  obtain ⟨b, hbm, hbn⟩ := h
  exact poly_trim_ne_nil_of_mem_ne_zero _ (BivPoly.eval b (u : Int) (v : Int))
    (List.mem_map_of_mem hbm) (bivNoNatSol_sound b hbn u v)

private theorem exists_nat_ne_of_triHasNonZeroCoeff {d : Nat} (env : Fin (d + 1) → Nat)
    (a b : Term (d + 3))
    (h : triHasNonZeroCoeff (triSub (termToTriPolyAt env a) (termToTriPolyAt env b)) = true)
    (u v : Nat) :
    ∃ w : Nat, a.eval (extendEnv w (extendEnv v (extendEnv u env))) ≠
               b.eval (extendEnv w (extendEnv v (extendEnv u env))) := by
  set diff := triSub (termToTriPolyAt env a) (termToTriPolyAt env b)
  set p := triEvalToPoly diff (u : Int) (v : Int)
  have hne : Poly.trim p ≠ [] := triHasNonZeroCoeff_trim_ne_nil diff h u v
  have htr := Poly.trim_isTrimmedNonEmpty p hne
  refine ⟨Poly.bound (Poly.trim p) + 1, fun heq => ?_⟩
  have hnz := Poly.eval_ne_zero_above_bound (Poly.trim p) htr (Poly.bound (Poly.trim p) + 1) (by omega)
  rw [Poly.eval_trim, eval_triEvalToPoly] at hnz
  have hzero : triEval diff (u : Int) (v : Int) ((Poly.bound (Poly.trim p) + 1 : Nat) : Int) = 0 := by
    simp only [diff, triEval_sub, eval_termToTriPolyAt]; omega
  exact hnz hzero

private theorem exists_nat_both_ne_of_triHasNonZeroCoeff (a1 b1 a2 b2 : Term 2)
    (h1 : triHasNonZeroCoeff (triSub (termToTriPoly a1) (termToTriPoly b1)) = true)
    (h2 : triHasNonZeroCoeff (triSub (termToTriPoly a2) (termToTriPoly b2)) = true)
    (x y1 : Nat) :
    ∃ y2 : Nat,
      a1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
        b1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ∧
      a2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
        b2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  set d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  set d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  set p1 := triEvalToPoly d1 (x : Int) (y1 : Int)
  set p2 := triEvalToPoly d2 (x : Int) (y1 : Int)
  have hne1 : Poly.trim p1 ≠ [] := triHasNonZeroCoeff_trim_ne_nil d1 h1 x y1
  have hne2 : Poly.trim p2 ≠ [] := triHasNonZeroCoeff_trim_ne_nil d2 h2 x y1
  have htr1 := Poly.trim_isTrimmedNonEmpty p1 hne1
  have htr2 := Poly.trim_isTrimmedNonEmpty p2 hne2
  set w := max (Poly.bound (Poly.trim p1)) (Poly.bound (Poly.trim p2)) + 1
  refine ⟨w, ?_, ?_⟩
  · intro heq
    have hnz := Poly.eval_ne_zero_above_bound (Poly.trim p1) htr1 w (by omega)
    rw [Poly.eval_trim, eval_triEvalToPoly] at hnz
    have hz : triEval d1 (x : Int) (y1 : Int) (w : Int) = 0 := by
      simp only [d1, triEval_sub, eval_termToTriPoly]; omega
    exact hnz hz
  · intro heq
    have hnz := Poly.eval_ne_zero_above_bound (Poly.trim p2) htr2 w (by omega)
    rw [Poly.eval_trim, eval_triEvalToPoly] at hnz
    have hz : triEval d2 (x : Int) (y1 : Int) (w : Int) = 0 := by
      simp only [d2, triEval_sub, eval_termToTriPoly]; omega
    exact hnz hz

/-- Replace `var k` with `Term.zero` in a term. -/
private def zeroVarAtTerm {d : Nat} (k : Nat) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == k then .zero else .var i
  | .succ t => .succ (zeroVarAtTerm k t)
  | .add a b => .add (zeroVarAtTerm k a) (zeroVarAtTerm k b)
  | .mul a b => .mul (zeroVarAtTerm k a) (zeroVarAtTerm k b)

private def zeroVarAtEnv {d : Nat} (k : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == k then 0 else env i

private theorem eval_zeroVarAtTerm {d : Nat} (k : Nat) (t : Term d) (env : Fin (d + 1) → Nat) :
    (zeroVarAtTerm k t).eval env = t.eval (zeroVarAtEnv k env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [zeroVarAtTerm]
    split <;> simp_all [zeroVarAtEnv, Term.eval]
  | succ t ih => simp [zeroVarAtTerm, Term.eval, ih]
  | add a b iha ihb => simp [zeroVarAtTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [zeroVarAtTerm, Term.eval, iha, ihb]

private theorem zeroVarAtEnv_succ_extend {d : Nat} (k : Nat) (v : Nat) (env : Fin (d + 1) → Nat) :
    zeroVarAtEnv (k + 1) (extendEnv v env) = extendEnv v (zeroVarAtEnv k env) := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => rfl
  | succ j => simp [zeroVarAtEnv, extendEnv]

private theorem zeroVarAtEnv_zero_extend {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    zeroVarAtEnv 0 (extendEnv v env) = extendEnv 0 env := by
  funext ⟨iv, hi⟩
  cases iv with
  | zero => rfl
  | succ j => simp [zeroVarAtEnv, extendEnv]

/-- Replace `var k` with `Term.succ (Term.add (Term.var j) (Term.var k))` (`var j + d + 1`). -/
private def substVarAddSucc {d : Nat} (k : Nat) (j : Fin (d + 1)) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == k then .succ (.add (.var j) (.var i)) else .var i
  | .succ t => .succ (substVarAddSucc k j t)
  | .add a b => .add (substVarAddSucc k j a) (substVarAddSucc k j b)
  | .mul a b => .mul (substVarAddSucc k j a) (substVarAddSucc k j b)

private def substVarAddSuccEnv {d : Nat} (k : Nat) (j : Fin (d + 1)) (env : Fin (d + 1) → Nat) :
    Fin (d + 1) → Nat :=
  fun i => if i.val == k then env j + env i + 1 else env i

private theorem eval_substVarAddSucc {d : Nat} (k : Nat) (j : Fin (d + 1)) (t : Term d)
    (env : Fin (d + 1) → Nat) :
    (substVarAddSucc k j t).eval env = t.eval (substVarAddSuccEnv k j env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substVarAddSucc]
    split <;> simp_all [substVarAddSuccEnv, Term.eval]
  | succ t ih => simp [substVarAddSucc, Term.eval, ih]
  | add a b iha ihb => simp [substVarAddSucc, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substVarAddSucc, Term.eval, iha, ihb]

/-- Check if `∃ y. ¬(a = b) ∧ c = d` is UNSAT via `y < x / y > x` or `y ≥ 1 / x ≥ 1` case split. -/
private def checkExNotEqAndEqUnsat (a b c d : Term 1) : Bool :=
  if (a == .var ⟨0, by omega⟩ && b == .var ⟨1, by omega⟩) ||
     (a == .var ⟨1, by omega⟩ && b == .var ⟨0, by omega⟩) then
    let c0 := substVarAddSucc 0 ⟨1, by omega⟩ c
    let d0 := substVarAddSucc 0 ⟨1, by omega⟩ d
    let c1 := substVarAddSucc 1 ⟨0, by omega⟩ c
    let d1 := substVarAddSucc 1 ⟨0, by omega⟩ d
    bivNoNatSol (BivPoly.sub c0.toBivPoly d0.toBivPoly) &&
    bivNoNatSol (BivPoly.sub c1.toBivPoly d1.toBivPoly)
  else if (a == .var ⟨0, by omega⟩ && b == .zero) || (a == .zero && b == .var ⟨0, by omega⟩) then
    let c0 := shiftVarAtTerm 0 c
    let d0 := shiftVarAtTerm 0 d
    bivNoNatSol (BivPoly.sub c0.toBivPoly d0.toBivPoly)
  else if (a == .var ⟨1, by omega⟩ && b == .zero) || (a == .zero && b == .var ⟨1, by omega⟩) then
    let c1 := shiftVarAtTerm 1 c
    let d1 := shiftVarAtTerm 1 d
    bivNoNatSol (BivPoly.sub c1.toBivPoly d1.toBivPoly)
  else false

private theorem checkExNotEqAndEqUnsat_sound (a b c d : Term 1)
    (h : checkExNotEqAndEqUnsat a b c d = true) (x y : Nat) :
    ¬ (a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) ∧
       c.eval (extendEnv y (fun _ => x)) = d.eval (extendEnv y (fun _ => x))) := by
  intro ⟨hne, heq⟩
  unfold checkExNotEqAndEqUnsat at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at h
    have hxy : y ≠ x := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact fun he => hne he.symm
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      have hns := bivNoNatSol_sound _ h.2 k y
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_substVarAddSucc, eval_substVarAddSucc] at hns
      have henv : substVarAddSuccEnv 1 ⟨0, by omega⟩ (extendEnv y (fun _ : Fin 1 => k)) =
          extendEnv y (fun _ : Fin 1 => x) := by
        funext ⟨iv, hi⟩
        match iv with
        | 0 => rfl
        | 1 => simp [substVarAddSuccEnv, extendEnv]; omega
      rw [henv] at hns
      exact hns (by rw [heq]; exact Int.sub_self _)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
      have hns := bivNoNatSol_sound _ h.1 x k
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_substVarAddSucc, eval_substVarAddSucc] at hns
      have henv : substVarAddSuccEnv 0 ⟨1, by omega⟩ (extendEnv k (fun _ : Fin 1 => x)) =
          extendEnv y (fun _ : Fin 1 => x) := by
        funext ⟨iv, hi⟩
        match iv with
        | 0 => simp [substVarAddSuccEnv, extendEnv]; omega
        | 1 => rfl
      rw [henv] at hns
      exact hns (by rw [heq]; exact Int.sub_self _)
  · split at h
    · rename_i _ hcond
      have hy0 : y ≠ 0 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact fun he => hne he.symm
      cases y with
      | zero => exact hy0 rfl
      | succ y' =>
        have hns := bivNoNatSol_sound _ h x y'
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
          eval_shiftVarAtTerm, eval_shiftVarAtTerm, shiftVarAtEnv_zero_extend] at hns
        exact hns (by omega)
    · split at h
      · rename_i _ _ hcond
        have hx0 : x ≠ 0 := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact fun he => hne he.symm
        cases x with
        | zero => exact hx0 rfl
        | succ x' =>
          have hns := bivNoNatSol_sound _ h x' y
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
            eval_shiftVarAtTerm, eval_shiftVarAtTerm, shiftVarAtEnv_succ_extend] at hns
          have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
            funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
          rw [hfe] at hns
          exact hns (by rw [heq]; exact Int.sub_self _)
      · cases h

/-- Check if `∃ y1 y2. ¬(a = b) ∧ c = d` is UNSAT via `< / >` or `≥ 1` case split. -/
private def checkExExNotEqAndEqUnsat (a b c d : Term 2) : Bool :=
  if (a == .var ⟨0, by omega⟩ && b == .var ⟨2, by omega⟩) ||
     (a == .var ⟨2, by omega⟩ && b == .var ⟨0, by omega⟩) then
    triEitherPos (substVarAddSucc 0 ⟨2, by omega⟩ c) (substVarAddSucc 0 ⟨2, by omega⟩ d) &&
    triEitherPos (substVarAddSucc 2 ⟨0, by omega⟩ c) (substVarAddSucc 2 ⟨0, by omega⟩ d)
  else if (a == .var ⟨1, by omega⟩ && b == .var ⟨2, by omega⟩) ||
          (a == .var ⟨2, by omega⟩ && b == .var ⟨1, by omega⟩) then
    triEitherPos (substVarAddSucc 1 ⟨2, by omega⟩ c) (substVarAddSucc 1 ⟨2, by omega⟩ d) &&
    triEitherPos (substVarAddSucc 2 ⟨1, by omega⟩ c) (substVarAddSucc 2 ⟨1, by omega⟩ d)
  else if (a == .var ⟨0, by omega⟩ && b == .var ⟨1, by omega⟩) ||
          (a == .var ⟨1, by omega⟩ && b == .var ⟨0, by omega⟩) then
    triEitherPos (substVarAddSucc 0 ⟨1, by omega⟩ c) (substVarAddSucc 0 ⟨1, by omega⟩ d) &&
    triEitherPos (substVarAddSucc 1 ⟨0, by omega⟩ c) (substVarAddSucc 1 ⟨0, by omega⟩ d)
  else false

private theorem checkExExNotEqAndEqUnsat_sound (a b c d : Term 2)
    (h : checkExExNotEqAndEqUnsat a b c d = true) (x y1 y2 : Nat) :
    ¬ (a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
         b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ∧
       c.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
         d.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  intro ⟨hne, heq⟩
  unfold checkExExNotEqAndEqUnsat at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at h
    have hne' : y2 ≠ x := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact fun he => hne he.symm
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      have hns := triEitherPos_sound _ _ h.2 k y1 y2
      rw [eval_substVarAddSucc, eval_substVarAddSucc] at hns
      have henv : substVarAddSuccEnv 2 ⟨0, by omega⟩ (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => k))) =
          extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
        funext ⟨iv, hi⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | 2 => simp [substVarAddSuccEnv, extendEnv]; omega
      rw [henv] at hns; exact hns heq
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
      have hns := triEitherPos_sound _ _ h.1 x y1 k
      rw [eval_substVarAddSucc, eval_substVarAddSucc] at hns
      have henv : substVarAddSuccEnv 0 ⟨2, by omega⟩ (extendEnv k (extendEnv y1 (fun _ : Fin 1 => x))) =
          extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
        funext ⟨iv, hi⟩
        match iv with
        | 0 => simp [substVarAddSuccEnv, extendEnv]; omega
        | 1 => rfl
        | 2 => rfl
      rw [henv] at hns; exact hns heq
  · split at h
    · rename_i _ hcond
      simp only [Bool.and_eq_true] at h
      have hne' : y1 ≠ x := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact fun he => hne he.symm
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
        have hns := triEitherPos_sound _ _ h.2 k y1 y2
        rw [eval_substVarAddSucc, eval_substVarAddSucc] at hns
        have henv : substVarAddSuccEnv 2 ⟨1, by omega⟩ (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => k))) =
            extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
          funext ⟨iv, hi⟩
          match iv with
          | 0 => rfl
          | 1 => rfl
          | 2 => simp [substVarAddSuccEnv, extendEnv]; omega
        rw [henv] at hns; exact hns heq
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
        have hns := triEitherPos_sound _ _ h.1 x k y2
        rw [eval_substVarAddSucc, eval_substVarAddSucc] at hns
        have henv : substVarAddSuccEnv 1 ⟨2, by omega⟩ (extendEnv y2 (extendEnv k (fun _ : Fin 1 => x))) =
            extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
          funext ⟨iv, hi⟩
          match iv with
          | 0 => rfl
          | 1 => simp [substVarAddSuccEnv, extendEnv]; omega
          | 2 => rfl
        rw [henv] at hns; exact hns heq
    · split at h
      · rename_i _ _ hcond
        simp only [Bool.and_eq_true] at h
        have hne' : y2 ≠ y1 := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact fun he => hne he.symm
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
          have hns := triEitherPos_sound _ _ h.2 x k y2
          rw [eval_substVarAddSucc, eval_substVarAddSucc] at hns
          have henv : substVarAddSuccEnv 1 ⟨0, by omega⟩ (extendEnv y2 (extendEnv k (fun _ : Fin 1 => x))) =
              extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
            funext ⟨iv, hi⟩
            match iv with
            | 0 => rfl
            | 1 => simp [substVarAddSuccEnv, extendEnv]; omega
            | 2 => rfl
          rw [henv] at hns; exact hns heq
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
          have hns := triEitherPos_sound _ _ h.1 x y1 k
          rw [eval_substVarAddSucc, eval_substVarAddSucc] at hns
          have henv : substVarAddSuccEnv 0 ⟨1, by omega⟩ (extendEnv k (extendEnv y1 (fun _ : Fin 1 => x))) =
              extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
            funext ⟨iv, hi⟩
            match iv with
            | 0 => simp [substVarAddSuccEnv, extendEnv]; omega
            | 1 => rfl
            | 2 => rfl
          rw [henv] at hns; exact hns heq
      · cases h

/-- Lower a `Term 2` that does not mention `var 2` to a `Term 1` (in `(var 1, var 0)`). -/
private def lowerDropVar2 : Term 2 → Option (Term 1)
  | .zero => some .zero
  | .var ⟨0, _⟩ => some (.var ⟨0, by omega⟩)
  | .var ⟨1, _⟩ => some (.var ⟨1, by omega⟩)
  | .var ⟨2, _⟩ => none
  | .succ t => (lowerDropVar2 t).map .succ
  | .add a b =>
    match lowerDropVar2 a, lowerDropVar2 b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match lowerDropVar2 a, lowerDropVar2 b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

private theorem eval_lowerDropVar2 (t : Term 2) (t' : Term 1) (h : lowerDropVar2 t = some t')
    (x y1 y2 : Nat) :
    t'.eval (extendEnv y2 (fun _ => y1)) = t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  induction t generalizing t' with
  | zero => cases h; rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => cases h; rfl
    | 1 => cases h; rfl
    | 2 => cases h
  | succ t ih =>
    simp only [lowerDropVar2, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp [Term.eval, ih u hu]
  | add a b iha ihb =>
    simp only [lowerDropVar2] at h
    cases ha : lowerDropVar2 a with
    | none => rw [ha] at h; cases h
    | some u =>
      cases hb : lowerDropVar2 b with
      | none => rw [ha, hb] at h; cases h
      | some v =>
        rw [ha, hb] at h; cases h
        simp [Term.eval, iha u ha, ihb v hb]
  | mul a b iha ihb =>
    simp only [lowerDropVar2] at h
    cases ha : lowerDropVar2 a with
    | none => rw [ha] at h; cases h
    | some u =>
      cases hb : lowerDropVar2 b with
      | none => rw [ha, hb] at h; cases h
      | some v =>
        rw [ha, hb] at h; cases h
        simp [Term.eval, iha u ha, ihb v hb]

/-- Check if a 2-var equation `a = b` (`Term 1`) has no `(y1, y2) : Nat × Nat` solution
    via `bivNoNatSol`, 2×2 `0/≥1` case split, or mod `m ∈ [2, 3, 4, 5, 6, 8]`. -/
private def bivEqAlwaysFalse (a b : Term 1) : Bool :=
  let check := fun (p q : Term 1) => bivNoNatSol (BivPoly.sub p.toBivPoly q.toBivPoly)
  check a b ||
  (check (zeroVarAtTerm 0 a) (zeroVarAtTerm 0 b) &&
   check (shiftVarAtTerm 0 a) (shiftVarAtTerm 0 b)) ||
  (check (zeroVarAtTerm 1 a) (zeroVarAtTerm 1 b) &&
   check (shiftVarAtTerm 1 a) (shiftVarAtTerm 1 b)) ||
  ([2, 3, 4, 5, 6, 8].any fun m =>
    (List.range m).all fun r1 =>
    (List.range m).all fun r2 =>
      evalMod m (extendEnv r2 (fun _ => r1)) a != evalMod m (extendEnv r2 (fun _ => r1)) b)

private theorem bivEqAlwaysFalse_sound (a b : Term 1) (h : bivEqAlwaysFalse a b = true)
    (y1 y2 : Nat) :
    a.eval (extendEnv y2 (fun _ => y1)) ≠ b.eval (extendEnv y2 (fun _ => y1)) := by
  unfold bivEqAlwaysFalse at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((h1 | ⟨h20, h2s⟩) | ⟨h30, h3s⟩) | hmod
  · intro heq
    have hns := bivNoNatSol_sound _ h1 y1 y2
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hns
    exact hns (by omega)
  · cases y2 with
    | zero =>
      intro heq
      have hns := bivNoNatSol_sound _ h20 y1 0
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_zeroVarAtTerm, eval_zeroVarAtTerm, zeroVarAtEnv_zero_extend] at hns
      exact hns (by omega)
    | succ y2' =>
      intro heq
      have hns := bivNoNatSol_sound _ h2s y1 y2'
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_shiftVarAtTerm, eval_shiftVarAtTerm, shiftVarAtEnv_zero_extend] at hns
      exact hns (by omega)
  · cases y1 with
    | zero =>
      intro heq
      have hns := bivNoNatSol_sound _ h30 0 y2
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_zeroVarAtTerm, eval_zeroVarAtTerm, zeroVarAtEnv_succ_extend] at hns
      have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
        funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
      rw [hfe] at hns; exact hns (by rw [heq]; exact Int.sub_self _)
    | succ y1' =>
      intro heq
      have hns := bivNoNatSol_sound _ h3s y1' y2
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_shiftVarAtTerm, eval_shiftVarAtTerm, shiftVarAtEnv_succ_extend] at hns
      have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => y1') = (fun _ : Fin 1 => y1' + 1) := by
        funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
      rw [hfe] at hns; exact hns (by rw [heq]; exact Int.sub_self _)
  · simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hmod
    obtain ⟨m, hm_mem, hall⟩ := hmod
    have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
    have hne := hall (y1 % m) (Nat.mod_lt y1 hm) (y2 % m) (Nat.mod_lt y2 hm)
    intro heq
    have hma := evalMod_sound m (extendEnv y2 (fun _ => y1)) a
    have hmb := evalMod_sound m (extendEnv y2 (fun _ => y1)) b
    have hema := evalMod_ext m (extendEnv y2 (fun _ => y1)) (extendEnv (y2 % m) (fun _ => y1 % m)) a
      (fun ⟨iv, hi⟩ => by cases iv with | zero => simp [extendEnv] | succ _ => simp [extendEnv])
    have hemb := evalMod_ext m (extendEnv y2 (fun _ => y1)) (extendEnv (y2 % m) (fun _ => y1 % m)) b
      (fun ⟨iv, hi⟩ => by cases iv with | zero => simp [extendEnv] | succ _ => simp [extendEnv])
    exact hne (by rw [← hema, ← hemb, hma, hmb, heq])

/-- Substitute `var 2 := r` into a `Term 2`, yielding a `Term 1` in `(var 1, var 0)`. -/
private def substVar2 (r : Term 1) : Term 2 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨0, by decide⟩
  | .var ⟨1, _⟩ => .var ⟨1, by decide⟩
  | .var ⟨2, _⟩ => r
  | .succ t => .succ (substVar2 r t)
  | .add a b => .add (substVar2 r a) (substVar2 r b)
  | .mul a b => .mul (substVar2 r a) (substVar2 r b)

private theorem eval_substVar2 (r : Term 1) (t : Term 2) (y1 y2 : Nat) :
    (substVar2 r t).eval (extendEnv y2 (fun _ => y1)) =
    t.eval (extendEnv y2 (extendEnv y1 (fun _ => r.eval (extendEnv y2 (fun _ => y1))))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  | succ t ih => simp [substVar2, Term.eval, ih]
  | add a b iha ihb => simp [substVar2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substVar2, Term.eval, iha, ihb]

/-- Check if `∃ y1 y2. (a = b ∧ c = d)` is UNSAT by substituting `x = t` when one eq defines `var 2`. -/
private def checkSubstXEx2ConjUnsat (a b c d : Term 2) : Bool :=
  let trySubst := fun (lhs rhs p q : Term 2) =>
    if lhs == .var ⟨2, by decide⟩ then
      match lowerDropVar2 rhs with
      | some rhs' => bivEqAlwaysFalse (substVar2 rhs' p) (substVar2 rhs' q)
      | none => false
    else false
  trySubst a b c d || trySubst b a c d || trySubst c d a b || trySubst d c a b

private theorem checkSubstXEx2ConjUnsat_helper (lhs rhs p q : Term 2)
    (h : (if lhs == .var ⟨2, by decide⟩ then
      match lowerDropVar2 rhs with
      | some rhs' => bivEqAlwaysFalse (substVar2 rhs' p) (substVar2 rhs' q)
      | none => false
    else false) = true) (x y1 y2 : Nat) :
    ¬ (lhs.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
         rhs.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ∧
       p.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
         q.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  split at h
  · rename_i hlhs
    simp only [beq_iff_eq] at hlhs; subst hlhs
    cases hr : lowerDropVar2 rhs with
    | none => rw [hr] at h; cases h
    | some rhs' =>
      rw [hr] at h
      intro ⟨hx, hpq⟩
      have hne := bivEqAlwaysFalse_sound _ _ h y1 y2
      rw [eval_substVar2, eval_substVar2] at hne
      have hrhs := eval_lowerDropVar2 rhs rhs' hr x y1 y2
      have hrx : rhs'.eval (extendEnv y2 (fun _ => y1)) = x := by rw [hrhs, ← hx]; rfl
      rw [hrx] at hne
      exact hne hpq
  · cases h

private theorem checkSubstXEx2ConjUnsat_sound (a b c d : Term 2)
    (h : checkSubstXEx2ConjUnsat a b c d = true) (x y1 y2 : Nat) :
    ¬ (a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
         b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ∧
       c.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
         d.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold checkSubstXEx2ConjUnsat at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((hc1 | hc2) | hc3) | hc4
  · exact checkSubstXEx2ConjUnsat_helper a b c d hc1 x y1 y2
  · intro ⟨h1, h2⟩; exact checkSubstXEx2ConjUnsat_helper b a c d hc2 x y1 y2 ⟨h1.symm, h2⟩
  · intro ⟨h1, h2⟩; exact checkSubstXEx2ConjUnsat_helper c d a b hc3 x y1 y2 ⟨h2, h1⟩
  · intro ⟨h1, h2⟩; exact checkSubstXEx2ConjUnsat_helper d c a b hc4 x y1 y2 ⟨h2.symm, h1⟩

/-! ### Monomial-Division Linear Solver for `∃y1. ¬∃y2 ∃y3. a = b` and `¬∃y1 ∃y2. a = b` -/

private def polyDivXPow : Nat → Poly → Option Poly
  | 0, p => some p
  | _, [] => some []
  | k + 1, c :: cs => if c == 0 then polyDivXPow k cs else none

private theorem eval_polyDivXPow (k : Nat) (p q : Poly) (h : polyDivXPow k p = some q) (x : Int) :
    Poly.eval p x = x ^ k * Poly.eval q x := by
  induction k generalizing p q with
  | zero => cases h; simp
  | succ k ih =>
    cases p with
    | nil => cases h; simp [Poly.eval]
    | cons c cs =>
      simp only [polyDivXPow] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have hcs := ih cs q h
        simp only [Poly.eval, hcs, pow_succ]; ring
      · cases h

private def bivDivMonom : Nat → Nat → BivPoly → Option BivPoly
  | _, 0, [] => some []
  | i, 0, p :: ps =>
      match polyDivXPow i p, bivDivMonom i 0 ps with
      | some p', some ps' => some (p' :: ps')
      | _, _ => none
  | _, _ + 1, [] => some []
  | i, j + 1, p :: ps =>
      if Poly.trim p == [] then bivDivMonom i j ps else none

private theorem eval_bivDivMonom (i j : Nat) (p q : BivPoly) (h : bivDivMonom i j p = some q)
    (x y : Int) :
    BivPoly.eval p x y = x ^ i * y ^ j * BivPoly.eval q x y := by
  induction j generalizing p q with
  | zero =>
    induction p generalizing q with
    | nil => cases h; simp [BivPoly.eval]
    | cons a as ihp =>
      simp only [bivDivMonom] at h
      cases ha' : polyDivXPow i a with
      | none => rw [ha'] at h; cases h
      | some a' =>
        cases has' : bivDivMonom i 0 as with
        | none => rw [ha', has'] at h; cases h
        | some as' =>
          rw [ha', has'] at h; cases h
          have h1 := eval_polyDivXPow i a a' ha' x
          have h2 := ihp as' has'
          simp only [BivPoly.eval, h1, h2, pow_zero, mul_one]; ring
  | succ j ih =>
    cases p with
    | nil => cases h; simp [BivPoly.eval]
    | cons a as =>
      simp only [bivDivMonom] at h
      split at h
      · rename_i ha; simp only [beq_iff_eq] at ha
        have ha0 : Poly.eval a x = 0 := by rw [← Poly.eval_trim, ha]; rfl
        have h2 := ih as q h
        simp only [BivPoly.eval, ha0, h2, pow_succ]; ring
      · cases h

private def polyExtractUnitMonom : Poly → Option (Nat × Int)
  | [] => none
  | c :: cs =>
    if c == 0 then
      (polyExtractUnitMonom cs).map (fun (i, s) => (i + 1, s))
    else if (c == 1 || c == -1) && Poly.trim cs == [] then
      some (0, c)
    else none

private theorem eval_polyExtractUnitMonom (p : Poly) (i : Nat) (s : Int)
    (h : polyExtractUnitMonom p = some (i, s)) (x : Int) :
    (s = 1 ∨ s = -1) ∧ Poly.eval p x = s * x ^ i := by
  induction p generalizing i s with
  | nil => cases h
  | cons c cs ih =>
    simp only [polyExtractUnitMonom] at h
    split at h
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', s'⟩, h', heq⟩ := h
      injection heq with hi hs; subst hi; subst hs
      have ⟨hs1, hcs⟩ := ih i' s' h'
      refine ⟨hs1, ?_⟩
      simp only [Poly.eval, hcs, pow_succ]; ring
    · split at h
      · rename_i _ hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        injection h with hpair; injection hpair with hi hs; subst hi; subst hs
        have hcs0 : Poly.eval cs x = 0 := by rw [← Poly.eval_trim, hcond.2]; rfl
        refine ⟨hcond.1, ?_⟩
        simp only [Poly.eval, hcs0, pow_zero]; omega
      · cases h

private def bivExtractUnitMonom : BivPoly → Option (Nat × Nat × Int)
  | [] => none
  | p :: ps =>
    if Poly.trim p == [] then
      (bivExtractUnitMonom ps).map (fun (i, j, s) => (i, j + 1, s))
    else if ps.all (fun q => Poly.trim q == []) then
      (polyExtractUnitMonom p).map (fun (i, s) => (i, 0, s))
    else none

private theorem biv_eval_zero_of_all_trim_nil (ps : BivPoly)
    (h : ps.all (fun q => Poly.trim q == []) = true) (x y : Int) :
    BivPoly.eval ps x y = 0 := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hq0 : Poly.eval q x = 0 := by rw [← Poly.eval_trim, h.1]; rfl
    simp [BivPoly.eval, hq0, ih h.2]

private theorem eval_bivExtractUnitMonom (p : BivPoly) (i j : Nat) (s : Int)
    (h : bivExtractUnitMonom p = some (i, j, s)) (x y : Int) :
    (s = 1 ∨ s = -1) ∧ BivPoly.eval p x y = s * x ^ i * y ^ j := by
  induction p generalizing i j s with
  | nil => cases h
  | cons a as ih =>
    simp only [bivExtractUnitMonom] at h
    split at h
    · rename_i ha; simp only [beq_iff_eq] at ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', j', s'⟩, h', heq⟩ := h
      injection heq with hi hrest; injection hrest with hj hs; subst hi; subst hj; subst hs
      have ha0 : Poly.eval a x = 0 := by rw [← Poly.eval_trim, ha]; rfl
      have ⟨hs1, has⟩ := ih i' j' s' h'
      refine ⟨hs1, ?_⟩
      simp only [BivPoly.eval, ha0, has, pow_succ]; ring
    · split at h
      · rename_i _ hall
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨i', s'⟩, h', heq⟩ := h
        injection heq with hi hrest; injection hrest with hj hs; subst hi; subst hj; subst hs
        have ⟨hs1, ha⟩ := eval_polyExtractUnitMonom a i' s' h' x
        have has0 := biv_eval_zero_of_all_trim_nil as hall x y
        refine ⟨hs1, ?_⟩
        simp only [BivPoly.eval, ha, has0, pow_zero]; ring
      · cases h

private def bivIsZero (p : BivPoly) : Bool :=
  p.all (fun q => Poly.trim q == [])

private theorem bivIsZero_sound (p : BivPoly) (h : bivIsZero p = true) (x y : Int) :
    BivPoly.eval p x y = 0 :=
  biv_eval_zero_of_all_trim_nil p h x y

private theorem tri_eval_zero_of_all_bivIsZero (ps : TriPoly)
    (h : ps.all bivIsZero = true) (x y1 y2 : Int) :
    triEval ps x y1 y2 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [triEval, bivIsZero_sound p h.1 x y1, ih h.2]

/-- Check if `∃ w : Nat, triEval diff x y1 w = 0` holds for ALL `(x, y1) : Nat × Nat`
    via monomial-division linear solving in `w`. -/
private def triLinearSolExists (diff : TriPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => bivIsZero c0
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then false
    else if bivIsZero c0 then true
    else
      match bivExtractUnitMonom c1 with
      | none => false
      | some (i, j, s) =>
        match bivDivMonom i j c0 with
        | none => false
        | some q =>
          let r := if s == 1 then BivPoly.neg q else q
          r.all Poly.allNonNeg

private theorem triLinearSolExists_sound (diff : TriPoly) (h : triLinearSolExists diff = true)
    (x y1 : Nat) : ∃ w : Nat, triEval diff (x : Int) (y1 : Int) (w : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [triLinearSolExists] at h
    exact ⟨0, by simp [triEval, bivIsZero_sound c0 h]⟩
  | c0 :: c1 :: rest =>
    simp only [triLinearSolExists] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ w : Int, triEval rest (x : Int) (y1 : Int) w = 0 :=
        fun w => tri_eval_zero_of_all_bivIsZero rest hrest (x : Int) (y1 : Int) w
      split at h
      · rename_i hc0
        exact ⟨0, by simp [triEval, bivIsZero_sound c0 hc0]⟩
      · cases hm : bivExtractUnitMonom c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, j, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : bivDivMonom i j c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_bivExtractUnitMonom c1 i j s hm (x : Int) (y1 : Int)
            have hc0 := eval_bivDivMonom i j c0 q hd (x : Int) (y1 : Int)
            set r := if s == 1 then BivPoly.neg q else q
            have hrnn : 0 ≤ BivPoly.eval r (x : Int) (y1 : Int) :=
              biv_eval_nonneg_of_all r h x y1
            refine ⟨(BivPoly.eval r (x : Int) (y1 : Int)).toNat, ?_⟩
            have htoNat : ((BivPoly.eval r (x : Int) (y1 : Int)).toNat : Int) =
                BivPoly.eval r (x : Int) (y1 : Int) := Int.toNat_of_nonneg hrnn
            simp only [triEval, hrest0, mul_zero, add_zero, htoNat, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : BivPoly.eval r (x : Int) (y1 : Int) = -BivPoly.eval q (x : Int) (y1 : Int) := by
                simp [r, BivPoly.eval_neg]
              rw [hr_eq]; ring
            · have hr_eq : BivPoly.eval r (x : Int) (y1 : Int) = BivPoly.eval q (x : Int) (y1 : Int) := by
                simp [r]
              rw [hr_eq]; ring

/-- Candidates for substituting one existential var (`y2` or `y3`) in `Term 3` (`(x, y1, y2, y3)`). -/
private def linEx2Cands : List (Term 2) :=
  [ .zero, .succ .zero, .succ (.succ .zero),
    .var ⟨1, by omega⟩, .var ⟨2, by omega⟩,
    .succ (.var ⟨1, by omega⟩), .succ (.var ⟨2, by omega⟩),
    .add (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩),
    .succ (.add (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) ]

/-- Check if `∀ x y1, ∃ y2 y3, a = b` via substituting `y2 := c` or `y3 := c` and linear-solving. -/
private def hasLinEx2Sol (a b : Term 3) : Bool :=
  linEx2Cands.any (fun c =>
    triLinearSolExists (triSub (termToTriPoly (substTermAt 1 (by omega) c a))
                               (termToTriPoly (substTermAt 1 (by omega) c b)))) ||
  linEx2Cands.any (fun c =>
    triLinearSolExists (triSub (termToTriPoly (subst0T c a))
                               (termToTriPoly (subst0T c b))))

private theorem hasLinEx2Sol_sound (a b : Term 3) (h : hasLinEx2Sol a b = true) (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold hasLinEx2Sol at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
  · obtain ⟨y3, hy3⟩ := triLinearSolExists_sound _ hc x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
      eval_substTermAt, eval_substTermAt] at hy3
    set y2 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
    have hinv : insEnv 1 (by omega) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩
      match iv with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    rw [hinv] at hy3
    exact ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · obtain ⟨y2, hy2⟩ := triLinearSolExists_sound _ hc x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
      eval_subst0T, eval_subst0T] at hy2
    exact ⟨y2, c.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
      Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩

/-- Check `∀ x y1, ∃ y2 y3, a = b` with 2×2 `(x=0/≥1) × (y1=0/≥1)` case split. -/
private def hasLinEx2SolSplit (a b : Term 3) : Bool :=
  hasLinEx2Sol a b ||
  (let a0 := zeroVarAtTerm 3 a; let b0 := zeroVarAtTerm 3 b
   let a1 := shiftVarAtTerm 3 a; let b1 := shiftVarAtTerm 3 b
   (hasLinEx2Sol a0 b0 ||
    (hasLinEx2Sol (zeroVarAtTerm 2 a0) (zeroVarAtTerm 2 b0) &&
     hasLinEx2Sol (shiftVarAtTerm 2 a0) (shiftVarAtTerm 2 b0))) &&
   (hasLinEx2Sol a1 b1 ||
    (hasLinEx2Sol (zeroVarAtTerm 2 a1) (zeroVarAtTerm 2 b1) &&
     hasLinEx2Sol (shiftVarAtTerm 2 a1) (shiftVarAtTerm 2 b1))))

private theorem hasLinEx2Sol_splitY1 (a b : Term 3)
    (h : (hasLinEx2Sol a b ||
      (hasLinEx2Sol (zeroVarAtTerm 2 a) (zeroVarAtTerm 2 b) &&
       hasLinEx2Sol (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b))) = true) (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h1 | ⟨h0, hs⟩
  · exact hasLinEx2Sol_sound a b h1 x y1
  · cases y1 with
    | zero =>
      obtain ⟨y2, y3, heq⟩ := hasLinEx2Sol_sound _ _ h0 x 0
      rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
        zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at heq
      exact ⟨y2, y3, heq⟩
    | succ y1' =>
      obtain ⟨y2, y3, heq⟩ := hasLinEx2Sol_sound _ _ hs x y1'
      rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
        shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at heq
      exact ⟨y2, y3, heq⟩

private theorem hasLinEx2SolSplit_sound (a b : Term 3) (h : hasLinEx2SolSplit a b = true)
    (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold hasLinEx2SolSplit at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact hasLinEx2Sol_sound a b h1 x y1
  · rcases (Bool.and_eq_true _ _).mp h2 with ⟨hx0, hxs⟩
    cases x with
    | zero =>
      obtain ⟨y2, y3, heq⟩ := hasLinEx2Sol_splitY1 (zeroVarAtTerm 3 a) (zeroVarAtTerm 3 b) hx0 0 y1
      rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
        zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at heq
      have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
        funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
      rw [hfe] at heq; exact ⟨y2, y3, heq⟩
    | succ x' =>
      obtain ⟨y2, y3, heq⟩ := hasLinEx2Sol_splitY1 (shiftVarAtTerm 3 a) (shiftVarAtTerm 3 b) hxs x' y1
      rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
        shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend] at heq
      have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
        funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
      rw [hfe] at heq; exact ⟨y2, y3, heq⟩

/-- 1D Monomial-division linear solver for `BivPoly` (`∃ y : Nat, BivPoly.eval diff x y = 0`). -/
private def bivLinearSolExists (diff : BivPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => Poly.trim c0 == []
  | c0 :: c1 :: rest =>
    if !rest.all (fun q => Poly.trim q == []) then false
    else if Poly.trim c0 == [] then true
    else
      match polyExtractUnitMonom c1 with
      | none => false
      | some (i, s) =>
        match polyDivXPow i c0 with
        | none => false
        | some q =>
          let r := if s == 1 then Poly.neg q else q
          Poly.allNonNeg r

private theorem bivLinearSolExists_sound (diff : BivPoly) (h : bivLinearSolExists diff = true)
    (x : Nat) : ∃ y : Nat, BivPoly.eval diff (x : Int) (y : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [bivLinearSolExists, beq_iff_eq] at h
    have hc0 : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, h]; rfl
    exact ⟨0, by simp [BivPoly.eval, hc0]⟩
  | c0 :: c1 :: rest =>
    simp only [bivLinearSolExists] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ y : Int, BivPoly.eval rest (x : Int) y = 0 :=
        fun y => biv_eval_zero_of_all_trim_nil rest hrest (x : Int) y
      split at h
      · rename_i hc0; simp only [beq_iff_eq] at hc0
        have hc0' : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, hc0]; rfl
        exact ⟨0, by simp [BivPoly.eval, hc0']⟩
      · cases hm : polyExtractUnitMonom c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : polyDivXPow i c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_polyExtractUnitMonom c1 i s hm (x : Int)
            have hc0 := eval_polyDivXPow i c0 q hd (x : Int)
            set r := if s == 1 then Poly.neg q else q
            have hrnn : 0 ≤ Poly.eval r (x : Int) := poly_eval_nonneg_of_allNonNeg r h x
            refine ⟨(Poly.eval r (x : Int)).toNat, ?_⟩
            have htoNat : ((Poly.eval r (x : Int)).toNat : Int) = Poly.eval r (x : Int) :=
              Int.toNat_of_nonneg hrnn
            simp only [BivPoly.eval, hrest0, mul_zero, add_zero, htoNat, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : Poly.eval r (x : Int) = -Poly.eval q (x : Int) := by
                simp [r, Poly.eval_neg]
              rw [hr_eq]; ring
            · have hr_eq : Poly.eval r (x : Int) = Poly.eval q (x : Int) := by simp [r]
              rw [hr_eq]; ring

private def linEx1Cands : List (Term 1) :=
  [ .zero, .succ .zero, .succ (.succ .zero),
    .var ⟨1, by omega⟩, .succ (.var ⟨1, by omega⟩) ]

/-- Check if `∀ x, ∃ y1 y2, a = b` (`Term 2`) via substituting `y1 := c` or `y2 := c` and linear-solving. -/
private def hasLinNotEx2Sol (a b : Term 2) : Bool :=
  linEx1Cands.any (fun c =>
    bivLinearSolExists (BivPoly.sub (substTermAt 1 (by omega) c a).toBivPoly
                                    (substTermAt 1 (by omega) c b).toBivPoly)) ||
  linEx1Cands.any (fun c =>
    bivLinearSolExists (BivPoly.sub (subst0T c a).toBivPoly
                                    (subst0T c b).toBivPoly))

private theorem hasLinNotEx2Sol_sound (a b : Term 2) (h : hasLinNotEx2Sol a b = true) (x : Nat) :
    ∃ y1 y2 : Nat,
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  unfold hasLinNotEx2Sol at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
  · obtain ⟨y2, hy2⟩ := bivLinearSolExists_sound _ hc x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
      eval_substTermAt, eval_substTermAt] at hy2
    set y1 := c.eval (extendEnv y2 (fun _ : Fin 1 => x))
    have hinv : insEnv 1 (by omega) y1 (extendEnv y2 (fun _ : Fin 1 => x)) =
        extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
      rw [insEnv_succ_extend 0 (Nat.zero_le 0), insEnv_zero]
    rw [hinv] at hy2
    exact ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · obtain ⟨y1, hy1⟩ := bivLinearSolExists_sound _ hc x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
      eval_subst0T, eval_subst0T] at hy1
    exact ⟨y1, c.eval (extendEnv y1 (fun _ : Fin 1 => x)), Int.ofNat.inj (Int.sub_eq_zero.mp hy1)⟩

private def shiftVarAtTermN {d : Nat} (k : Nat) : Nat → Term d → Term d
  | 0, t => t
  | n + 1, t => shiftVarAtTermN k n (shiftVarAtTerm k t)

private theorem eval_shiftVarAtTermN_2 (n : Nat) (t : Term 2) (x y1 y2 : Nat) :
    (shiftVarAtTermN 2 n t).eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv y2 (extendEnv y1 (fun _ => x + n))) := by
  induction n generalizing t x with
  | zero => simp [shiftVarAtTermN]
  | succ n ih =>
    simp only [shiftVarAtTermN]
    rw [ih, eval_shiftVarAtTerm, shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend]
    have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x + n) = (fun _ : Fin 1 => x + (n + 1)) := by
      funext ⟨iv, hi⟩; cases iv with | zero => simp [shiftVarAtEnv]; omega | succ _ => omega
    rw [hfe]

/-- Iteration 9 unified decider covering:
    - `∃¬∃(¬EQ∧¬EQ)` & `¬∃(¬EQ∧¬EQ)` (nonzero-coeff disjunction)
    - `¬∃∃¬∃¬EQ` (fixed-`x` nonzero-coeff witness)
    - `∃(¬EQ∧EQ)` / `∃(EQ∧¬EQ)` / `∃∃(¬EQ∧EQ)` / `∃∃(EQ∧¬EQ)` (`< / >` case split)
    - `∃∃(EQ∧EQ)` (`x = t` substitution)
    - `∃¬∃∃EQ` (monomial-division linear-solve + 2×2 `0/≥1` split)
    - `¬∃∃EQ` (monomial-division linear-solve + `x ≥ B` shift) -/
private def verdictSize15Iter9 : Formula 0 → Verdict
  | .ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))))) =>
    if triHasNonZeroCoeff (triSub (termToTriPoly a1) (termToTriPoly b1)) &&
       triHasNonZeroCoeff (triSub (termToTriPoly a2) (termToTriPoly b2)) then .unsat
    else .unknown
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) =>
    match findNatOpt 5 (fun x =>
      triHasNonZeroCoeff (triSub (termToTriPolyAt (fun _ => x) a)
                                 (termToTriPolyAt (fun _ => x) b))) with
    | some x => .witness x
    | none => .unknown
  | .ex (.and (.not (.eq a b)) (.eq c d)) =>
    if checkExNotEqAndEqUnsat a b c d then .unsat else .unknown
  | .ex (.and (.eq c d) (.not (.eq a b))) =>
    if checkExNotEqAndEqUnsat a b c d then .unsat else .unknown
  | .ex (.ex (.and (.not (.eq a b)) (.eq c d))) =>
    if checkExExNotEqAndEqUnsat a b c d then .unsat else .unknown
  | .ex (.ex (.and (.eq c d) (.not (.eq a b)))) =>
    if checkExExNotEqAndEqUnsat a b c d then .unsat else .unknown
  | .ex (.ex (.and (.eq a b) (.eq c d))) =>
    if checkSubstXEx2ConjUnsat a b c d then .unsat else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if hasLinEx2SolSplit a b then .unsat else .unknown
  | .not (.ex (.ex (.eq a b))) =>
    match findNatOpt 5 (fun k => hasLinNotEx2Sol (shiftVarAtTermN 2 k a) (shiftVarAtTermN 2 k b)) with
    | some 0 => .unsat
    | some (k + 1) => .allLe k
    | none => .unknown
  | _ => .unknown

private theorem verdictSize15Iter9_sound (φ : Formula 0) : (verdictSize15Iter9 φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | and p q =>
          cases p with
          | not p1 =>
            cases p1 with
            | eq a1 b1 =>
              cases q with
              | not q1 =>
                cases q1 with
                | eq a2 b2 =>
                  simp only [verdictSize15Iter9]
                  split
                  · rename_i hc
                    simp only [Bool.and_eq_true] at hc
                    intro x ⟨y1, hno⟩
                    obtain ⟨y2, hne1, hne2⟩ :=
                      exists_nat_both_ne_of_triHasNonZeroCoeff a1 b1 a2 b2 hc.1 hc.2 x y1
                    exact hno ⟨y2, hne1, hne2⟩
                  · trivial
                | _ => trivial
              | _ => trivial
            | _ => trivial
          | _ => trivial
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictSize15Iter9]
            split
            · rename_i hc
              intro x ⟨y1, hno⟩
              obtain ⟨y2, y3, heq⟩ := hasLinEx2SolSplit_sound a b hc x y1
              exact hno ⟨y2, y3, heq⟩
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | and p q =>
      cases p with
      | not p1 =>
        cases p1 with
        | eq a b =>
          cases q with
          | eq c d =>
            simp only [verdictSize15Iter9]
            split
            · rename_i hc
              intro x ⟨y, h⟩
              exact checkExNotEqAndEqUnsat_sound a b c d hc x y h
            · trivial
          | _ => trivial
        | _ => trivial
      | eq c d =>
        cases q with
        | not q1 =>
          cases q1 with
          | eq a b =>
            simp only [verdictSize15Iter9]
            split
            · rename_i hc
              intro x ⟨y, h1, h2⟩
              exact checkExNotEqAndEqUnsat_sound a b c d hc x y ⟨h2, h1⟩
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | ex g =>
      cases g with
      | and p q =>
        cases p with
        | not p1 =>
          cases p1 with
          | eq a b =>
            cases q with
            | eq c d =>
              simp only [verdictSize15Iter9]
              split
              · rename_i hc
                intro x ⟨y1, y2, h⟩
                exact checkExExNotEqAndEqUnsat_sound a b c d hc x y1 y2 h
              · trivial
            | _ => trivial
          | _ => trivial
        | eq a b =>
          cases q with
          | not q1 =>
            cases q1 with
            | eq c d =>
              simp only [verdictSize15Iter9]
              split
              · rename_i hc
                intro x ⟨y1, y2, h1, h2⟩
                exact checkExExNotEqAndEqUnsat_sound c d a b hc x y1 y2 ⟨h2, h1⟩
              · trivial
            | _ => trivial
          | eq c d =>
            simp only [verdictSize15Iter9]
            split
            · rename_i hc
              intro x ⟨y1, y2, h⟩
              exact checkSubstXEx2ConjUnsat_sound a b c d hc x y1 y2 h
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | ex h =>
        cases h with
        | not i =>
          cases i with
          | ex j =>
            cases j with
            | not k =>
              cases k with
              | eq a b =>
                simp only [verdictSize15Iter9]
                cases hf : findNatOpt 5 _ with
                | none => trivial
                | some x =>
                  have hx := findNatOpt_sound _ _ hf
                  intro ⟨y1, y2, hno⟩
                  obtain ⟨y3, hne⟩ := exists_nat_ne_of_triHasNonZeroCoeff (fun _ => x) a b hx y1 y2
                  exact hno ⟨y3, hne⟩
              | _ => trivial
            | _ => trivial
          | _ => trivial
        | eq a b =>
          simp only [verdictSize15Iter9]
          cases hf : findNatOpt 5 _ with
          | none => trivial
          | some k =>
            have hk := findNatOpt_sound _ _ hf
            cases k with
            | zero =>
              intro x hno
              obtain ⟨y1, y2, heq⟩ := hasLinNotEx2Sol_sound _ _ hk x
              rw [eval_shiftVarAtTermN_2, eval_shiftVarAtTermN_2] at heq
              exact hno ⟨y1, y2, heq⟩
            | succ k' =>
              intro x hno
              by_contra hgt
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le hgt)
              obtain ⟨y1, y2, heq⟩ := hasLinNotEx2Sol_sound _ _ hk d
              rw [eval_shiftVarAtTermN_2, eval_shiftVarAtTermN_2] at heq
              have hxe : d + (k' + 1) = x := by omega
              rw [hxe] at heq
              exact hno ⟨y1, y2, heq⟩
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## 16. Iteration 10: QuadPoly Linear-Solve (`∃∃¬∃EQ`), `∃∃¬∃¬EQ` Diff-Elim, `¬∃¬∃∃EQ` Inst, Opposite-Sign `∃¬∃∃EQ`, Fixed-`x` Linear `¬∃¬∃EQ` -/

private abbrev QuadPoly := List TriPoly

private def quadEval : QuadPoly → Int → Int → Int → Int → Int
  | [], _, _, _, _ => 0
  | p :: ps, x, y1, y2, y3 => triEval p x y1 y2 + y3 * quadEval ps x y1 y2 y3

private def quadAdd : QuadPoly → QuadPoly → QuadPoly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => triAdd a b :: quadAdd ps qs

private def quadNeg : QuadPoly → QuadPoly
  | [] => []
  | p :: ps => triNeg p :: quadNeg ps

private def quadSub (p q : QuadPoly) : QuadPoly :=
  quadAdd p (quadNeg q)

private def quadScaleTri (c : TriPoly) : QuadPoly → QuadPoly
  | [] => []
  | p :: ps => triMul c p :: quadScaleTri c ps

private def quadMul : QuadPoly → QuadPoly → QuadPoly
  | [], _ => []
  | a :: ps, q => quadAdd (quadScaleTri a q) ([] :: quadMul ps q)

private theorem quadEval_add (p q : QuadPoly) (x y1 y2 y3 : Int) :
    quadEval (quadAdd p q) x y1 y2 y3 = quadEval p x y1 y2 y3 + quadEval q x y1 y2 y3 := by
  induction p generalizing q with
  | nil => simp [quadAdd, quadEval]
  | cons a ps ih =>
    cases q with
    | nil => simp [quadAdd, quadEval]
    | cons b qs =>
      simp only [quadAdd, quadEval, triEval_add, ih qs, Int.mul_add]; omega

private theorem quadEval_neg (p : QuadPoly) (x y1 y2 y3 : Int) :
    quadEval (quadNeg p) x y1 y2 y3 = -quadEval p x y1 y2 y3 := by
  induction p with
  | nil => simp [quadNeg, quadEval]
  | cons a ps ih =>
    simp only [quadNeg, quadEval, triEval_neg, ih, Int.mul_neg]; omega

private theorem quadEval_sub (p q : QuadPoly) (x y1 y2 y3 : Int) :
    quadEval (quadSub p q) x y1 y2 y3 = quadEval p x y1 y2 y3 - quadEval q x y1 y2 y3 := by
  simp only [quadSub, quadEval_add, quadEval_neg]; omega

private theorem quadEval_scaleTri (c : TriPoly) (p : QuadPoly) (x y1 y2 y3 : Int) :
    quadEval (quadScaleTri c p) x y1 y2 y3 = triEval c x y1 y2 * quadEval p x y1 y2 y3 := by
  induction p with
  | nil => simp [quadScaleTri, quadEval]
  | cons a ps ih =>
    simp only [quadScaleTri, quadEval, triEval_mul, ih]; ring

private theorem quadEval_mul (p q : QuadPoly) (x y1 y2 y3 : Int) :
    quadEval (quadMul p q) x y1 y2 y3 = quadEval p x y1 y2 y3 * quadEval q x y1 y2 y3 := by
  induction p with
  | nil => simp [quadMul, quadEval]
  | cons a ps ih =>
    simp only [quadMul, quadEval_add, quadEval_scaleTri, quadEval, triEval, ih]; ring

private def termToQuadPoly : Term 3 → QuadPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [[[1]]]]
  | .var ⟨1, _⟩ => [[[], [[1]]]]
  | .var ⟨2, _⟩ => [[[[], [1]]]]
  | .var ⟨3, _⟩ => [[[[0, 1]]]]
  | .succ t => quadAdd (termToQuadPoly t) [[[[1]]]]
  | .add a b => quadAdd (termToQuadPoly a) (termToQuadPoly b)
  | .mul a b => quadMul (termToQuadPoly a) (termToQuadPoly b)

private theorem eval_termToQuadPoly (t : Term 3) (x y1 y2 y3 : Nat) :
    quadEval (termToQuadPoly t) (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) =
    (t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => simp [termToQuadPoly, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1 => simp [termToQuadPoly, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 2 => simp [termToQuadPoly, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 3 => simp [termToQuadPoly, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [termToQuadPoly, quadEval_add, ih, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval]
    omega
  | add a b iha ihb =>
    simp only [termToQuadPoly, quadEval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termToQuadPoly, quadEval_mul, iha, ihb, Term.eval]; push_cast; ring

private def triDivMonom : Nat → Nat → Nat → TriPoly → Option TriPoly
  | _, _, 0, [] => some []
  | i, j, 0, p :: ps =>
      match bivDivMonom i j p, triDivMonom i j 0 ps with
      | some p', some ps' => some (p' :: ps')
      | _, _ => none
  | _, _, _ + 1, [] => some []
  | i, j, k + 1, p :: ps =>
      if bivIsZero p then triDivMonom i j k ps else none

private theorem eval_triDivMonom (i j k : Nat) (p q : TriPoly) (h : triDivMonom i j k p = some q)
    (x y1 y2 : Int) :
    triEval p x y1 y2 = x ^ i * y1 ^ j * y2 ^ k * triEval q x y1 y2 := by
  induction k generalizing p q with
  | zero =>
    induction p generalizing q with
    | nil => cases h; simp [triEval]
    | cons a as ihp =>
      simp only [triDivMonom] at h
      cases ha' : bivDivMonom i j a with
      | none => rw [ha'] at h; cases h
      | some a' =>
        cases has' : triDivMonom i j 0 as with
        | none => rw [ha', has'] at h; cases h
        | some as' =>
          rw [ha', has'] at h; cases h
          have h1 := eval_bivDivMonom i j a a' ha' x y1
          have h2 := ihp as' has'
          simp only [triEval, h1, h2, pow_zero, mul_one]; ring
  | succ k ih =>
    cases p with
    | nil => cases h; simp [triEval]
    | cons a as =>
      simp only [triDivMonom] at h
      split at h
      · rename_i ha
        have ha0 := bivIsZero_sound a ha x y1
        have h2 := ih as q h
        simp only [triEval, ha0, h2, pow_succ]; ring
      · cases h

private def triExtractUnitMonom : TriPoly → Option (Nat × Nat × Nat × Int)
  | [] => none
  | p :: ps =>
    if bivIsZero p then
      (triExtractUnitMonom ps).map (fun (i, j, k, s) => (i, j, k + 1, s))
    else if ps.all bivIsZero then
      (bivExtractUnitMonom p).map (fun (i, j, s) => (i, j, 0, s))
    else none

private theorem eval_triExtractUnitMonom (p : TriPoly) (i j k : Nat) (s : Int)
    (h : triExtractUnitMonom p = some (i, j, k, s)) (x y1 y2 : Int) :
    (s = 1 ∨ s = -1) ∧ triEval p x y1 y2 = s * x ^ i * y1 ^ j * y2 ^ k := by
  induction p generalizing i j k s with
  | nil => cases h
  | cons a as ih =>
    simp only [triExtractUnitMonom] at h
    split at h
    · rename_i ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', j', k', s'⟩, h', heq⟩ := h
      injection heq with hi h1; injection h1 with hj h2; injection h2 with hk hs
      subst hi; subst hj; subst hk; subst hs
      have ha0 := bivIsZero_sound a ha x y1
      have ⟨hs1, has⟩ := ih i' j' k' s' h'
      refine ⟨hs1, ?_⟩
      simp only [triEval, ha0, has, pow_succ]; ring
    · split at h
      · rename_i _ hall
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨i', j', s'⟩, h', heq⟩ := h
        injection heq with hi h1; injection h1 with hj h2; injection h2 with hk hs
        subst hi; subst hj; subst hk; subst hs
        have ⟨hs1, ha⟩ := eval_bivExtractUnitMonom a i' j' s' h' x y1
        have has0 := tri_eval_zero_of_all_bivIsZero as hall x y1 y2
        refine ⟨hs1, ?_⟩
        simp only [triEval, ha, has0, pow_zero]; ring
      · cases h

private def triIsZero (p : TriPoly) : Bool := p.all bivIsZero

private theorem triIsZero_sound (p : TriPoly) (h : triIsZero p = true) (x y1 y2 : Int) :
    triEval p x y1 y2 = 0 :=
  tri_eval_zero_of_all_bivIsZero p h x y1 y2

private theorem quad_eval_zero_of_all_triIsZero (ps : QuadPoly)
    (h : ps.all triIsZero = true) (x y1 y2 y3 : Int) :
    quadEval ps x y1 y2 y3 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [quadEval, triIsZero_sound p h.1 x y1 y2, ih h.2]

private def triAllNonNeg (p : TriPoly) : Bool :=
  p.all (fun b => b.all Poly.allNonNeg)

private theorem tri_eval_nonneg_of_all (p : TriPoly) (h : triAllNonNeg p = true) (x y1 y2 : Nat) :
    0 ≤ triEval p (x : Int) (y1 : Int) (y2 : Int) := by
  induction p with
  | nil => simp [triEval]
  | cons b ps ih =>
    simp only [triAllNonNeg, List.all_cons, Bool.and_eq_true] at h
    have hb := biv_eval_nonneg_of_all b h.1 x y1
    have hps := ih h.2
    simp only [triEval]
    have hmul : 0 ≤ (y2 : Int) * triEval ps (x : Int) (y1 : Int) (y2 : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y2) hps
    omega

/-- Monomial-division linear solver for `∃ y3 : Nat, quadEval diff x y1 y2 y3 = 0`. -/
private def quadLinearSolExists (diff : QuadPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => triIsZero c0
  | c0 :: c1 :: rest =>
    if !rest.all triIsZero then false
    else if triIsZero c0 then true
    else
      match triExtractUnitMonom c1 with
      | none => false
      | some (i, j, k, s) =>
        match triDivMonom i j k c0 with
        | none => false
        | some q =>
          let r := if s == 1 then triNeg q else q
          triAllNonNeg r

private theorem quadLinearSolExists_sound (diff : QuadPoly) (h : quadLinearSolExists diff = true)
    (x y1 y2 : Nat) : ∃ y3 : Nat, quadEval diff (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [quadLinearSolExists] at h
    exact ⟨0, by simp [quadEval, triIsZero_sound c0 h]⟩
  | c0 :: c1 :: rest =>
    simp only [quadLinearSolExists] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ y3 : Int, quadEval rest (x : Int) (y1 : Int) (y2 : Int) y3 = 0 :=
        fun y3 => quad_eval_zero_of_all_triIsZero rest hrest (x : Int) (y1 : Int) (y2 : Int) y3
      split at h
      · rename_i hc0
        exact ⟨0, by simp [quadEval, triIsZero_sound c0 hc0]⟩
      · cases hm : triExtractUnitMonom c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, j, k, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : triDivMonom i j k c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_triExtractUnitMonom c1 i j k s hm (x : Int) (y1 : Int) (y2 : Int)
            have hc0 := eval_triDivMonom i j k c0 q hd (x : Int) (y1 : Int) (y2 : Int)
            set r := if s == 1 then triNeg q else q
            have hrnn : 0 ≤ triEval r (x : Int) (y1 : Int) (y2 : Int) :=
              tri_eval_nonneg_of_all r h x y1 y2
            refine ⟨(triEval r (x : Int) (y1 : Int) (y2 : Int)).toNat, ?_⟩
            have htoNat : ((triEval r (x : Int) (y1 : Int) (y2 : Int)).toNat : Int) =
                triEval r (x : Int) (y1 : Int) (y2 : Int) := Int.toNat_of_nonneg hrnn
            simp only [quadEval, hrest0, mul_zero, add_zero, htoNat, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : triEval r (x : Int) (y1 : Int) (y2 : Int) =
                  -triEval q (x : Int) (y1 : Int) (y2 : Int) := by simp [r, triEval_neg]
              rw [hr_eq]; ring
            · have hr_eq : triEval r (x : Int) (y1 : Int) (y2 : Int) =
                  triEval q (x : Int) (y1 : Int) (y2 : Int) := by simp [r]
              rw [hr_eq]; ring

/-- Opposite-sign linear pair for `∃ y2 y3, a = b`:
    if `a[y2:=0] - b[y2:=0] = ±(y3 - R)` AND `a[y3:=0] - b[y3:=0] = ±(y2 + R)`,
    then for every `(x, y1)` either `R ≥ 0` (`y2=0, y3=R`) or `R < 0` (`y3=0, y2=-R`)! -/
private def extractSimpleLinTri (diff : TriPoly) : Option BivPoly :=
  match diff with
  | [c0, c1] =>
    if bivIsZero (BivPoly.sub c1 [[1]]) then some (BivPoly.neg c0)
    else if bivIsZero (BivPoly.add c1 [[1]]) then some c0
    else none
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then none
    else if bivIsZero (BivPoly.sub c1 [[1]]) then some (BivPoly.neg c0)
    else if bivIsZero (BivPoly.add c1 [[1]]) then some c0
    else none
  | _ => none

private theorem extractSimpleLinTri_sound (diff : TriPoly) (R : BivPoly)
    (h : extractSimpleLinTri diff = some R) (x y1 : Nat) (hnn : 0 ≤ BivPoly.eval R (x : Int) (y1 : Int)) :
    ∃ w : Nat, triEval diff (x : Int) (y1 : Int) (w : Int) = 0 := by
  refine ⟨(BivPoly.eval R (x : Int) (y1 : Int)).toNat, ?_⟩
  have htoNat : ((BivPoly.eval R (x : Int) (y1 : Int)).toNat : Int) =
      BivPoly.eval R (x : Int) (y1 : Int) := Int.toNat_of_nonneg hnn
  rw [htoNat]
  match diff with
  | [] | [_] => simp [extractSimpleLinTri] at h
  | [c0, c1] =>
    simp only [extractSimpleLinTri] at h
    split at h
    · rename_i hc1; injection h with hR; subst hR
      have h1 := bivIsZero_sound _ hc1 (x : Int) (y1 : Int)
      simp only [BivPoly.eval_sub, BivPoly.eval, Poly.eval] at h1
      have hc1' : BivPoly.eval c1 (x : Int) (y1 : Int) = 1 := by omega
      simp only [triEval, hc1', BivPoly.eval_neg]; ring
    · split at h
      · rename_i _ hc1; injection h with hR; subst hR
        have h1 := bivIsZero_sound _ hc1 (x : Int) (y1 : Int)
        simp only [BivPoly.eval_add, BivPoly.eval, Poly.eval] at h1
        have hc1' : BivPoly.eval c1 (x : Int) (y1 : Int) = -1 := by omega
        simp only [triEval, hc1']; ring
      · cases h
  | c0 :: c1 :: c2 :: rest =>
    simp only [extractSimpleLinTri] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hr0 := tri_eval_zero_of_all_bivIsZero (c2 :: rest) hrest (x : Int) (y1 : Int)
        (BivPoly.eval R (x : Int) (y1 : Int))
      split at h
      · rename_i hc1; injection h with hR; subst hR
        have h1 := bivIsZero_sound _ hc1 (x : Int) (y1 : Int)
        simp only [BivPoly.eval_sub, BivPoly.eval, Poly.eval] at h1
        have hc1' : BivPoly.eval c1 (x : Int) (y1 : Int) = 1 := by omega
        simp only [triEval, hc1', BivPoly.eval_neg] at hr0 ⊢
        rw [hr0]; ring
      · split at h
        · rename_i _ hc1; injection h with hR; subst hR
          have h1 := bivIsZero_sound _ hc1 (x : Int) (y1 : Int)
          simp only [BivPoly.eval_add, BivPoly.eval, Poly.eval] at h1
          have hc1' : BivPoly.eval c1 (x : Int) (y1 : Int) = -1 := by omega
          simp only [triEval, hc1'] at hr0 ⊢
          rw [hr0]; ring
        · cases h

private def hasOppSignEx2Sol (a b : Term 3) : Bool :=
  let dY3 := triSub (termToTriPoly (substTermAt 1 (by omega) .zero a))
                    (termToTriPoly (substTermAt 1 (by omega) .zero b))
  let dY2 := triSub (termToTriPoly (subst0T .zero a))
                    (termToTriPoly (subst0T .zero b))
  match extractSimpleLinTri dY3, extractSimpleLinTri dY2 with
  | some r1, some r2 => bivIsZero (BivPoly.add r1 r2)
  | _, _ => false

private theorem hasOppSignEx2Sol_sound (a b : Term 3) (h : hasOppSignEx2Sol a b = true) (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold hasOppSignEx2Sol at h
  dsimp only at h
  cases h1 : extractSimpleLinTri _ with
  | none => rw [h1] at h; cases h
  | some r1 =>
    cases h2 : extractSimpleLinTri _ with
    | none => rw [h1, h2] at h; cases h
    | some r2 =>
      rw [h1, h2] at h
      have hsum := bivIsZero_sound _ h (x : Int) (y1 : Int)
      rw [BivPoly.eval_add] at hsum
      by_cases hnn : 0 ≤ BivPoly.eval r1 (x : Int) (y1 : Int)
      · obtain ⟨y3, hy3⟩ := extractSimpleLinTri_sound _ r1 h1 x y1 hnn
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_substTermAt, eval_substTermAt] at hy3
        have hinv : insEnv 1 (by omega) (Term.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) Term.zero)
            (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
            extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x))) := by
          funext ⟨iv, hi⟩; match iv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
        rw [hinv] at hy3
        exact ⟨0, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
      · have hnn2 : 0 ≤ BivPoly.eval r2 (x : Int) (y1 : Int) := by omega
        obtain ⟨y2, hy2⟩ := extractSimpleLinTri_sound _ r2 h2 x y1 hnn2
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_subst0T, eval_subst0T] at hy2
        exact ⟨y2, 0, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩

/-- Check if `∃ y1 y2. ∀ y3. a = b` is UNSAT via `y3 = 0` vs `y3 = 1` difference forcing a var to 0. -/
private def checkExExForallEqUnsat (a b : Term 3) : Bool :=
  let a0 := subst0T .zero a; let b0 := subst0T .zero b
  let a1 := subst0T (.succ .zero) a; let b1 := subst0T (.succ .zero) b
  let d0 := triSub (termToTriPoly a0) (termToTriPoly b0)
  let d1 := triSub (triSub (termToTriPoly a1) (termToTriPoly b1)) d0
  -- If d1 = ±var_k, then var_k = 0 is forced; check d0[var_k := 0] has no Nat solution!
  let checkForce (target : TriPoly) (a0' b0' : Term 2) : Bool :=
    (triIsZero (triSub d1 target) || triIsZero (triAdd d1 target)) &&
    triEitherPos a0' b0'
  -- var 2 = x, var 1 = y1, var 0 = y2 in Term 2
  checkForce [[[0, 1]]] (zeroVarAtTerm 2 a0) (zeroVarAtTerm 2 b0) ||
  checkForce [[[], [1]]] (zeroVarAtTerm 1 a0) (zeroVarAtTerm 1 b0) ||
  checkForce [[], [[1]]] (zeroVarAtTerm 0 a0) (zeroVarAtTerm 0 b0) ||
  -- d1 = ±(y1 + x) forces both y1 = 0 and x = 0
  checkForce [[[0, 1], [1]]] (zeroVarAtTerm 1 (zeroVarAtTerm 2 a0)) (zeroVarAtTerm 1 (zeroVarAtTerm 2 b0)) ||
  -- Also check mod-2 on forced zero var (e.g. y1 = 0 leaves 2*y2 = 1)
  ((triIsZero (triSub d1 [[[], [1]]]) || triIsZero (triAdd d1 [[[], [1]]])) &&
   bivEqAlwaysFalse (substTermAt 1 (by omega) .zero a0) (substTermAt 1 (by omega) .zero b0)) ||
  ((triIsZero (triSub d1 [[], [[1]]]) || triIsZero (triAdd d1 [[], [[1]]])) &&
   bivEqAlwaysFalse (subst0T .zero a0) (subst0T .zero b0))

private theorem checkExExForallEqUnsat_sound (a b : Term 3)
    (h : checkExExForallEqUnsat a b = true) (x y1 y2 : Nat) :
    ¬ (∀ y3 : Nat,
        a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
        b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
  intro hall
  have h0 := hall 0
  have h1 := hall 1
  set a0 := subst0T .zero a; set b0 := subst0T .zero b
  set a1 := subst0T (.succ .zero) a; set b1 := subst0T (.succ .zero) b
  have ha0b0 : a0.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      b0.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
    simp only [a0, b0, eval_subst0T]; exact h0
  have ha1b1 : a1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      b1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
    simp only [a1, b1, eval_subst0T]; exact h1
  have hd1z : triEval (triSub (triSub (termToTriPoly a1) (termToTriPoly b1))
      (triSub (termToTriPoly a0) (termToTriPoly b0))) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
    simp only [triEval_sub, eval_termToTriPoly, ha0b0, ha1b1]; ring
  unfold checkExExForallEqUnsat at h
  dsimp only at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((((⟨hfx, hpos⟩ | ⟨hfy1, hpos⟩) | ⟨hfy2, hpos⟩) | ⟨hfxy, hpos⟩) | ⟨hfy1, hmod⟩) | ⟨hfy2, hmod⟩)
  · have hx0 : x = 0 := by
      rcases hfx with hs | ha
      · have hz := triIsZero_sound _ hs (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_sub, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
      · have hz := triIsZero_sound _ ha (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_add, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
    subst hx0
    have hne := triEitherPos_sound _ _ hpos 0 y1 y2
    rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
      zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at hne
    have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
      funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
    rw [hfe] at hne; exact hne ha0b0
  · have hy10 : y1 = 0 := by
      rcases hfy1 with hs | ha
      · have hz := triIsZero_sound _ hs (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_sub, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
      · have hz := triIsZero_sound _ ha (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_add, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
    subst hy10
    have hne := triEitherPos_sound _ _ hpos x 0 y2
    rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
      zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at hne
    exact hne ha0b0
  · have hy20 : y2 = 0 := by
      rcases hfy2 with hs | ha
      · have hz := triIsZero_sound _ hs (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_sub, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
      · have hz := triIsZero_sound _ ha (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_add, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
    subst hy20
    have hne := triEitherPos_sound _ _ hpos x y1 0
    rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm, zeroVarAtEnv_zero_extend] at hne
    exact hne ha0b0
  · have hxy0 : x = 0 ∧ y1 = 0 := by
      rcases hfxy with hs | ha
      · have hz := triIsZero_sound _ hs (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_sub, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
      · have hz := triIsZero_sound _ ha (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_add, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
    rcases hxy0 with ⟨rfl, rfl⟩
    have hne := triEitherPos_sound _ _ hpos 0 0 y2
    rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm, eval_zeroVarAtTerm, eval_zeroVarAtTerm,
      zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend,
      zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at hne
    have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
      funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
    rw [hfe] at hne; exact hne ha0b0
  · have hy10 : y1 = 0 := by
      rcases hfy1 with hs | ha
      · have hz := triIsZero_sound _ hs (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_sub, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
      · have hz := triIsZero_sound _ ha (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_add, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
    subst hy10
    have hne := bivEqAlwaysFalse_sound _ _ hmod x y2
    rw [eval_substTermAt, eval_substTermAt] at hne
    have hinv : insEnv 1 (by omega) (Term.eval (extendEnv y2 (fun _ : Fin 1 => x)) Term.zero)
        (extendEnv y2 (fun _ : Fin 1 => x)) = extendEnv y2 (extendEnv 0 (fun _ : Fin 1 => x)) := by
      funext ⟨iv, hi⟩; match iv with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hinv] at hne; exact hne ha0b0
  · have hy20 : y2 = 0 := by
      rcases hfy2 with hs | ha
      · have hz := triIsZero_sound _ hs (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_sub, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
      · have hz := triIsZero_sound _ ha (x : Int) (y1 : Int) (y2 : Int)
        rw [triEval_add, hd1z] at hz
        simp only [triEval, BivPoly.eval, Poly.eval] at hz; omega
    subst hy20
    have hne := bivEqAlwaysFalse_sound _ _ hmod x y1
    simp only [eval_subst0T, Term.eval] at hne
    exact hne h0

/-- Check if `∃ y2 y3. a = b` (`Term 2`) is UNSAT via `triEitherPos` or `0/≥1` splits. -/
private def exExEqAlwaysFalse (a b : Term 2) : Bool :=
  triEitherPos a b ||
  (triEitherPos (zeroVarAtTerm 2 a) (zeroVarAtTerm 2 b) &&
   triEitherPos (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b)) ||
  (bivEqAlwaysFalse (subst0T .zero a) (subst0T .zero b) &&
   bivEqAlwaysFalse (substTermAt 1 (by omega) .zero a) (substTermAt 1 (by omega) .zero b) &&
   triEitherPos (shiftVarAtTerm 0 (shiftVarAtTerm 1 a)) (shiftVarAtTerm 0 (shiftVarAtTerm 1 b))) ||
  (bivEqAlwaysFalse (subst0T .zero a) (subst0T .zero b) &&
   bivEqAlwaysFalse (substTermAt 1 (by omega) .zero a) (substTermAt 1 (by omega) .zero b) &&
   triEitherPos (zeroVarAtTerm 2 (shiftVarAtTerm 0 (shiftVarAtTerm 1 a)))
                (zeroVarAtTerm 2 (shiftVarAtTerm 0 (shiftVarAtTerm 1 b))) &&
   triEitherPos (shiftVarAtTerm 2 (shiftVarAtTerm 0 (shiftVarAtTerm 1 a)))
                (shiftVarAtTerm 2 (shiftVarAtTerm 0 (shiftVarAtTerm 1 b))))

private theorem exExEqAlwaysFalse_sound (a b : Term 2) (h : exExEqAlwaysFalse a b = true)
    (x y2 y3 : Nat) :
    a.eval (extendEnv y3 (extendEnv y2 (fun _ => x))) ≠
    b.eval (extendEnv y3 (extendEnv y2 (fun _ => x))) := by
  unfold exExEqAlwaysFalse at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((h1 | ⟨hx0, hxs⟩) | ⟨⟨hy30, hy20⟩, hpos⟩) | ⟨⟨⟨hy30, hy20⟩, hx0⟩, hxs⟩
  · exact triEitherPos_sound a b h1 x y2 y3
  · cases x with
    | zero =>
      have hne := triEitherPos_sound _ _ hx0 0 y2 y3
      rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
        zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at hne
      have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
        funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
      rw [hfe] at hne; exact hne
    | succ x' =>
      have hne := triEitherPos_sound _ _ hxs x' y2 y3
      rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
        shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend] at hne
      have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
        funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
      rw [hfe] at hne; exact hne
  · cases y3 with
    | zero =>
      have hne := bivEqAlwaysFalse_sound _ _ hy30 x y2
      rw [eval_subst0T, eval_subst0T] at hne; exact hne
    | succ y3' =>
      cases y2 with
      | zero =>
        have hne := bivEqAlwaysFalse_sound _ _ hy20 x (y3' + 1)
        rw [eval_substTermAt, eval_substTermAt] at hne
        have hinv : insEnv 1 (by omega) (Term.eval (extendEnv (y3' + 1) (fun _ : Fin 1 => x)) Term.zero)
            (extendEnv (y3' + 1) (fun _ : Fin 1 => x)) =
            extendEnv (y3' + 1) (extendEnv 0 (fun _ : Fin 1 => x)) := by
          funext ⟨iv, hi⟩; match iv with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hinv] at hne; exact hne
      | succ y2' =>
        have hne := triEitherPos_sound _ _ hpos x y2' y3'
        rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm, eval_shiftVarAtTerm, eval_shiftVarAtTerm,
          shiftVarAtEnv_zero_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at hne
        exact hne
  · cases y3 with
    | zero =>
      have hne := bivEqAlwaysFalse_sound _ _ hy30 x y2
      rw [eval_subst0T, eval_subst0T] at hne; exact hne
    | succ y3' =>
      cases y2 with
      | zero =>
        have hne := bivEqAlwaysFalse_sound _ _ hy20 x (y3' + 1)
        rw [eval_substTermAt, eval_substTermAt] at hne
        have hinv : insEnv 1 (by omega) (Term.eval (extendEnv (y3' + 1) (fun _ : Fin 1 => x)) Term.zero)
            (extendEnv (y3' + 1) (fun _ : Fin 1 => x)) =
            extendEnv (y3' + 1) (extendEnv 0 (fun _ : Fin 1 => x)) := by
          funext ⟨iv, hi⟩; match iv with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hinv] at hne; exact hne
      | succ y2' =>
        cases x with
        | zero =>
          have hne := triEitherPos_sound _ _ hx0 0 y2' y3'
          rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
            eval_shiftVarAtTerm, eval_shiftVarAtTerm, eval_shiftVarAtTerm, eval_shiftVarAtTerm,
            zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend,
            shiftVarAtEnv_zero_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at hne
          have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
            funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
          rw [hfe] at hne; exact hne
        | succ x' =>
          have hne := triEitherPos_sound _ _ hxs x' y2' y3'
          rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
            eval_shiftVarAtTerm, eval_shiftVarAtTerm, eval_shiftVarAtTerm, eval_shiftVarAtTerm,
            shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend,
            shiftVarAtEnv_zero_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at hne
          have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
            funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
          rw [hfe] at hne; exact hne

private def forallEx2InstCands : List (Term 2) :=
  [ .zero, .succ .zero, .succ (.succ .zero),
    .var ⟨2, by omega⟩, .succ (.var ⟨2, by omega⟩), .succ (.succ (.var ⟨2, by omega⟩)) ]

/-- Iteration 10 unified decider:
    - `∃∃¬∃EQ`: `QuadPoly` monomial-division linear solver in `y3`
    - `∃¬∃∃EQ`: opposite-sign linear pair `(y2, y3)`
    - `∃∃¬∃¬EQ`: `y3 = 0` vs `y3 = 1` difference elimination
    - `¬∃¬∃∃EQ`: `y1`-instantiation + `exExEqAlwaysFalse`
    - `¬∃¬∃EQ`: fixed-`x` linear-in-`y2` witness (`bivLinearSolExists`) -/
private def verdictSize15Iter10 : Formula 0 → Verdict
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    if quadLinearSolExists (quadSub (termToQuadPoly a) (termToQuadPoly b)) then .unsat
    else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if hasOppSignEx2Sol a b then .unsat else .unknown
  | .ex (.ex (.not (.ex (.not (.eq a b))))) =>
    if checkExExForallEqUnsat a b then .unsat else .unknown
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    if forallEx2InstCands.any (fun c =>
      exExEqAlwaysFalse (substTermAt 2 (by omega) c a) (substTermAt 2 (by omega) c b)) then .unsat
    else .unknown
  | .not (.ex (.not (.ex (.eq a b)))) =>
    match findNatOpt 5 (fun x =>
      bivLinearSolExists (BivPoly.sub (termToBivPolyAt (fun _ => x) a)
                                      (termToBivPolyAt (fun _ => x) b))) with
    | some x => .witness x
    | none => .unknown
  | _ => .unknown

private theorem verdictSize15Iter10_sound (φ : Formula 0) : (verdictSize15Iter10 φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictSize15Iter10]
            split
            · rename_i hc
              intro x ⟨y1, y2, hno⟩
              obtain ⟨y3, hy3⟩ := quadLinearSolExists_sound _ hc x y1 y2
              rw [quadEval_sub, eval_termToQuadPoly, eval_termToQuadPoly] at hy3
              exact hno ⟨y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
            · trivial
          | not j =>
            cases j with
            | eq a b =>
              simp only [verdictSize15Iter10]
              split
              · rename_i hc
                intro x ⟨y1, y2, hno⟩
                exact checkExExForallEqUnsat_sound a b hc x y1 y2
                  (fun y3 => Classical.byContradiction fun hne => hno ⟨y3, hne⟩)
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictSize15Iter10]
            split
            · rename_i hc
              intro x ⟨y1, hno⟩
              obtain ⟨y2, y3, heq⟩ := hasOppSignEx2Sol_sound a b hc x y1
              exact hno ⟨y2, y3, heq⟩
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictSize15Iter10]
            cases hf : findNatOpt 5 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              intro ⟨y1, hno⟩
              obtain ⟨y2, hy2⟩ := bivLinearSolExists_sound _ hx y1
              rw [BivPoly.eval_sub, eval_termToBivPolyAt, eval_termToBivPolyAt] at hy2
              exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictSize15Iter10]
              split
              · rename_i hany
                simp only [List.any_eq_true] at hany
                obtain ⟨c, hcmem, hc⟩ := hany
                intro x hall
                set y1 := c.eval (extendEnv 0 (extendEnv 0 (fun _ : Fin 1 => x)))
                apply hall
                refine ⟨y1, fun ⟨y2, y3, heq⟩ => ?_⟩
                have hne := exExEqAlwaysFalse_sound _ _ hc x y2 y3
                rw [eval_substTermAt, eval_substTermAt] at hne
                have hinv : insEnv 2 (by omega) (c.eval (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x))))
                    (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x))) =
                    extendEnv y3 (extendEnv y2 (extendEnv (c.eval (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x)))) (fun _ : Fin 1 => x))) := by
                  funext ⟨iv, hi⟩; match iv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
                have hce : c.eval (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x))) = y1 := by
                  simp only [forallEx2InstCands, List.mem_cons, List.not_mem_nil, or_false] at hcmem
                  rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                rw [hinv, hce] at hne
                exact hne heq
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

private def orElseV (v1 : Verdict) (v2 : Unit → Verdict) : Verdict :=
  if v1 != .unknown then v1 else v2 ()

private theorem orElseV_sound {φ : Formula 0} {v1 : Verdict} {v2 : Unit → Verdict}
    (h1 : v1.Holds φ) (h2 : (v2 ()).Holds φ) : (orElseV v1 v2).Holds φ := by
  unfold orElseV; split <;> assumption

private def verdictDeepSimplify (ex1Dec ex2Dec : Decider) (φ : Formula 0) : Verdict :=
  let φ' := simplifyF 8 φ
  if φ' == tautF then .witness 0
  else if φ' == contraF then .unsat
  else
    orElseV (freeVarDecider.run φ') fun () =>
    orElseV (polyQFDecider.run φ') fun () =>
    orElseV (ex1Dec.run φ') fun () =>
    orElseV (ex2Dec.run φ') fun () =>
    orElseV (verdictUnivarPolyWitness φ') fun () =>
    orElseV (verdictLinearY1 φ') fun () =>
    orElseV (verdictExNotExPolyIdent φ') fun () =>
    orElseV (verdictDeepMod φ') fun () =>
    orElseV (verdictOvershoot φ') fun () =>
    orElseV (verdictUnivInstAndConj φ') fun () =>
    orElseV (verdictRelaxUnivEq φ') fun () =>
    orElseV (verdictPairPolyIdent φ') fun () =>
    orElseV (verdictRemDivisibility φ') fun () =>
    orElseV (verdictTriPolyIdent φ') fun () =>
    orElseV (verdictFixedXUnsat2 φ') fun () =>
    orElseV (verdictBivEqPairElim φ') fun () =>
    orElseV (verdictAltFixedXWitness φ') fun () =>
    orElseV (verdictExEqExExExtra φ') fun () =>
    orElseV (verdictSize15Iter9 φ') fun () =>
      verdictSize15Iter10 φ'

private theorem verdictDeepSimplify_sound (ex1Dec ex2Dec : Decider) (φ : Formula 0) :
    (verdictDeepSimplify ex1Dec ex2Dec φ).Holds φ := by
  have heq : ∀ m, Sat (simplifyF 8 φ) m ↔ Sat φ m := fun m => simplifyF_eval 8 φ (fun _ => m)
  unfold verdictDeepSimplify
  dsimp only
  split
  · rename_i ht; simp only [beq_iff_eq] at ht
    exact (heq 0).mp (by rw [ht]; rfl)
  · split
    · rename_i _ hc; simp only [beq_iff_eq] at hc
      intro m hm; have := (heq m).mpr hm; rw [hc] at this; exact this rfl
    · refine verdict_holds_of_equiv heq ?_
      refine orElseV_sound (freeVarDecider.sound _) ?_
      refine orElseV_sound (polyQFDecider.sound _) ?_
      refine orElseV_sound (ex1Dec.sound _) ?_
      refine orElseV_sound (ex2Dec.sound _) ?_
      refine orElseV_sound (verdictUnivarPolyWitness_sound _) ?_
      refine orElseV_sound (verdictLinearY1_sound _) ?_
      refine orElseV_sound (verdictExNotExPolyIdent_sound _) ?_
      refine orElseV_sound (verdictDeepMod_sound _) ?_
      refine orElseV_sound (verdictOvershoot_sound _) ?_
      refine orElseV_sound (verdictUnivInstAndConj_sound _) ?_
      refine orElseV_sound (verdictRelaxUnivEq_sound _) ?_
      refine orElseV_sound (verdictPairPolyIdent_sound _) ?_
      refine orElseV_sound (verdictRemDivisibility_sound _) ?_
      refine orElseV_sound (verdictTriPolyIdent_sound _) ?_
      refine orElseV_sound (verdictFixedXUnsat2_sound _) ?_
      refine orElseV_sound (verdictBivEqPairElim_sound _) ?_
      refine orElseV_sound (verdictAltFixedXWitness_sound _) ?_
      refine orElseV_sound (verdictExEqExExExtra_sound _) ?_
      refine orElseV_sound (verdictSize15Iter9_sound _) ?_
      exact verdictSize15Iter10_sound _

end Size15New

/-- Exact univariate polynomial Cauchy-bound witness decider (0 `sorry`). -/
def univarPolyWitnessDecider : Decider :=
  ⟨Size15New.verdictUnivarPolyWitness, Size15New.verdictUnivarPolyWitness_sound⟩

/-- Exact linear-in-`y` bivariate polynomial solver (0 `sorry`). -/
def linearY1Decider : Decider :=
  ⟨Size15New.verdictLinearY1, Size15New.verdictLinearY1_sound⟩

/-- Symbolic polynomial identity witness decider (0 `sorry`). -/
def exNotExPolyIdentDecider : Decider :=
  ⟨Size15New.verdictExNotExPolyIdent, Size15New.verdictExNotExPolyIdent_sound⟩

/-- General depth-polymorphic modular obstruction decider (0 `sorry`). -/
def deepModDecider : Decider :=
  ⟨Size15New.verdictDeepMod, Size15New.verdictDeepMod_sound⟩

/-- Universal & existential overshoot decider (0 `sorry`). -/
def overshootDecider : Decider :=
  ⟨Size15New.verdictOvershoot, Size15New.verdictOvershoot_sound⟩

/-- Universal instantiation & conjunction upper-bound decider (0 `sorry`). -/
def univInstAndConjDecider : Decider :=
  ⟨Size15New.verdictUnivInstAndConj, Size15New.verdictUnivInstAndConj_sound⟩

/-- Universal-equality over-approximation decider (0 `sorry`). -/
def relaxUnivEqDecider : Decider :=
  ⟨Size15New.verdictRelaxUnivEq, Size15New.verdictRelaxUnivEq_sound⟩

/-- Parametric pair polynomial identity + free-`x` shift decider (0 `sorry`). -/
def pairPolyIdentDecider : Decider :=
  ⟨Size15New.verdictPairPolyIdent, Size15New.verdictPairPolyIdent_sound⟩

/-- Deep recursive simplifier + downstream Size 15 deciders (0 `sorry`). -/
def deepSimplifyDecider (ex1Dec ex2Dec : Decider) : Decider :=
  ⟨Size15New.verdictDeepSimplify ex1Dec ex2Dec, Size15New.verdictDeepSimplify_sound ex1Dec ex2Dec⟩

end RayoFOA
