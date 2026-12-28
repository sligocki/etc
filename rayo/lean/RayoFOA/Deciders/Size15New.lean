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
  [ .zero, one, two,
    x, .succ x, .succ (.succ x),
    x2, .succ x2, .succ (.succ x2), .succ (.succ (.succ x2)), .succ (.succ (.succ (.succ x2))),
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
      verdictRemDivisibility φ'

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
      exact verdictRemDivisibility_sound _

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
