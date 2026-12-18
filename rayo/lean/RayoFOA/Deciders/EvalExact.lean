import RayoFOA.Defs
import RayoFOA.Deciders.Eval
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.Verdict

/-!
# Decider 2+ (Exact 1-Quantifier Evaluation): `EvalExact`

Upgrades the 3-valued evaluator `evalFormula` so that whenever it evaluates an
existential `∃y. f` whose body `f` is quantifier-free, it uses `PolyQF` on `f`
(treating index `0` as the polynomial variable and all outer variables as
constants from `env`) to decide `∃y. f` **exactly** (`ttrue` or `tfalse`).

Purely structural on free `{d : Nat}` so it reduces directly in Lean's kernel.
-/

namespace RayoFOA

/-- Convert a term `t : Term d` into a univariate integer polynomial in
    de Bruijn index `0`, substituting all variables `i ≥ 1` from `env`. -/
def Term.toPolyVar0 {d : Nat} (env : Fin (d + 1) → Nat) : Term d → Poly
  | .zero           => []
  | .var ⟨0, _⟩     => [0, 1]
  | .var ⟨i + 1, h⟩ => [(env ⟨i + 1, h⟩ : Int)]
  | .succ t         => Poly.add [1] (t.toPolyVar0 env)
  | .add a b        => Poly.add (a.toPolyVar0 env) (b.toPolyVar0 env)
  | .mul a b        => Poly.mul (a.toPolyVar0 env) (b.toPolyVar0 env)

/-- Replace index `0` in `env` with `v`. -/
def setVar0 {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat
  | ⟨0, _⟩     => v
  | ⟨i + 1, h⟩ => env ⟨i + 1, h⟩

theorem setVar0_extendEnv {d : Nat} (v u : Nat) (env : Fin (d + 1) → Nat) :
    setVar0 v (extendEnv u env) = extendEnv v env := by
  funext ⟨idx, hidx⟩
  cases idx <;> rfl

theorem Term.eval_toPolyVar0 {d : Nat} (env : Fin (d + 1) → Nat) (t : Term d) (v : Nat) :
    Poly.eval (t.toPolyVar0 env) (v : Int) = (t.eval (setVar0 v env) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.toPolyVar0, Poly.eval, Term.eval, setVar0]
    | succ j => simp [Term.toPolyVar0, Poly.eval, Term.eval, setVar0]
  | succ t ih =>
    simp only [Term.toPolyVar0, Poly.eval_add, ih, Term.eval]
    simp [Poly.eval]; omega
  | add a b iha ihb =>
    simp only [Term.toPolyVar0, Poly.eval_add, iha, ihb, Term.eval]
    omega
  | mul a b iha ihb =>
    simp only [Term.toPolyVar0, Poly.eval_mul, iha, ihb, Term.eval]
    simp [Int.natCast_mul]

/-- Asymptotic truth value of a quantifier-free `f : Formula d` as variable `0`
    goes to `∞`, with variables `≥ 1` fixed by `env`. Purely structural on free `d`. -/
def qfAsymptoticVar0 {d : Nat} (env : Fin (d + 1) → Nat) : Formula d → Option (Bool × Nat)
  | .eq a b =>
    let diff := Poly.trim (Poly.sub (a.toPolyVar0 env) (b.toPolyVar0 env))
    match diff with
    | [] => some (true, 0)
    | _  => some (false, Poly.bound diff)
  | .not f =>
    match qfAsymptoticVar0 env f with
    | some (v, b) => some (!v, b)
    | none        => none
  | .and a b =>
    match qfAsymptoticVar0 env a, qfAsymptoticVar0 env b with
    | some (va, ba), some (vb, bb) => some (va && vb, max ba bb)
    | _, _ => none
  | .ex _ => none

theorem qfAsymptoticVar0_sound {d : Nat} (f : Formula d) :
    ∀ (env : Fin (d + 1) → Nat) (val : Bool) (B : Nat),
      qfAsymptoticVar0 env f = some (val, B) →
      ∀ v : Nat, B < v → (f.eval (setVar0 v env) ↔ val = true) := by
  induction f with
  | eq a b =>
    intro env val B h v hv
    simp only [qfAsymptoticVar0] at h
    generalize hdiff : Poly.trim (Poly.sub (a.toPolyVar0 env) (b.toPolyVar0 env)) = diff at h
    cases diff with
    | nil =>
      simp at h
      rcases h with ⟨rfl, rfl⟩
      have hev : Poly.eval (Poly.sub (a.toPolyVar0 env) (b.toPolyVar0 env)) (v : Int) = 0 := by
        rw [← Poly.eval_trim, hdiff]; rfl
      rw [Poly.eval_sub, Term.eval_toPolyVar0, Term.eval_toPolyVar0] at hev
      simp only [Formula.eval]
      constructor
      · intro _; trivial
      · intro _; omega
    | cons c cs =>
      simp at h
      rcases h with ⟨rfl, rfl⟩
      have hne_nil : Poly.trim (Poly.sub (a.toPolyVar0 env) (b.toPolyVar0 env)) ≠ [] := by
        rw [hdiff]; simp
      have htrim : Poly.IsTrimmedNonEmpty (c :: cs) := by
        rw [← hdiff]; exact Poly.trim_isTrimmedNonEmpty _ hne_nil
      have hne : Poly.eval (c :: cs) (v : Int) ≠ 0 :=
        Poly.eval_ne_zero_above_bound (c :: cs) htrim v hv
      rw [← hdiff, Poly.eval_trim, Poly.eval_sub, Term.eval_toPolyVar0, Term.eval_toPolyVar0] at hne
      simp only [Formula.eval]
      constructor
      · intro heq; exfalso; apply hne; omega
      · intro hc; cases hc
  | not f ih =>
    intro env val B h v hv
    simp only [qfAsymptoticVar0] at h
    cases hf : qfAsymptoticVar0 env f with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨vf, Bf⟩
      simp [hf] at h
      rcases h with ⟨hval, rfl⟩
      have hiff := ih env vf Bf hf v hv
      simp only [Formula.eval]
      cases vf <;> simp at hval hiff ⊢ <;> subst hval <;> simp [hiff]
  | and a b iha ihb =>
    intro env val B h v hv
    simp only [qfAsymptoticVar0] at h
    cases ha : qfAsymptoticVar0 env a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : qfAsymptoticVar0 env b with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pa with ⟨va, Ba⟩
        rcases pb with ⟨vb, Bb⟩
        simp [ha, hb] at h
        rcases h with ⟨rfl, rfl⟩
        have hia := iha env va Ba ha v (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hv)
        have hib := ihb env vb Bb hb v (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hv)
        simp only [Formula.eval]
        rw [hia, hib]
        simp
  | ex _ _ =>
    intro _ _ _ h; simp [qfAsymptoticVar0] at h

/-- Test whether all `v ∈ {0, ..., n}` make `f v = .tfalse`. -/
def allFalseUpTo (f : Nat → TriBool) : Nat → Bool
  | 0 => f 0 == .tfalse
  | n + 1 => (f (n + 1) == .tfalse) && allFalseUpTo f n

theorem allFalseUpTo_sound (f : Nat → TriBool) (n : Nat)
    (h : allFalseUpTo f n = true) : ∀ v ≤ n, f v = .tfalse := by
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = 0 := by omega
    subst hv0
    simp [allFalseUpTo] at h
    exact h
  | succ k ih =>
    simp [allFalseUpTo, Bool.and_eq_true] at h
    intro v hv
    rcases Nat.eq_or_lt_of_le hv with rfl | hlt
    · exact h.1
    · exact ih h.2 v (Nat.le_of_lt_succ hlt)

/-- Upgraded 3-valued evaluator: decides innermost quantifier-free `∃` exactly
    when the polynomial root bound `B ≤ exactLim`. -/
def evalExact (exBound exactLim : Nat) {d : Nat} (env : Fin (d + 1) → Nat) : Formula d → TriBool
  | .eq a b  => if a.eval env == b.eval env then .ttrue else .tfalse
  | .not f   => (evalExact exBound exactLim env f).not
  | .and a b => (evalExact exBound exactLim env a).and (evalExact exBound exactLim env b)
  | .ex f    =>
    match qfAsymptoticVar0 (extendEnv 0 env) f with
    | some (true, _) => .ttrue
    | some (false, B) =>
      if B ≤ exactLim then
        if anyTrueUpTo (fun v => evalFormula 0 (extendEnv v env) f) B then .ttrue
        else if allFalseUpTo (fun v => evalFormula 0 (extendEnv v env) f) B then .tfalse
        else .tunknown
      else if anyTrueUpTo (fun v => evalFormula 0 (extendEnv v env) f) exBound then .ttrue
      else .tunknown
    | none =>
      if anyTrueUpTo (fun v => evalExact exBound exactLim (extendEnv v env) f) exBound then
        .ttrue
      else
        .tunknown

theorem evalExact_sound (exBound exactLim : Nat) {d : Nat} (φ : Formula d) :
    ∀ (env : Fin (d + 1) → Nat),
      (evalExact exBound exactLim env φ = .ttrue → φ.eval env) ∧
      (evalExact exBound exactLim env φ = .tfalse → ¬ φ.eval env) := by
  induction φ with
  | eq a b =>
    intro env
    simp only [evalExact, Formula.eval]
    split
    · rename_i h; simp at h; exact ⟨fun _ => h, (fun hc => nomatch hc)⟩
    · rename_i h; simp at h; exact ⟨(fun hc => nomatch hc), fun _ => h⟩
  | not f ih =>
    intro env
    obtain ⟨ht, hf⟩ := ih env
    simp only [evalExact, Formula.eval]
    cases hval : evalExact exBound exactLim env f
    · exact ⟨(fun hc => nomatch hc), fun _ h => h (ht hval)⟩
    · exact ⟨fun _ => hf hval, (fun hc => nomatch hc)⟩
    · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
  | and a b iha ihb =>
    intro env
    obtain ⟨hat, haf⟩ := iha env
    obtain ⟨hbt, hbf⟩ := ihb env
    simp only [evalExact, Formula.eval]
    cases ha : evalExact exBound exactLim env a <;> cases hb : evalExact exBound exactLim env b
    · exact ⟨fun _ => ⟨hat ha, hbt hb⟩, (fun hc => nomatch hc)⟩
    · exact ⟨(fun hc => nomatch hc), fun _ ⟨_, hbv⟩ => hbf hb hbv⟩
    · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
    · exact ⟨(fun hc => nomatch hc), fun _ ⟨hav, _⟩ => haf ha hav⟩
    · exact ⟨(fun hc => nomatch hc), fun _ ⟨hav, _⟩ => haf ha hav⟩
    · exact ⟨(fun hc => nomatch hc), fun _ ⟨hav, _⟩ => haf ha hav⟩
    · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
    · exact ⟨(fun hc => nomatch hc), fun _ ⟨_, hbv⟩ => hbf hb hbv⟩
    · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
  | ex f ih =>
    intro env
    simp only [evalExact, Formula.eval]
    cases hq : qfAsymptoticVar0 (extendEnv 0 env) f with
    | none =>
      simp only
      split
      · rename_i h
        refine ⟨fun _ => ?_, (fun hc => nomatch hc)⟩
        obtain ⟨v, _, hv⟩ := anyTrueUpTo_sound _ _ h
        exact ⟨v, (ih (extendEnv v env)).1 hv⟩
      · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
    | some p =>
      rcases p with ⟨val, B⟩
      cases val with
      | true =>
        simp only
        refine ⟨fun _ => ?_, (fun hc => nomatch hc)⟩
        have hsat := (qfAsymptoticVar0_sound f (extendEnv 0 env) true B hq (B + 1) (Nat.lt_succ_self B)).mpr rfl
        rw [setVar0_extendEnv] at hsat
        exact ⟨B + 1, hsat⟩
      | false =>
        simp only
        split
        · split
          · rename_i h
            refine ⟨fun _ => ?_, (fun hc => nomatch hc)⟩
            obtain ⟨v, _, hv⟩ := anyTrueUpTo_sound _ _ h
            exact ⟨v, (evalFormula_sound 0 f (extendEnv v env)).1 hv⟩
          · split
            · rename_i hall
              refine ⟨(fun hc => nomatch hc), fun _ hsat => ?_⟩
              rcases hsat with ⟨v, hv⟩
              by_cases hle : v ≤ B
              · have hf := allFalseUpTo_sound _ _ hall v hle
                exact (evalFormula_sound 0 f (extendEnv v env)).2 hf hv
              · have hgt : B < v := Nat.lt_of_not_le hle
                have hiff := qfAsymptoticVar0_sound f (extendEnv 0 env) false B hq v hgt
                rw [setVar0_extendEnv] at hiff
                exact Bool.false_ne_true (hiff.mp hv)
            · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
        · split
          · rename_i h
            refine ⟨fun _ => ?_, (fun hc => nomatch hc)⟩
            obtain ⟨v, _, hv⟩ := anyTrueUpTo_sound _ _ h
            exact ⟨v, (evalFormula_sound 0 f (extendEnv v env)).1 hv⟩
          · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩

theorem evalExact_ttrue {exBound exactLim : Nat} {φ : Formula 0} {k : Nat}
    (h : evalExact exBound exactLim (fun _ => k) φ = .ttrue) : Sat φ k :=
  (evalExact_sound exBound exactLim φ (fun _ => k)).1 h

/-- Dominated witness decider using `evalExact`. -/
def decideDominatedExact (exBound exactLim k : Nat) (φ : Formula 0) : Bool :=
  anyTrueUpTo (fun k0 => evalExact exBound exactLim (fun _ => k0) φ) k

theorem decideDominatedExact_sound (exBound exactLim k : Nat) (φ : Formula 0)
    (h : decideDominatedExact exBound exactLim k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  obtain ⟨k0, hk0_le, hk0_true⟩ := anyTrueUpTo_sound _ _ h
  have hsat : Sat φ k0 := evalExact_ttrue hk0_true
  intro m ⟨_, huniq⟩
  have heq : k0 = m := huniq k0 hsat
  omega

/-- Multiple solutions decider using `evalExact`. -/
def findTwoWitnessesExact (exBound exactLim : Nat) (φ : Formula 0) (lim : Nat) : Option (Nat × Nat) :=
  go lim none
where
  go : Nat → Option Nat → Option (Nat × Nat)
    | 0, prev =>
      if evalExact exBound exactLim (fun _ => 0) φ == .ttrue then
        match prev with
        | some k1 => some (0, k1)
        | none => none
      else none
    | n + 1, prev =>
      if evalExact exBound exactLim (fun _ => n + 1) φ == .ttrue then
        match prev with
        | some k1 => some (n + 1, k1)
        | none => go n (some (n + 1))
      else go n prev

private theorem findTwoWitnessesExact_go_sound (exBound exactLim : Nat) (φ : Formula 0) :
    ∀ (n : Nat) (prev : Option Nat) (a b : Nat),
      (∀ p, prev = some p → n < p ∧ Sat φ p) →
      findTwoWitnessesExact.go exBound exactLim φ n prev = some (a, b) →
      a ≠ b ∧ Sat φ a ∧ Sat φ b := by
  intro n
  induction n with
  | zero =>
    intro prev a b hprev hgo
    simp only [findTwoWitnessesExact.go] at hgo
    split at hgo
    · rename_i h0
      simp at h0
      cases prev with
      | none => simp at hgo
      | some p =>
        simp at hgo
        rcases hgo with ⟨rfl, rfl⟩
        obtain ⟨hlt, hp⟩ := hprev p rfl
        exact ⟨by omega, evalExact_ttrue h0, hp⟩
    · simp at hgo
  | succ k ih =>
    intro prev a b hprev hgo
    simp only [findTwoWitnessesExact.go] at hgo
    split at hgo
    · rename_i hk1
      simp at hk1
      cases prev with
      | none =>
        exact ih (some (k + 1)) a b
          (fun p hp => by simp at hp; subst hp; exact ⟨Nat.lt_succ_self k, evalExact_ttrue hk1⟩)
          hgo
      | some p =>
        simp at hgo
        rcases hgo with ⟨rfl, rfl⟩
        obtain ⟨hlt, hp⟩ := hprev p rfl
        exact ⟨by omega, evalExact_ttrue hk1, hp⟩
    · exact ih prev a b
        (fun p hp => by obtain ⟨hlt, hsat⟩ := hprev p hp; exact ⟨by omega, hsat⟩)
        hgo

def decideMultipleExact (exBound exactLim lim : Nat) (φ : Formula 0) : Bool :=
  (findTwoWitnessesExact exBound exactLim φ lim).isSome

theorem decideMultipleExact_sound (exBound exactLim lim : Nat) (φ : Formula 0)
    (h : decideMultipleExact exBound exactLim lim φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  simp only [decideMultipleExact] at h
  cases hfind : findTwoWitnessesExact exBound exactLim φ lim with
  | none => simp [hfind] at h
  | some p =>
    obtain ⟨hne, ha, hb⟩ :=
      findTwoWitnessesExact_go_sound exBound exactLim φ lim none p.1 p.2 (by simp) hfind
    intro m ⟨_, huniq⟩
    have h1 := huniq p.1 ha
    have h2 := huniq p.2 hb
    exact hne (h1.trans h2.symm)

/-- Find the smallest witness `w ≤ k` where `evalExact exBound exactLim (fun _ => w) φ = .ttrue`. -/
def findFirstWitnessExact (exBound exactLim : Nat) (φ : Formula 0) : Nat → Option Nat
  | 0     => if evalExact exBound exactLim (fun _ => 0) φ == .ttrue then some 0 else none
  | k + 1 =>
    match findFirstWitnessExact exBound exactLim φ k with
    | some w => some w
    | none   =>
      if evalExact exBound exactLim (fun _ => k + 1) φ == .ttrue then some (k + 1) else none

theorem findFirstWitnessExact_sound (exBound exactLim : Nat) (φ : Formula 0) :
    ∀ k w, findFirstWitnessExact exBound exactLim φ k = some w → w ≤ k ∧ Sat φ w
  | 0, w, h => by
    simp only [findFirstWitnessExact] at h
    split at h
    · rename_i ht; simp only [Option.some.injEq] at h; subst h
      exact ⟨Nat.le_refl 0, evalExact_ttrue (beq_iff_eq.mp ht)⟩
    · simp at h
  | k + 1, w, h => by
    simp only [findFirstWitnessExact] at h
    cases hprev : findFirstWitnessExact exBound exactLim φ k with
    | some w' =>
      rw [hprev] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hle, hsat⟩ := findFirstWitnessExact_sound exBound exactLim φ k w' hprev
      exact ⟨Nat.le_succ_of_le hle, hsat⟩
    | none =>
      rw [hprev] at h
      simp only [] at h
      split at h
      · rename_i ht; simp only [Option.some.injEq] at h; subst h
        exact ⟨Nat.le_refl _, evalExact_ttrue (beq_iff_eq.mp ht)⟩
      · simp at h

/-- Verdict decider: exact witness search in `0..=k`, with fallback to `k+1, k+2` multi-witness. -/
def verdictEvalExact (exBound exactLim k : Nat) (φ : Formula 0) : Verdict :=
  match findFirstWitnessExact exBound exactLim φ k with
  | some w => .witness w
  | none   =>
    if evalExact exBound exactLim (fun _ => k + 1) φ == .ttrue &&
       evalExact exBound exactLim (fun _ => k + 2) φ == .ttrue then
      .notUnique (some (k + 1))
    else .unknown

theorem verdictEvalExact_sound (exBound exactLim k : Nat) (φ : Formula 0) :
    (verdictEvalExact exBound exactLim k φ).Holds φ := by
  unfold verdictEvalExact
  cases hf : findFirstWitnessExact exBound exactLim φ k with
  | some w => exact (findFirstWitnessExact_sound exBound exactLim φ k w hf).2
  | none =>
    simp only []
    split
    · rename_i hboth
      simp only [Bool.and_eq_true, beq_iff_eq] at hboth
      have h1 := evalExact_ttrue hboth.1
      have h2 := evalExact_ttrue hboth.2
      have h := Verdict.holdsP_notUnique_of_two (P := Sat φ) (a := k + 1) (b := k + 2) (by omega) h1 h2
      simpa [Verdict.Holds, Nat.min_eq_left (by omega : k + 1 ≤ k + 2)] using h
    · trivial

def evalExactDecider (exBound exactLim k : Nat) : Decider :=
  ⟨verdictEvalExact exBound exactLim k, verdictEvalExact_sound exBound exactLim k⟩

end RayoFOA
