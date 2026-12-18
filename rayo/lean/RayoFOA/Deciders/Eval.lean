import RayoFOA.Defs
import RayoFOA.Deciders.Verdict

/-!
# Decider 2: Sound 3-Valued Evaluator, Dominated Witness & Multiple Solutions

Provides an executable 3-valued partial evaluator `evalFormula` and two
immediate sound deciders:
1. `decideDominated k φ`: if `φ` evaluates to `ttrue` at some `k0 ≤ k`, then
   any unique solution `m` must satisfy `m = k0 ≤ k`!
2. `decideMultiple lim φ`: if `φ` evaluates to `ttrue` at two distinct values
   `k1 < k2 ≤ lim`, then `φ` has no unique solution.
-/

namespace RayoFOA

inductive TriBool where
  | ttrue
  | tfalse
  | tunknown
  deriving DecidableEq, Repr

def TriBool.not : TriBool → TriBool
  | .ttrue    => .tfalse
  | .tfalse   => .ttrue
  | .tunknown => .tunknown

def TriBool.and : TriBool → TriBool → TriBool
  | .tfalse, _       => .tfalse
  | _, .tfalse       => .tfalse
  | .ttrue, .ttrue   => .ttrue
  | _, _             => .tunknown

/-- Test whether any `v ∈ {0, ..., bound}` makes `f v = .ttrue`. -/
def anyTrueUpTo (f : Nat → TriBool) : Nat → Bool
  | 0 => f 0 == .ttrue
  | n + 1 => (f (n + 1) == .ttrue) || anyTrueUpTo f n

theorem anyTrueUpTo_sound (f : Nat → TriBool) (n : Nat)
    (h : anyTrueUpTo f n = true) : ∃ v ≤ n, f v = .ttrue := by
  induction n with
  | zero =>
    simp [anyTrueUpTo] at h
    exact ⟨0, Nat.le_refl 0, h⟩
  | succ k ih =>
    simp [anyTrueUpTo, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨k + 1, Nat.le_refl _, h1⟩
    · obtain ⟨v, hv, hfv⟩ := ih h2
      exact ⟨v, Nat.le_succ_of_le hv, hfv⟩

/-- Sound 3-valued partial evaluator for `Formula d` using bounded existential
    search up to `exBound`. -/
def evalFormula (exBound : Nat) {d : Nat} (env : Fin (d + 1) → Nat) : Formula d → TriBool
  | .eq a b  => if a.eval env == b.eval env then .ttrue else .tfalse
  | .not f   => (evalFormula exBound env f).not
  | .and a b => (evalFormula exBound env a).and (evalFormula exBound env b)
  | .ex f    =>
    if anyTrueUpTo (fun v => evalFormula exBound (extendEnv v env) f) exBound then
      .ttrue
    else
      .tunknown

theorem evalFormula_sound (exBound : Nat) {d : Nat} (φ : Formula d) :
    ∀ (env : Fin (d + 1) → Nat),
      (evalFormula exBound env φ = .ttrue → φ.eval env) ∧
      (evalFormula exBound env φ = .tfalse → ¬ φ.eval env) := by
  induction φ with
  | eq a b =>
    intro env
    simp only [evalFormula, Formula.eval]
    split
    · rename_i h
      simp at h
      exact ⟨fun _ => h, (fun hc => nomatch hc)⟩
    · rename_i h
      simp at h
      exact ⟨(fun hc => nomatch hc), fun _ => h⟩
  | not f ih =>
    intro env
    obtain ⟨ht, hf⟩ := ih env
    simp only [evalFormula, Formula.eval]
    cases hval : evalFormula exBound env f
    · exact ⟨(fun hc => nomatch hc), fun _ h => h (ht hval)⟩
    · exact ⟨fun _ => hf hval, (fun hc => nomatch hc)⟩
    · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
  | and a b iha ihb =>
    intro env
    obtain ⟨hat, haf⟩ := iha env
    obtain ⟨hbt, hbf⟩ := ihb env
    simp only [evalFormula, Formula.eval]
    cases ha : evalFormula exBound env a <;> cases hb : evalFormula exBound env b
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
    simp only [evalFormula, Formula.eval]
    split
    · rename_i h
      refine ⟨fun _ => ?_, (fun hc => nomatch hc)⟩
      obtain ⟨v, _, hv⟩ := anyTrueUpTo_sound _ _ h
      exact ⟨v, (ih (extendEnv v env)).1 hv⟩
    · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩

theorem evalFormula_ttrue {exBound : Nat} {φ : Formula 0} {k : Nat}
    (h : evalFormula exBound (fun _ => k) φ = .ttrue) : Sat φ k :=
  (evalFormula_sound exBound φ (fun _ => k)).1 h

theorem evalFormula_tfalse {exBound : Nat} {φ : Formula 0} {k : Nat}
    (h : evalFormula exBound (fun _ => k) φ = .tfalse) : ¬ Sat φ k :=
  (evalFormula_sound exBound φ (fun _ => k)).2 h

/-- Decider 2a (Dominated): if some `k0 ≤ k` satisfies `φ`, then any unique
    solution `m` must equal `k0`, hence `m ≤ k`. -/
def decideDominated (exBound k : Nat) (φ : Formula 0) : Bool :=
  anyTrueUpTo (fun k0 => evalFormula exBound (fun _ => k0) φ) k

theorem decideDominated_sound (exBound k : Nat) (φ : Formula 0)
    (h : decideDominated exBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  obtain ⟨k0, hk0_le, hk0_true⟩ := anyTrueUpTo_sound _ _ h
  have hsat : Sat φ k0 := evalFormula_ttrue hk0_true
  intro m ⟨_, huniq⟩
  have heq : k0 = m := huniq k0 hsat
  omega

/-- Count up to 2 witnesses in `{0, ..., lim}` where `evalFormula` returns `ttrue`. -/
def findTwoWitnesses (exBound : Nat) (φ : Formula 0) (lim : Nat) : Option (Nat × Nat) :=
  go lim none
where
  go : Nat → Option Nat → Option (Nat × Nat)
    | 0, prev =>
      if evalFormula exBound (fun _ => 0) φ == .ttrue then
        match prev with
        | some k1 => some (0, k1)
        | none => none
      else none
    | n + 1, prev =>
      if evalFormula exBound (fun _ => n + 1) φ == .ttrue then
        match prev with
        | some k1 => some (n + 1, k1)
        | none => go n (some (n + 1))
      else go n prev

private theorem findTwoWitnesses_go_sound (exBound : Nat) (φ : Formula 0) :
    ∀ (n : Nat) (prev : Option Nat) (a b : Nat),
      (∀ p, prev = some p → n < p ∧ Sat φ p) →
      findTwoWitnesses.go exBound φ n prev = some (a, b) →
      a ≠ b ∧ Sat φ a ∧ Sat φ b := by
  intro n
  induction n with
  | zero =>
    intro prev a b hprev hgo
    simp only [findTwoWitnesses.go] at hgo
    split at hgo
    · rename_i h0
      simp at h0
      cases prev with
      | none => simp at hgo
      | some p =>
        simp at hgo
        rcases hgo with ⟨rfl, rfl⟩
        obtain ⟨hlt, hp⟩ := hprev p rfl
        exact ⟨by omega, evalFormula_ttrue h0, hp⟩
    · simp at hgo
  | succ k ih =>
    intro prev a b hprev hgo
    simp only [findTwoWitnesses.go] at hgo
    split at hgo
    · rename_i hk1
      simp at hk1
      cases prev with
      | none =>
        exact ih (some (k + 1)) a b
          (fun p hp => by simp at hp; subst hp; exact ⟨Nat.lt_succ_self k, evalFormula_ttrue hk1⟩)
          hgo
      | some p =>
        simp at hgo
        rcases hgo with ⟨rfl, rfl⟩
        obtain ⟨hlt, hp⟩ := hprev p rfl
        exact ⟨by omega, evalFormula_ttrue hk1, hp⟩
    · exact ih prev a b
        (fun p hp => by obtain ⟨hlt, hsat⟩ := hprev p hp; exact ⟨by omega, hsat⟩)
        hgo

/-- Decider 2b (Multiple Solutions): returns `true` if two distinct witnesses
    in `{0, ..., lim}` both satisfy `φ`. -/
def decideMultiple (exBound lim : Nat) (φ : Formula 0) : Bool :=
  (findTwoWitnesses exBound φ lim).isSome

theorem decideMultiple_sound (exBound lim : Nat) (φ : Formula 0)
    (h : decideMultiple exBound lim φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  simp only [decideMultiple] at h
  cases hfind : findTwoWitnesses exBound φ lim with
  | none => simp [hfind] at h
  | some p =>
    obtain ⟨hne, ha, hb⟩ := findTwoWitnesses_go_sound exBound φ lim none p.1 p.2 (by simp) hfind
    intro m ⟨_, huniq⟩
    have h1 := huniq p.1 ha
    have h2 := huniq p.2 hb
    exact hne (h1.trans h2.symm)

/-- Find the smallest witness `w ≤ k` where `evalFormula exBound (fun _ => w) φ = .ttrue`. -/
def findFirstWitness (exBound : Nat) (φ : Formula 0) : Nat → Option Nat
  | 0     => if evalFormula exBound (fun _ => 0) φ == .ttrue then some 0 else none
  | k + 1 =>
    match findFirstWitness exBound φ k with
    | some w => some w
    | none   => if evalFormula exBound (fun _ => k + 1) φ == .ttrue then some (k + 1) else none

theorem findFirstWitness_sound (exBound : Nat) (φ : Formula 0) :
    ∀ k w, findFirstWitness exBound φ k = some w → w ≤ k ∧ Sat φ w
  | 0, w, h => by
    simp only [findFirstWitness] at h
    split at h
    · rename_i ht; simp only [Option.some.injEq] at h; subst h
      exact ⟨Nat.le_refl 0, evalFormula_ttrue (beq_iff_eq.mp ht)⟩
    · simp at h
  | k + 1, w, h => by
    simp only [findFirstWitness] at h
    cases hprev : findFirstWitness exBound φ k with
    | some w' =>
      rw [hprev] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hle, hsat⟩ := findFirstWitness_sound exBound φ k w' hprev
      exact ⟨Nat.le_succ_of_le hle, hsat⟩
    | none =>
      rw [hprev] at h
      simp only [] at h
      split at h
      · rename_i ht; simp only [Option.some.injEq] at h; subst h
        exact ⟨Nat.le_refl _, evalFormula_ttrue (beq_iff_eq.mp ht)⟩
      · simp at h

/-- Verdict decider: witness search in `0..=k`. -/
def verdictEval (exBound k : Nat) (φ : Formula 0) : Verdict :=
  match findFirstWitness exBound φ k with
  | some w => .witness w
  | none   => .unknown

theorem verdictEval_sound (exBound k : Nat) (φ : Formula 0) :
    (verdictEval exBound k φ).Holds φ := by
  unfold verdictEval
  cases hf : findFirstWitness exBound φ k with
  | none => trivial
  | some w => exact (findFirstWitness_sound exBound φ k w hf).2

def evalDecider (exBound k : Nat) : Decider :=
  ⟨verdictEval exBound k, verdictEval_sound exBound k⟩

end RayoFOA
