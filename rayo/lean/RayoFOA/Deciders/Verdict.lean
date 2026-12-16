import RayoFOA.Mayo

/-!
# Shared `Verdict` Framework for `Rayo_FOA` and `Mayo_FOA`

Instead of returning a `Bool` tied to either `UniqueSol` (`Rayo`) or `MinSol`
(`Mayo`), deciders return a rich `Verdict` describing what was proven about
the solution set `{ m : Nat | Sat φ m }`.

A single soundness proof (`Verdict.Holds φ v`) then yields both:
- `Verdict.boundsRayo_sound`: `v.boundsRayo k = true → ∀ m, UniqueSol φ m → m ≤ k`
- `Verdict.boundsMayo_sound`: `v.boundsMayo k = true → ∀ m, MinSol φ m → m ≤ k`
-/

namespace RayoFOA

inductive Verdict where
  | unknown                   -- no conclusion
  | unsat                     -- ∀ m, ¬ Sat φ m
  | constSat                  -- ∀ m, Sat φ m ↔ Sat φ 0 (independent of x)
  | satAt (w : Nat)           -- Sat φ w (there may be other solutions)
  | minSatAt (w : Nat)        -- MinSol φ w (w is the minimum solution)
  | uniqSatAt (w : Nat)       -- UniqueSol φ w (w is the unique solution)
  | allLe (b : Nat)           -- ∀ m, Sat φ m → m ≤ b
  | multi (w : Option Nat)    -- ∃ a ≠ b, Sat φ a ∧ Sat φ b (and if `some w`, Sat φ w)
  | infMany (w : Option Nat)  -- ∀ N, ∃ m > N, Sat φ m (and if `some w`, Sat φ w)
  deriving DecidableEq, Repr

/-- Semantics of a `Verdict` for a formula `φ`. -/
def Verdict.Holds (φ : Formula 0) : Verdict → Prop
  | .unknown     => True
  | .unsat       => ∀ m : Nat, ¬ Sat φ m
  | .constSat    => ∀ m : Nat, Sat φ m ↔ Sat φ 0
  | .satAt w     => Sat φ w
  | .minSatAt w  => MinSol φ w
  | .uniqSatAt w => UniqueSol φ w
  | .allLe b     => ∀ m : Nat, Sat φ m → m ≤ b
  | .multi opt   => (∃ a b : Nat, a ≠ b ∧ Sat φ a ∧ Sat φ b) ∧ (∀ w, opt = some w → Sat φ w)
  | .infMany opt => (∀ N : Nat, ∃ m > N, Sat φ m) ∧ (∀ w, opt = some w → Sat φ w)

/-- Whether `v` is strong enough to prove `∀ m, UniqueSol φ m → m ≤ k`. -/
def Verdict.boundsRayo (k : Nat) : Verdict → Bool
  | .unknown     => false
  | .unsat       => true
  | .constSat    => true
  | .satAt w     => w ≤ k
  | .minSatAt w  => w ≤ k
  | .uniqSatAt w => w ≤ k
  | .allLe b     => b ≤ k
  | .multi _     => true
  | .infMany _   => true

/-- Whether `v` is strong enough to prove `∀ m, MinSol φ m → m ≤ k`. -/
def Verdict.boundsMayo (k : Nat) : Verdict → Bool
  | .unknown          => false
  | .unsat            => true
  | .constSat         => true
  | .satAt w          => w ≤ k
  | .minSatAt w       => w ≤ k
  | .uniqSatAt w      => w ≤ k
  | .allLe b          => b ≤ k
  | .multi (some w)   => w ≤ k
  | .multi none       => false
  | .infMany (some w) => w ≤ k
  | .infMany none     => false

theorem Verdict.boundsRayo_sound {φ : Formula 0} {v : Verdict} {k : Nat}
    (hv : v.Holds φ) (hb : v.boundsRayo k = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  cases v with
  | unknown => simp [Verdict.boundsRayo] at hb
  | unsat => exact False.elim (hv m hm.1)
  | constSat =>
    have h0 : Sat φ 0 := (hv m).mp hm.1
    have h1 : Sat φ 1 := (hv 1).mpr h0
    have := hm.2 0 h0; have := hm.2 1 h1; omega
  | satAt w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv; omega
  | minSatAt w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | uniqSatAt w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | allLe b =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hv m hm.1; omega
  | multi opt =>
    rcases hv.1 with ⟨a, b, hab, ha, hb'⟩
    have := hm.2 a ha; have := hm.2 b hb'; omega
  | infMany opt =>
    rcases hv.1 m with ⟨m', hm', hsat'⟩
    have := hm.2 m' hsat'; omega

theorem Verdict.boundsMayo_sound {φ : Formula 0} {v : Verdict} {k : Nat}
    (hv : v.Holds φ) (hb : v.boundsMayo k = true) :
    ∀ m : Nat, MinSol φ m → m ≤ k := by
  intro m hm
  cases v with
  | unknown => simp [Verdict.boundsMayo] at hb
  | unsat => exact False.elim (hv m hm.1)
  | constSat =>
    have h0 : Sat φ 0 := (hv m).mp hm.1
    have := hm.2 0 h0; omega
  | satAt w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv; omega
  | minSatAt w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | uniqSatAt w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | allLe b =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hv m hm.1; omega
  | multi opt =>
    cases opt with
    | none => simp [Verdict.boundsMayo] at hb
    | some w =>
      simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
      have := hm.2 w (hv.2 w rfl); omega
  | infMany opt =>
    cases opt with
    | none => simp [Verdict.boundsMayo] at hb
    | some w =>
      simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
      have := hm.2 w (hv.2 w rfl); omega

/-- Chain two verdict deciders: keep the first non-`unknown` verdict. -/
def Verdict.orElse (v1 v2 : Verdict) : Verdict :=
  match v1 with
  | .unknown => v2
  | _ => v1

theorem Verdict.orElse_sound {φ : Formula 0} {v1 v2 : Verdict}
    (h1 : v1.Holds φ) (h2 : v2.Holds φ) : (v1.orElse v2).Holds φ := by
  cases v1 with
  | unknown => exact h2
  | _ => exact h1

/-! ## Shared Verdict-Producing Deciders -/

/-- 1. No free variable → `constSat`. -/
def verdictNoFreeVar (φ : Formula 0) : Verdict :=
  if !φ.usesFreeVar then .constSat else .unknown

theorem verdictNoFreeVar_sound (φ : Formula 0) : (verdictNoFreeVar φ).Holds φ := by
  unfold verdictNoFreeVar
  cases hf : φ.usesFreeVar with
  | true => simp [Verdict.Holds]
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Verdict.Holds]
    intro m
    have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
      intro i hi; exfalso; omega
    exact Formula.eval_iff_of_not_usesFreeVar φ hagree hf

/-- 2. Small witness search `w = 0, 1, ..., k` → `satAt w`. -/
def findFirstWitness (exBound : Nat) (φ : Formula 0) : Nat → Option Nat
  | 0 => if evalFormula exBound (fun _ => 0) φ == .ttrue then some 0 else none
  | k + 1 =>
    match findFirstWitness exBound φ k with
    | some w => some w
    | none => if evalFormula exBound (fun _ => k + 1) φ == .ttrue then some (k + 1) else none

theorem findFirstWitness_sound (exBound : Nat) (φ : Formula 0) (k w : Nat)
    (h : findFirstWitness exBound φ k = some w) : Sat φ w := by
  induction k with
  | zero =>
    simp only [findFirstWitness] at h
    split at h
    · rename_i ht
      simp only [Option.some.injEq] at h; subst h
      exact evalFormula_ttrue (by simpa [beq_iff_eq] using ht)
    · simp at h
  | succ k ih =>
    simp only [findFirstWitness] at h
    cases hf : findFirstWitness exBound φ k with
    | some w' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      exact ih hf
    | none =>
      rw [hf] at h; dsimp only at h
      split at h
      · rename_i ht
        simp only [Option.some.injEq] at h; subst h
        exact evalFormula_ttrue (by simpa [beq_iff_eq] using ht)
      · simp at h

def verdictEval (exBound k : Nat) (φ : Formula 0) : Verdict :=
  match findFirstWitness exBound φ k with
  | some w => .satAt w
  | none => .unknown

theorem verdictEval_sound (exBound k : Nat) (φ : Formula 0) :
    (verdictEval exBound k φ).Holds φ := by
  unfold verdictEval
  cases hf : findFirstWitness exBound φ k with
  | none => trivial
  | some w => exact findFirstWitness_sound exBound φ k w hf

/-- 3. Quantifier-free polynomial asymptotic verdict:
    - `some (false, B)` + `allFalseRange 0 B` → `unsat`
    - `some (false, B)` → `allLe B`
    - `some (true, B)` → `infMany (some (B + 1))` -/
def verdictPolyQF (φ : Formula 0) : Verdict :=
  match qfAsymptotic φ with
  | none => .unknown
  | some (false, B) =>
    if allFalseRange φ 0 B then .unsat else .allLe B
  | some (true, B) =>
    .infMany (some (B + 1))

theorem verdictPolyQF_sound (φ : Formula 0) : (verdictPolyQF φ).Holds φ := by
  unfold verdictPolyQF
  cases hq : qfAsymptotic φ with
  | none => trivial
  | some p =>
    rcases p with ⟨v, B⟩
    cases v with
    | false =>
      dsimp only
      split
      · rename_i hall
        intro m hm
        by_cases hle : m ≤ B
        · exact allFalseRange_sound φ 0 B hall m (Nat.zero_le m) hle hm
        · have hgt : B < m := by omega
          have := (qfAsymptotic_sound φ false B hq m hgt).mp hm
          simp at this
      · intro m hm
        by_cases hle : m ≤ B
        · exact hle
        · exfalso
          have hgt : B < m := by omega
          have := (qfAsymptotic_sound φ false B hq m hgt).mp hm
          simp at this
    | true =>
      dsimp only
      refine ⟨fun N => ⟨max N B + 1, by omega, ?_⟩, fun w hw => ?_⟩
      · exact (qfAsymptotic_sound φ true B hq (max N B + 1) (by omega)).mpr rfl
      · cases hw
        exact (qfAsymptotic_sound φ true B hq (B + 1) (by omega)).mpr rfl

/-- 4. PNF `isAlwaysFalse` → `unsat`, or `substX w` + `isAlwaysTrue` → `satAt w`. -/
def verdictPNF (φ : Formula 0) : Verdict :=
  let p := φ.toPNF
  if p.isAlwaysFalse then .unsat
  else if (p.substX 0).isAlwaysTrue then .satAt 0
  else if (p.substX 1).isAlwaysTrue then .satAt 1
  else if (p.substX 2).isAlwaysTrue then .satAt 2
  else if (p.substX 3).isAlwaysTrue then .satAt 3
  else if (p.substX 4).isAlwaysTrue then .satAt 4
  else if (p.substX 5).isAlwaysTrue then .satAt 5
  else .unknown

theorem verdictPNF_sound (φ : Formula 0) : (verdictPNF φ).Holds φ := by
  have satAt : ∀ w : Nat, (φ.toPNF.substX w).isAlwaysTrue = true → Sat φ w := by
    intro w ht
    exact (φ.eval_toPNF (fun _ => w)).mp
      ((PNF.eval_substX w φ.toPNF (fun _ => w) rfl).mp (PNF.eval_of_isAlwaysTrue _ ht (fun _ => w)))
  unfold verdictPNF
  dsimp only
  split
  · rename_i hf
    intro m hm
    exact PNF.not_eval_of_isAlwaysFalse φ.toPNF hf (fun _ => m) ((φ.eval_toPNF (fun _ => m)).mpr hm)
  · split
    · rename_i h0; exact satAt 0 h0
    · split
      · rename_i h1; exact satAt 1 h1
      · split
        · rename_i h2; exact satAt 2 h2
        · split
          · rename_i h3; exact satAt 3 h3
          · split
            · rename_i h4; exact satAt 4 h4
            · split
              · rename_i h5; exact satAt 5 h5
              · trivial

/-- Substitute `var 0 ↦ c` in a `Term 1`, dropping depth `1 → 0`. -/
def termSubstYConst (c : Nat) : Term 1 → Term 0
  | .zero    => .zero
  | .var i   => if i.val == 0 then Nat.rec .zero (fun _ acc => .succ acc) c else .var ⟨0, by omega⟩
  | .succ t  => .succ (termSubstYConst c t)
  | .add a b => .add (termSubstYConst c a) (termSubstYConst c b)
  | .mul a b => .mul (termSubstYConst c a) (termSubstYConst c b)

theorem termSubstYConst_eval (c : Nat) (t : Term 1) (m : Nat) :
    (termSubstYConst c t).eval (fun _ => m) = t.eval (extendEnv c (fun _ => m)) := by
  have natRecEval : ∀ n : Nat, (Nat.rec (motive := fun _ => Term 0) .zero (fun _ acc => .succ acc) n).eval (fun _ => m) = n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp [Term.eval, ih]
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp [termSubstYConst, Term.eval, extendEnv, natRecEval]
    | 1 => rfl
    | iv' + 2 => omega
  | succ u ih => simp [termSubstYConst, Term.eval, ih]
  | add a b iha ihb => simp [termSubstYConst, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [termSubstYConst, Term.eval, iha, ihb]

/-- Check if `∃y. a = b` is AlwaysTrue (so `¬∃y. a = b` is unsat) via:
    `S(y) = t(x)` with `t ≥ 1`, or `y + x = t(x)` with `t ≥ x`. -/
def ex1Surjective (a b : Term 1) : Bool :=
  (a == .succ (.var ⟨0, by omega⟩) && !b.usesVarAt 0 && termMinWithOnes [] b ≥ 1) ||
  (b == .succ (.var ⟨0, by omega⟩) && !a.usesVarAt 0 && termMinWithOnes [] a ≥ 1) ||
  ((a == .add (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) || a == .add (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)) &&
    !b.usesVarAt 0 && termGeVar 1 b) ||
  ((b == .add (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) || b == .add (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)) &&
    !a.usesVarAt 0 && termGeVar 1 a)

theorem term_eval_indep_y0 (t : Term 1) (h : t.usesVarAt 0 = false) (y y' m : Nat) :
    t.eval (extendEnv y (fun _ => m)) = t.eval (extendEnv y' (fun _ => m)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp [Term.usesVarAt] at h
    | 1 => rfl
    | iv' + 2 => omega
  | succ u ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]

theorem ex1Surjective_sound (a b : Term 1) (h : ex1Surjective a b = true) (m : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => m)) = b.eval (extendEnv y (fun _ => m)) := by
  unfold ex1Surjective at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((⟨⟨rfl, hb0⟩, hb1⟩ | ⟨⟨rfl, ha0⟩, ha1⟩) | ⟨⟨rfl | rfl, hb0⟩, hbge⟩) | ⟨⟨rfl | rfl, ha0⟩, hage⟩)
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hge := termMinWithOnes_le [] b (extendEnv 0 (fun _ => m)) (by intro _ hi; simp at hi)
    refine ⟨tv - 1, ?_⟩
    rw [term_eval_indep_y0 b hb0 (tv - 1) 0 m]
    simp only [Term.eval, extendEnv]; omega
  · let tv := a.eval (extendEnv 0 (fun _ => m))
    have hge := termMinWithOnes_le [] a (extendEnv 0 (fun _ => m)) (by intro _ hi; simp at hi)
    refine ⟨tv - 1, ?_⟩
    rw [term_eval_indep_y0 a ha0 (tv - 1) 0 m]
    simp only [Term.eval, extendEnv]; omega
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hge := termGeVar_sound ⟨1, by omega⟩ b hbge (extendEnv 0 (fun _ => m))
    simp only [extendEnv] at hge
    refine ⟨tv - m, ?_⟩
    rw [term_eval_indep_y0 b hb0 (tv - m) 0 m]
    simp only [Term.eval, extendEnv]; omega
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hge := termGeVar_sound ⟨1, by omega⟩ b hbge (extendEnv 0 (fun _ => m))
    simp only [extendEnv] at hge
    refine ⟨tv - m, ?_⟩
    rw [term_eval_indep_y0 b hb0 (tv - m) 0 m]
    simp only [Term.eval, extendEnv]; omega
  · let tv := a.eval (extendEnv 0 (fun _ => m))
    have hge := termGeVar_sound ⟨1, by omega⟩ a hage (extendEnv 0 (fun _ => m))
    simp only [extendEnv] at hge
    refine ⟨tv - m, ?_⟩
    rw [term_eval_indep_y0 a ha0 (tv - m) 0 m]
    simp only [Term.eval, extendEnv]; omega
  · let tv := a.eval (extendEnv 0 (fun _ => m))
    have hge := termGeVar_sound ⟨1, by omega⟩ a hage (extendEnv 0 (fun _ => m))
    simp only [extendEnv] at hge
    refine ⟨tv - m, ?_⟩
    rw [term_eval_indep_y0 a ha0 (tv - m) 0 m]
    simp only [Term.eval, extendEnv]; omega

/-- 5. Diophantine / Higher / EPNF shared verdict. -/
def verdictDioph (k : Nat) (φ : Formula 0) : Verdict :=
  match φ.toEPNF with
  | .ex false p =>
    if checkExEqUnsat p || (checkExEqOne p).1 || (checkExSuccEq p).1 then .unsat
    else if (checkExEqOne p).2 || (checkExSuccEq p).2 then .allLe 1
    else match p with
    | .qf (.eq a b) =>
      if ex1LinDivUnsatAbove k a b || ex1SqSandwichUnsatAbove k a b then .allLe k
      else if ex1ShiftSatAbove0 a b then .infMany (some 1)
      else .unknown
    | .ex (.qf (.eq a b)) =>
      if ex2ShiftSatAbove0 a b then .infMany (some 1) else .unknown
    | .all (.all (.qf (.neq a b))) =>
      if exAllAllNeqRefute a b || exAllAllNeqPair13 a b || exAllAllNeqPair13 b a then .unsat else .unknown
    | .all (.ex (.qf (.eq a b))) =>
      if exAllExRefute a b || exAllExUnsatPair a b || exAllExUnsatPair b a then .unsat else .unknown
    | _ => .unknown
  | .ex true p =>
    if checkExEqUnsat p || (checkExEqOne p).1 || (checkExSuccEq p).1 then .infMany (some 0)
    else match p with
    | .qf (.eq a b) =>
      if ex1UnsatAtPoly 0 a b then .satAt 0
      else if ex1UnsatAtPoly 1 a b then .satAt 1
      else if ex1UnsatAtPoly 2 a b then .satAt 2
      else if ex1UnsatAtPoly 3 a b then .satAt 3
      else if ex1UnsatAtPoly 4 a b then .satAt 4
      else if ex1UnsatAtPoly 5 a b then .satAt 5
      else if ex1ShiftSatAbove0 a b then .allLe 0
      else if ex1Surjective a b then .unsat
      else if ex1LinDivUnsatAbove k a b || ex1SqSandwichUnsatAbove k a b then .infMany (some (k + 1))
      else .unknown
    | .ex (.qf (.eq a b)) =>
      if ex2ShiftSatAbove0 a b then .allLe 0 else .unknown
    | .qf (.neq a b) =>
      if decideQFUnsat (.eq (termSubstYConst 2 a) (termSubstYConst 2 b)) then .unsat
      else if twoPointRefutesEq a b then .allLe 0 else .unknown
    | .all (.all (.qf (.neq a b))) =>
      if exAllAllNeqRefute a b || exAllAllNeqPair13 a b || exAllAllNeqPair13 b a then .infMany (some 0) else .unknown
    | .all (.ex (.qf (.eq a b))) =>
      if exAllExRefute a b || exAllExUnsatPair a b || exAllExUnsatPair b a then .infMany (some 0) else .unknown
    | _ => .unknown
  | .qf _ => .unknown

theorem verdictDioph_sound (k : Nat) (φ : Formula 0) : (verdictDioph k φ).Holds φ := by
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  have helperUnsat : ∀ (p : PNF 1),
      (checkExEqUnsat p || (checkExEqOne p).1 || (checkExSuccEq p).1) = true →
      ∀ env, ¬ p.eval env := by
    intro p h env
    simp only [Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · exact checkExEqUnsat_sound p h1 env
    · exact checkExEqOne_unsat p h2 env
    · exact checkExSuccEq_unsat p h3 env
  unfold verdictDioph
  cases he : φ.toEPNF with
  | qf _ => trivial
  | ex neg p =>
    cases neg with
    | false =>
      dsimp only
      split
      · rename_i hu
        intro m hm
        have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
        rcases hsat with ⟨v, hv⟩
        exact helperUnsat p hu (extendEnv v (fun _ => m)) hv
      · split
        · rename_i hx1
          intro m hm
          have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
          rcases hsat with ⟨v, hv⟩
          simp only [Bool.or_eq_true] at hx1
          rcases hx1 with h1 | h2
          · have := checkExEqOne_x1 p h1 (extendEnv v (fun _ => m)) hv; simp [extendEnv] at this; omega
          · have := checkExSuccEq_x1 p h2 (extendEnv v (fun _ => m)) hv; simp [extendEnv] at this; omega
        · cases p with
          | qf q =>
            cases q with
            | eq a b =>
              dsimp only
              split
              · rename_i hle
                intro m hm
                by_cases hmk : m ≤ k
                · exact hmk
                · exfalso
                  have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
                  simp only [Bool.or_eq_true] at hle
                  rcases hle with h1 | h2
                  · exact ex1LinDivUnsatAbove_sound k a b h1 m (by omega) hsat
                  · exact ex1SqSandwichUnsatAbove_sound k a b h2 m (by omega) hsat
              · split
                · rename_i hsh
                  have hall : ∀ m : Nat, Sat φ (m + 1) := fun m =>
                    (hm_epnf (m + 1)).mp (by rw [he]; exact ex1ShiftSatAbove0_sound a b hsh m)
                  exact ⟨fun N => ⟨N + 1, by omega, hall N⟩, fun w hw => by cases hw; exact hall 0⟩
                · trivial
            | _ => trivial
          | ex p1 =>
            cases p1 with
            | qf q =>
              cases q with
              | eq a b =>
                dsimp only
                split
                · rename_i hsh
                  have hall : ∀ m : Nat, Sat φ (m + 1) := fun m =>
                    (hm_epnf (m + 1)).mp (by rw [he]; exact ex2ShiftSatAbove0_sound a b hsh m)
                  exact ⟨fun N => ⟨N + 1, by omega, hall N⟩, fun w hw => by cases hw; exact hall 0⟩
                · trivial
              | _ => trivial
            | _ => trivial
          | all p1 =>
            cases p1 with
            | all p2 =>
              cases p2 with
              | qf q =>
                cases q with
                | neq a b =>
                  dsimp only
                  split
                  · rename_i hne
                    simp only [Bool.or_eq_true] at hne
                    intro m hm
                    have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
                    rcases hsat with ⟨y1, hy1⟩
                    rcases hne with (h0 | h1) | h2
                    · exact exAllAllNeqRefute_sound a b h0 m y1 hy1
                    · rcases exAllAllNeqPair13_sound a b h1 m y1 with ⟨y2, y3, heq⟩; exact hy1 y2 y3 heq
                    · rcases exAllAllNeqPair13_sound b a h2 m y1 with ⟨y2, y3, heq⟩; exact hy1 y2 y3 heq.symm
                  · trivial
                | _ => trivial
              | _ => trivial
            | ex p2 =>
              cases p2 with
              | qf q =>
                cases q with
                | eq a b =>
                  dsimp only
                  split
                  · rename_i hu
                    simp only [Bool.or_eq_true] at hu
                    intro m hm
                    have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
                    rcases hsat with ⟨y1, hy1⟩
                    rcases hu with (h0 | h1) | h2
                    · exact exAllExRefute_sound a b h0 m y1 hy1
                    · rcases exAllExUnsatPair_sound a b h1 m y1 with ⟨y2, hy2⟩
                      rcases hy1 y2 with ⟨y3, hy3⟩; exact hy2 y3 hy3
                    · rcases exAllExUnsatPair_sound b a h2 m y1 with ⟨y2, hy2⟩
                      rcases hy1 y2 with ⟨y3, hy3⟩; exact hy2 y3 hy3.symm
                  · trivial
                | _ => trivial
              | _ => trivial
            | _ => trivial
    | true =>
      dsimp only
      split
      · rename_i hu
        have hall : ∀ n, Sat φ n := fun n => (hm_epnf n).mp (by
          rw [he]; rintro ⟨v, hv⟩; exact helperUnsat p hu (extendEnv v (fun _ => n)) hv)
        exact ⟨fun N => ⟨N + 1, by omega, hall (N + 1)⟩, fun w hw => by cases hw; exact hall 0⟩
      · cases p with
        | qf q =>
          cases q with
          | eq a b =>
            have satAt : ∀ w : Nat, ex1UnsatAtPoly w a b = true → Sat φ w := fun w hw =>
              (hm_epnf w).mp (by rw [he]; exact ex1UnsatAtPoly_sound w a b hw)
            dsimp only
            split
            · rename_i h0; exact satAt 0 h0
            · split
              · rename_i h1; exact satAt 1 h1
              · split
                · rename_i h2; exact satAt 2 h2
                · split
                  · rename_i h3; exact satAt 3 h3
                  · split
                    · rename_i h4; exact satAt 4 h4
                    · split
                      · rename_i h5; exact satAt 5 h5
                      · split
                        · rename_i hsh
                          intro m hm
                          cases m with
                          | zero => exact Nat.le_refl 0
                          | succ m' =>
                            exfalso
                            have hsat := (hm_epnf (m' + 1)).mpr hm; rw [he] at hsat
                            exact hsat (ex1ShiftSatAbove0_sound a b hsh m')
                        · split
                          · rename_i hsurj
                            intro m hm
                            have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
                            exact hsat (ex1Surjective_sound a b hsurj m)
                          · split
                            · rename_i hle
                              simp only [Bool.or_eq_true] at hle
                              have hall : ∀ n : Nat, n > k → Sat φ n := fun n hn => (hm_epnf n).mp (by
                                rw [he]
                                rcases hle with h1 | h2
                                · exact ex1LinDivUnsatAbove_sound k a b h1 n hn
                                · exact ex1SqSandwichUnsatAbove_sound k a b h2 n hn)
                              exact ⟨fun N => ⟨max N k + 1, by omega, hall (max N k + 1) (by omega)⟩,
                                     fun w hw => by cases hw; exact hall (k + 1) (by omega)⟩
                            · trivial
          | neq a b =>
            dsimp only
            split
            · rename_i hu2
              intro m hm
              have hsat := (hm_epnf m).mpr hm; rw [he] at hsat
              have hne : a.eval (extendEnv 2 (fun _ => m)) ≠ b.eval (extendEnv 2 (fun _ => m)) := by
                have := decideQFUnsat_sound (.eq (termSubstYConst 2 a) (termSubstYConst 2 b)) hu2 m
                simp only [Sat, Formula.eval, termSubstYConst_eval] at this
                exact this
              exact hsat ⟨2, hne⟩
            · split
              · rename_i htp
                intro m hm
                cases m with
                | zero => exact Nat.le_refl 0
                | succ m' =>
                  exfalso
                  have hsat := (hm_epnf (m' + 1)).mpr hm; rw [he] at hsat
                  have hall : ∀ y : Nat, a.eval (extendEnv y (envShiftX1 (fun _ => m'))) =
                      b.eval (extendEnv y (envShiftX1 (fun _ => m'))) := by
                    intro y
                    have hshift : envShiftX1 (fun _ : Fin 1 => m') = (fun _ : Fin 1 => m' + 1) := by
                      funext i; rcases i with ⟨iv, hiv⟩; match iv with | 0 => rfl | iv' + 1 => omega
                    rw [hshift]
                    by_cases heq : a.eval (extendEnv y (fun _ => m' + 1)) = b.eval (extendEnv y (fun _ => m' + 1))
                    · exact heq
                    · exact False.elim (hsat ⟨y, heq⟩)
                  exact twoPointRefutesEq_sound a b htp (fun _ => m') hall
              · trivial
          | _ => trivial
        | ex p1 =>
          cases p1 with
          | qf q =>
            cases q with
            | eq a b =>
              dsimp only
              split
              · rename_i hsh
                intro m hm
                cases m with
                | zero => exact Nat.le_refl 0
                | succ m' =>
                  exfalso
                  have hsat := (hm_epnf (m' + 1)).mpr hm; rw [he] at hsat
                  exact hsat (ex2ShiftSatAbove0_sound a b hsh m')
              · trivial
            | _ => trivial
          | _ => trivial
        | all p1 =>
          cases p1 with
          | all p2 =>
            cases p2 with
            | qf q =>
              cases q with
              | neq a b =>
                dsimp only
                split
                · rename_i hne
                  simp only [Bool.or_eq_true] at hne
                  have hall : ∀ n, Sat φ n := fun n => (hm_epnf n).mp (by
                    rw [he]; rintro ⟨y1, hy1⟩
                    rcases hne with (h0 | h1) | h2
                    · exact exAllAllNeqRefute_sound a b h0 n y1 hy1
                    · rcases exAllAllNeqPair13_sound a b h1 n y1 with ⟨y2, y3, heq⟩; exact hy1 y2 y3 heq
                    · rcases exAllAllNeqPair13_sound b a h2 n y1 with ⟨y2, y3, heq⟩; exact hy1 y2 y3 heq.symm)
                  exact ⟨fun N => ⟨N + 1, by omega, hall (N + 1)⟩, fun w hw => by cases hw; exact hall 0⟩
                · trivial
              | _ => trivial
            | _ => trivial
          | ex p2 =>
            cases p2 with
            | qf q =>
              cases q with
              | eq a b =>
                dsimp only
                split
                · rename_i hu
                  simp only [Bool.or_eq_true] at hu
                  have hall : ∀ n, Sat φ n := fun n => (hm_epnf n).mp (by
                    rw [he]; rintro ⟨y1, hy1⟩
                    rcases hu with (h0 | h1) | h2
                    · exact exAllExRefute_sound a b h0 n y1 hy1
                    · rcases exAllExUnsatPair_sound a b h1 n y1 with ⟨y2, hy2⟩
                      rcases hy1 y2 with ⟨y3, hy3⟩; exact hy2 y3 hy3
                    · rcases exAllExUnsatPair_sound b a h2 n y1 with ⟨y2, hy2⟩
                      rcases hy1 y2 with ⟨y3, hy3⟩; exact hy2 y3 hy3.symm)
                  exact ⟨fun N => ⟨N + 1, by omega, hall (N + 1)⟩, fun w hw => by cases hw; exact hall 0⟩
                · trivial
              | _ => trivial
            | _ => trivial
          | _ => trivial

/-- Base shared verdict decider (without `∃(∧)` recursion). -/
def decideVerdictBase (exBound k : Nat) (φ : Formula 0) : Verdict :=
  (verdictNoFreeVar φ)
    |>.orElse (verdictEval exBound k φ)
    |>.orElse (verdictPolyQF φ)
    |>.orElse (verdictPNF φ)
    |>.orElse (verdictDioph k φ)

theorem decideVerdictBase_sound (exBound k : Nat) (φ : Formula 0) :
    (decideVerdictBase exBound k φ).Holds φ :=
  Verdict.orElse_sound
    (Verdict.orElse_sound
      (Verdict.orElse_sound
        (Verdict.orElse_sound
          (verdictNoFreeVar_sound φ)
          (verdictEval_sound exBound k φ))
        (verdictPolyQF_sound φ))
      (verdictPNF_sound φ))
    (verdictDioph_sound k φ)

/-- Shift a `Verdict` for `ψ(y)` to `φ(x) ↔ ∃ y, x = y + 1 ∧ ψ(y)`. -/
def Verdict.shiftSucc : Verdict → Verdict
  | .unknown     => .unknown
  | .unsat       => .unsat
  | .constSat    => .unknown
  | .satAt w     => .satAt (w + 1)
  | .minSatAt w  => .minSatAt (w + 1)
  | .uniqSatAt w => .uniqSatAt (w + 1)
  | .allLe b     => .allLe (b + 1)
  | .multi opt   => .multi (opt.map (· + 1))
  | .infMany opt => .infMany (opt.map (· + 1))

theorem Verdict.shiftSucc_sound {φ ψ : Formula 0} {v : Verdict}
    (heq : ∀ m : Nat, Sat φ m ↔ ∃ y : Nat, m = y + 1 ∧ Sat ψ y)
    (hv : v.Holds ψ) : v.shiftSucc.Holds φ := by
  cases v with
  | unknown => trivial
  | unsat =>
    intro m hm; rcases (heq m).mp hm with ⟨y, _, hy⟩; exact hv y hy
  | constSat => trivial
  | satAt w => exact (heq (w + 1)).mpr ⟨w, rfl, hv⟩
  | minSatAt w =>
    refine ⟨(heq (w + 1)).mpr ⟨w, rfl, hv.1⟩, fun m hm => ?_⟩
    rcases (heq m).mp hm with ⟨y, rfl, hy⟩
    have := hv.2 y hy; omega
  | uniqSatAt w =>
    refine ⟨(heq (w + 1)).mpr ⟨w, rfl, hv.1⟩, fun m hm => ?_⟩
    rcases (heq m).mp hm with ⟨y, rfl, hy⟩
    have := hv.2 y hy; omega
  | allLe b =>
    intro m hm; rcases (heq m).mp hm with ⟨y, rfl, hy⟩
    have := hv y hy; omega
  | multi opt =>
    refine ⟨?_, ?_⟩
    · rcases hv.1 with ⟨a, b, hab, ha, hb⟩
      exact ⟨a + 1, b + 1, by omega, (heq (a + 1)).mpr ⟨a, rfl, ha⟩, (heq (b + 1)).mpr ⟨b, rfl, hb⟩⟩
    · intro w hw
      cases opt with
      | none => simp at hw
      | some w0 =>
        simp only [Option.map_some, Option.some.injEq] at hw; subst hw
        exact (heq (w0 + 1)).mpr ⟨w0, rfl, hv.2 w0 rfl⟩
  | infMany opt =>
    refine ⟨?_, ?_⟩
    · intro N
      rcases hv.1 N with ⟨m, hm, hsat⟩
      exact ⟨m + 1, by omega, (heq (m + 1)).mpr ⟨m, rfl, hsat⟩⟩
    · intro w hw
      cases opt with
      | none => simp at hw
      | some w0 =>
        simp only [Option.map_some, Option.some.injEq] at hw; subst hw
        exact (heq (w0 + 1)).mpr ⟨w0, rfl, hv.2 w0 rfl⟩

theorem Verdict.holds_of_equiv {φ ψ : Formula 0} {v : Verdict}
    (heq : ∀ m : Nat, Sat φ m ↔ Sat ψ m) (hv : v.Holds ψ) : v.Holds φ := by
  cases v with
  | unknown => trivial
  | unsat => intro m hm; exact hv m ((heq m).mp hm)
  | constSat => intro m; rw [heq m, heq 0]; exact hv m
  | satAt w => exact (heq w).mpr hv
  | minSatAt w => exact ⟨(heq w).mpr hv.1, fun m hm => hv.2 m ((heq m).mp hm)⟩
  | uniqSatAt w => exact ⟨(heq w).mpr hv.1, fun m hm => hv.2 m ((heq m).mp hm)⟩
  | allLe b => intro m hm; exact hv m ((heq m).mp hm)
  | multi opt =>
    exact ⟨let ⟨a, b, hab, ha, hb⟩ := hv.1; ⟨a, b, hab, (heq a).mpr ha, (heq b).mpr hb⟩,
           fun w hw => (heq w).mpr (hv.2 w hw)⟩
  | infMany opt =>
    exact ⟨fun N => let ⟨m, hm, hs⟩ := hv.1 N; ⟨m, hm, (heq m).mpr hs⟩,
           fun w hw => (heq w).mpr (hv.2 w hw)⟩

/-- 6. `∃(∧)` elimination (`x = S(y1)`, `0 ≠ y1`, `y1 = 0`) lifting `decideVerdictBase`. -/
def verdictExAnd (exBound k : Nat) (φ : Formula 0) : Verdict :=
  match φ.toEPNF with
  | .ex false (.qf (.and c1 c2)) =>
    if isXEqSuccY c1 then
      (decideVerdictBase exBound k (qfToFormula (qfSubstXSuccY c2))).shiftSucc
    else if isXEqSuccY c2 then
      (decideVerdictBase exBound k (qfToFormula (qfSubstXSuccY c1))).shiftSucc
    else if isYNeqZero c1 then
      decideVerdictBase exBound k (.ex (qfToFormula (qfSubstYSucc c2)))
    else if isYNeqZero c2 then
      decideVerdictBase exBound k (.ex (qfToFormula (qfSubstYSucc c1)))
    else if isYEqZero c1 then
      decideVerdictBase exBound k (qfToFormula (qfSubstYZero c2))
    else if isYEqZero c2 then
      decideVerdictBase exBound k (qfToFormula (qfSubstYZero c1))
    else .unknown
  | _ => .unknown

theorem verdictExAnd_sound (exBound k : Nat) (φ : Formula 0) :
    (verdictExAnd exBound k φ).Holds φ := by
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold verdictExAnd
  cases he : φ.toEPNF with
  | qf _ => trivial
  | ex neg p =>
    cases neg with
    | true => trivial
    | false =>
      cases p with
      | qf q =>
        cases q with
        | and c1 c2 =>
          dsimp only
          have heq12 : ∀ n, Sat φ n ↔ ∃ v, c1.eval (extendEnv v (fun _ => n)) ∧ c2.eval (extendEnv v (fun _ => n)) := by
            intro n; have := (hm_epnf n).symm; rw [he] at this; exact this
          have heq21 : ∀ n, Sat φ n ↔ ∃ v, c2.eval (extendEnv v (fun _ => n)) ∧ c1.eval (extendEnv v (fun _ => n)) := by
            intro n; rw [heq12 n]; exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h2, h1⟩ => ⟨v, h1, h2⟩⟩
          have liftXSucc : ∀ (ca cb : QF 1), isXEqSuccY ca = true →
              (∀ n, Sat φ n ↔ ∃ v, ca.eval (extendEnv v (fun _ => n)) ∧ cb.eval (extendEnv v (fun _ => n))) →
              (decideVerdictBase exBound k (qfToFormula (qfSubstXSuccY cb))).shiftSucc.Holds φ := by
            intro ca cb hca heq
            apply Verdict.shiftSucc_sound _ (decideVerdictBase_sound exBound k _)
            intro m; rw [heq m]
            constructor
            · rintro ⟨y, hya, hyb⟩
              have hmy := (isXEqSuccY_eval ca hca y m).mp hya
              subst hmy
              exact ⟨y, rfl, (qfToFormula_eval _ _).mpr ((qfSubstXSuccY_eval cb y).mpr hyb)⟩
            · rintro ⟨y, rfl, hy⟩
              exact ⟨y, (isXEqSuccY_eval ca hca y (y + 1)).mpr rfl,
                     (qfSubstXSuccY_eval cb y).mp ((qfToFormula_eval _ _).mp hy)⟩
          have liftYNeq0 : ∀ (ca cb : QF 1), isYNeqZero ca = true →
              (∀ n, Sat φ n ↔ ∃ v, ca.eval (extendEnv v (fun _ => n)) ∧ cb.eval (extendEnv v (fun _ => n))) →
              (decideVerdictBase exBound k (.ex (qfToFormula (qfSubstYSucc cb)))).Holds φ := by
            intro ca cb hca heq
            apply Verdict.holds_of_equiv _ (decideVerdictBase_sound exBound k _)
            intro n; rw [heq n]
            constructor
            · rintro ⟨y, hya, hyb⟩
              have hy0 := (isYNeqZero_eval ca hca y n).mp hya
              cases y with
              | zero => exact absurd rfl hy0
              | succ y' => exact ⟨y', (qfToFormula_eval _ _).mpr ((qfSubstYSucc_eval cb y' n).mpr hyb)⟩
            · rintro ⟨y', hy'⟩
              exact ⟨y' + 1, (isYNeqZero_eval ca hca (y' + 1) n).mpr (Nat.succ_ne_zero y'),
                     (qfSubstYSucc_eval cb y' n).mp ((qfToFormula_eval _ _).mp hy')⟩
          have liftYZero : ∀ (ca cb : QF 1), isYEqZero ca = true →
              (∀ n, Sat φ n ↔ ∃ v, ca.eval (extendEnv v (fun _ => n)) ∧ cb.eval (extendEnv v (fun _ => n))) →
              (decideVerdictBase exBound k (qfToFormula (qfSubstYZero cb))).Holds φ := by
            intro ca cb hca heq
            apply Verdict.holds_of_equiv _ (decideVerdictBase_sound exBound k _)
            intro n; rw [heq n]
            constructor
            · rintro ⟨y, hya, hyb⟩
              have hy0 := (isYEqZero_eval ca hca y n).mp hya; subst hy0
              exact (qfToFormula_eval _ _).mpr ((qfSubstYZero_eval cb n).mpr hyb)
            · intro hn
              exact ⟨0, (isYEqZero_eval ca hca 0 n).mpr rfl,
                     (qfSubstYZero_eval cb n).mp ((qfToFormula_eval _ _).mp hn)⟩
          split
          · rename_i hc; exact liftXSucc c1 c2 hc heq12
          · split
            · rename_i hc; exact liftXSucc c2 c1 hc heq21
            · split
              · rename_i hc; exact liftYNeq0 c1 c2 hc heq12
              · split
                · rename_i hc; exact liftYNeq0 c2 c1 hc heq21
                · split
                  · rename_i hc; exact liftYZero c1 c2 hc heq12
                  · split
                    · rename_i hc; exact liftYZero c2 c1 hc heq21
                    · trivial
        | _ => trivial
      | _ => trivial

/-- Combined shared verdict decider for both `Rayo_FOA` and `Mayo_FOA`. -/
def decideVerdict (exBound k : Nat) (φ : Formula 0) : Verdict :=
  (decideVerdictBase exBound k φ).orElse (verdictExAnd exBound k φ)

theorem decideVerdict_sound (exBound k : Nat) (φ : Formula 0) :
    (decideVerdict exBound k φ).Holds φ :=
  Verdict.orElse_sound (decideVerdictBase_sound exBound k φ) (verdictExAnd_sound exBound k φ)

theorem decideVerdict_rayo (exBound k : Nat) (φ : Formula 0)
    (h : (decideVerdict exBound k φ).boundsRayo k = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k :=
  Verdict.boundsRayo_sound (decideVerdict_sound exBound k φ) h

theorem decideVerdict_mayo (exBound k : Nat) (φ : Formula 0)
    (h : (decideVerdict exBound k φ).boundsMayo k = true) :
    ∀ m : Nat, MinSol φ m → m ≤ k :=
  Verdict.boundsMayo_sound (decideVerdict_sound exBound k φ) h

/-- Holdouts of `l` under `decideVerdict` for BOTH `Rayo` and `Mayo` simultaneously
    (formulas not bounded for BOTH `Rayo` and `Mayo`). -/
def holdoutsVerdictBoth (exBound k : Nat) (l : List (Formula 0)) : List (Formula 0) :=
  l.filter (fun f =>
    let v := decideVerdict exBound k f
    !(v.boundsRayo k && v.boundsMayo k))

/-- Unified driver theorem proving BOTH `IsRayoFOA n k` and `IsMayoFOA n k` in a single pass
    over `enumPrunedFormulas 0 n` using `decideVerdict`. -/
theorem isRayoAndMayo_of_pruned (n k exBound : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : UniqueSol champ k)
    (h_prev_rayo : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ k)
    (h_prev_mayo : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsVerdictBoth exBound k (enumPrunedFormulas 0 n),
      (∀ m, UniqueSol φ m → m ≤ k) ∧ (∀ m, MinSol φ m → m ≤ k)) :
    IsRayoFOA n k ∧ IsMayoFOA n k := by
  constructor
  · refine ⟨⟨champ, h_size, h_champ⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumPrunedExact_step n φ hφsz m hm with ⟨s', hs', ψ, hψsz, hψu⟩ | ⟨ψ, hψmem, hψu⟩
    · exact h_prev_rayo s' hs' ψ hψsz m hψu
    · have hψmem' : ψ ∈ enumPrunedFormulas 0 n := by
        simp only [enumPrunedExact, List.mem_filter] at hψmem; exact hψmem.1
      cases hb : ((decideVerdict exBound k ψ).boundsRayo k && (decideVerdict exBound k ψ).boundsMayo k) with
      | true =>
        simp only [Bool.and_eq_true] at hb
        exact decideVerdict_rayo exBound k ψ hb.1 m hψu
      | false =>
        have hho : ψ ∈ holdoutsVerdictBoth exBound k (enumPrunedFormulas 0 n) := by
          simp only [holdoutsVerdictBoth, List.mem_filter]; exact ⟨hψmem', by simp [hb]⟩
        exact (h_holdouts ψ hho).1 m hψu
  · refine ⟨⟨champ, h_size, h_champ.toMinSol⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumPrunedExact_step_mayo n φ hφsz m hm with ⟨s', hs', ψ, hψsz, hψm⟩ | ⟨ψ, hψmem, hψm⟩
    · exact h_prev_mayo s' hs' ψ hψsz m hψm
    · cases hb : ((decideVerdict exBound k ψ).boundsRayo k && (decideVerdict exBound k ψ).boundsMayo k) with
      | true =>
        simp only [Bool.and_eq_true] at hb
        exact decideVerdict_mayo exBound k ψ hb.2 m hψm
      | false =>
        have hho : ψ ∈ holdoutsVerdictBoth exBound k (enumPrunedFormulas 0 n) := by
          simp only [holdoutsVerdictBoth, List.mem_filter]; exact ⟨hψmem, by simp [hb]⟩
        exact (h_holdouts ψ hho).2 m hψm

end RayoFOA
