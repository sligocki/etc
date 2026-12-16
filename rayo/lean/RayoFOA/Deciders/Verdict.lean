import RayoFOA.Mayo
import RayoFOA.Deciders.PolyPos
import RayoFOA.Deciders.UnivInst

/-!
# Shared Negation-Closed `Verdict` Framework for `Rayo_FOA` and `Mayo_FOA`

Deciders return a `Verdict` describing what was proven about a predicate
`P : Nat → Prop` (in particular `Sat φ` or the positive EPNF core `∃v. p`).

`Verdict` is closed under negation (`Verdict.neg`):
- `unsat ↔ satAll`
- `satAt w ↔ unsatAt w`
- `allLe b ↔ satAbove b`
- `constSat ↔ constSat`

So EPNF deciders only analyze the positive core `p : PNF 1` once, and
`if neg then v.neg else v` handles both `∃...` and `¬∃...` uniformly.
-/

namespace RayoFOA

inductive Verdict where
  | unknown                   -- no conclusion
  | unsat                     -- ∀ m, ¬ P m
  | satAll                    -- ∀ m, P m
  | constSat                  -- ∀ m, P m ↔ P 0 (independent of x)
  | satAt (w : Nat)           -- P w
  | unsatAt (w : Nat)         -- ¬ P w (anti-witness)
  | minSatAt (w : Nat)        -- P w ∧ ∀ m, P m → w ≤ m
  | uniqSatAt (w : Nat)       -- P w ∧ ∀ m, P m → m = w
  | allLe (b : Nat)           -- ∀ m, P m → m ≤ b
  | satAbove (b : Nat)        -- ∀ m > b, P m
  | multi (w : Option Nat)    -- ∃ a ≠ b, P a ∧ P b (and if `some w`, P w)
  | infMany (w : Option Nat)  -- ∀ N, ∃ m > N, P m (and if `some w`, P w)
  deriving DecidableEq, Repr

/-- Semantics of a `Verdict` for a predicate `P : Nat → Prop`. -/
def Verdict.HoldsP (P : Nat → Prop) : Verdict → Prop
  | .unknown     => True
  | .unsat       => ∀ m : Nat, ¬ P m
  | .satAll      => ∀ m : Nat, P m
  | .constSat    => ∀ m : Nat, P m ↔ P 0
  | .satAt w     => P w
  | .unsatAt w   => ¬ P w
  | .minSatAt w  => P w ∧ ∀ m : Nat, P m → w ≤ m
  | .uniqSatAt w => P w ∧ ∀ m : Nat, P m → m = w
  | .allLe b     => ∀ m : Nat, P m → m ≤ b
  | .satAbove b  => ∀ m : Nat, b < m → P m
  | .multi opt   => (∃ a b : Nat, a ≠ b ∧ P a ∧ P b) ∧ (∀ w, opt = some w → P w)
  | .infMany opt => (∀ N : Nat, ∃ m > N, P m) ∧ (∀ w, opt = some w → P w)

/-- Semantics of a `Verdict` for a formula `φ`. -/
def Verdict.Holds (φ : Formula 0) (v : Verdict) : Prop :=
  v.HoldsP (Sat φ)

/-- Negate a `Verdict` (for `¬P` given a verdict on `P`). -/
def Verdict.neg : Verdict → Verdict
  | .unknown     => .unknown
  | .unsat       => .satAll
  | .satAll      => .unsat
  | .constSat    => .constSat
  | .satAt w     => .unsatAt w
  | .unsatAt w   => .satAt w
  | .minSatAt _  => .unknown
  | .uniqSatAt _ => .unknown
  | .allLe b     => .satAbove b
  | .satAbove b  => .allLe b
  | .multi _     => .unknown
  | .infMany _   => .unknown

theorem Verdict.neg_sound {P : Nat → Prop} {v : Verdict} (hv : v.HoldsP P) :
    v.neg.HoldsP (fun m => ¬ P m) := by
  cases v with
  | unknown => trivial
  | unsat => exact hv
  | satAll => intro m h; exact h (hv m)
  | constSat => intro m; exact not_congr (hv m)
  | satAt w => intro h; exact h hv
  | unsatAt w => exact hv
  | minSatAt _ => trivial
  | uniqSatAt _ => trivial
  | allLe b => intro m hgt hm; have := hv m hm; omega
  | satAbove b =>
    intro m hnm
    by_cases hle : m ≤ b
    · exact hle
    · exact False.elim (hnm (hv m (by omega)))
  | multi _ => trivial
  | infMany _ => trivial

/-- Whether `v` is strong enough to prove `∀ m, UniqueSol φ m → m ≤ k`. -/
def Verdict.boundsRayo (k : Nat) : Verdict → Bool
  | .unknown     => false
  | .unsat       => true
  | .satAll      => true
  | .constSat    => true
  | .satAt w     => w ≤ k
  | .unsatAt _   => false
  | .minSatAt w  => w ≤ k
  | .uniqSatAt w => w ≤ k
  | .allLe b     => b ≤ k
  | .satAbove _  => true
  | .multi _     => true
  | .infMany _   => true

/-- Whether `v` is strong enough to prove `∀ m, MinSol φ m → m ≤ k`. -/
def Verdict.boundsMayo (k : Nat) : Verdict → Bool
  | .unknown          => false
  | .unsat            => true
  | .satAll           => true
  | .constSat         => true
  | .satAt w          => w ≤ k
  | .unsatAt _        => false
  | .minSatAt w       => w ≤ k
  | .uniqSatAt w      => w ≤ k
  | .allLe b          => b ≤ k
  | .satAbove b       => b + 1 ≤ k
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
  | satAll =>
    have := hm.2 0 (hv 0); have := hm.2 1 (hv 1); omega
  | constSat =>
    have h0 : Sat φ 0 := (hv m).mp hm.1
    have h1 : Sat φ 1 := (hv 1).mpr h0
    have := hm.2 0 h0; have := hm.2 1 h1; omega
  | satAt w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv; omega
  | unsatAt _ => simp [Verdict.boundsRayo] at hb
  | minSatAt w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | uniqSatAt w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | allLe b =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hv m hm.1; omega
  | satAbove b =>
    have := hm.2 (b + 1) (hv (b + 1) (by omega))
    have := hm.2 (b + 2) (hv (b + 2) (by omega)); omega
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
  | satAll => have := hm.2 0 (hv 0); omega
  | constSat =>
    have h0 : Sat φ 0 := (hv m).mp hm.1
    have := hm.2 0 h0; omega
  | satAt w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv; omega
  | unsatAt _ => simp [Verdict.boundsMayo] at hb
  | minSatAt w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | uniqSatAt w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv.1; omega
  | allLe b =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hv m hm.1; omega
  | satAbove b =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 (b + 1) (hv (b + 1) (by omega)); omega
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

/-- Chain two verdict deciders: keep `v1` if it bounds both `Rayo` and `Mayo` at `k`, else try `v2`. -/
def Verdict.orElse (k : Nat) (v1 v2 : Verdict) : Verdict :=
  if v1.boundsRayo k && v1.boundsMayo k then v1 else v2

theorem Verdict.orElse_soundP {P : Nat → Prop} {k : Nat} {v1 v2 : Verdict}
    (h1 : v1.HoldsP P) (h2 : v2.HoldsP P) : (v1.orElse k v2).HoldsP P := by
  unfold Verdict.orElse
  split
  · exact h1
  · exact h2

theorem Verdict.orElse_sound {φ : Formula 0} {k : Nat} {v1 v2 : Verdict}
    (h1 : v1.Holds φ) (h2 : v2.Holds φ) : (v1.orElse k v2).Holds φ :=
  Verdict.orElse_soundP h1 h2

theorem Verdict.holdsP_of_iff {P Q : Nat → Prop} {v : Verdict}
    (heq : ∀ m : Nat, P m ↔ Q m) (hv : v.HoldsP Q) : v.HoldsP P := by
  cases v with
  | unknown => trivial
  | unsat => intro m hm; exact hv m ((heq m).mp hm)
  | satAll => intro m; exact (heq m).mpr (hv m)
  | constSat => intro m; rw [heq m, heq 0]; exact hv m
  | satAt w => exact (heq w).mpr hv
  | unsatAt w => intro hw; exact hv ((heq w).mp hw)
  | minSatAt w => exact ⟨(heq w).mpr hv.1, fun m hm => hv.2 m ((heq m).mp hm)⟩
  | uniqSatAt w => exact ⟨(heq w).mpr hv.1, fun m hm => hv.2 m ((heq m).mp hm)⟩
  | allLe b => intro m hm; exact hv m ((heq m).mp hm)
  | satAbove b => intro m hgt; exact (heq m).mpr (hv m hgt)
  | multi opt =>
    exact ⟨let ⟨a, b, hab, ha, hb⟩ := hv.1; ⟨a, b, hab, (heq a).mpr ha, (heq b).mpr hb⟩,
           fun w hw => (heq w).mpr (hv.2 w hw)⟩
  | infMany opt =>
    exact ⟨fun N => let ⟨m, hm, hs⟩ := hv.1 N; ⟨m, hm, (heq m).mpr hs⟩,
           fun w hw => (heq w).mpr (hv.2 w hw)⟩

theorem Verdict.holds_of_equiv {φ ψ : Formula 0} {v : Verdict}
    (heq : ∀ m : Nat, Sat φ m ↔ Sat ψ m) (hv : v.Holds ψ) : v.Holds φ :=
  Verdict.holdsP_of_iff heq hv

/-! ## Shared Verdict-Producing Deciders -/

/-- 1. No free variable → `constSat`. -/
def verdictNoFreeVar (φ : Formula 0) : Verdict :=
  if !φ.usesFreeVar then .constSat else .unknown

theorem verdictNoFreeVar_sound (φ : Formula 0) : (verdictNoFreeVar φ).Holds φ := by
  unfold verdictNoFreeVar
  cases hf : φ.usesFreeVar with
  | true => simp [Verdict.Holds, Verdict.HoldsP]
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Verdict.Holds, Verdict.HoldsP]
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

/-- 3. Quantifier-free polynomial asymptotic verdict. -/
def verdictPolyQF (φ : Formula 0) : Verdict :=
  match qfAsymptotic φ with
  | none => .unknown
  | some (false, B) =>
    if allFalseRange φ 0 B then .unsat else .allLe B
  | some (true, B) =>
    .satAbove B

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
        · have := (qfAsymptotic_sound φ false B hq m (by omega)).mp hm; simp at this
      · intro m hm
        by_cases hle : m ≤ B
        · exact hle
        · exfalso; have := (qfAsymptotic_sound φ false B hq m (by omega)).mp hm; simp at this
    | true =>
      intro m hgt
      exact (qfAsymptotic_sound φ true B hq m hgt).mpr rfl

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
  have satAt : ∀ w : Nat, (φ.toPNF.substX w).isAlwaysTrue = true → Sat φ w := fun w ht =>
    (φ.eval_toPNF (fun _ => w)).mp
      ((PNF.eval_substX w φ.toPNF (fun _ => w) rfl).mp (PNF.eval_of_isAlwaysTrue _ ht (fun _ => w)))
  unfold verdictPNF; dsimp only
  split
  · rename_i hf; intro m hm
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

/-! ## 5. Symmetric EPNF Positive-Core Decider (`verdictDiophPos` + `Verdict.neg`) -/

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

/-- Check if `t.eval env ≥ env 1` (at depth 1, where `var 1 = x`), including `x * x ≥ x`. -/
def termGeX1 : Term 1 → Bool
  | .var i => i.val == 1
  | .succ u => termGeX1 u
  | .add a b => termGeX1 a || termGeX1 b
  | .mul a b =>
    (termGeX1 a && (termMinWithOnes [] b ≥ 1 || termGeX1 b)) ||
    (termGeX1 b && termMinWithOnes [] a ≥ 1)
  | .zero => false

theorem termGeX1_sound (t : Term 1) (h : termGeX1 t = true) (env : Fin 2 → Nat) :
    env ⟨1, by omega⟩ ≤ t.eval env := by
  induction t with
  | zero => simp [termGeX1] at h
  | var i =>
    simp only [termGeX1, beq_iff_eq] at h
    have hi : i = ⟨1, by omega⟩ := Fin.ext h
    rw [hi]; exact Nat.le_refl _
  | succ u ih => simp only [termGeX1] at h; have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeX1, Bool.or_eq_true] at h; simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeX1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb1 | hb2⟩ | ⟨hb, ha1⟩
    · have h1 := iha ha
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 := iha ha; have h2 := ihb hb2
      cases hx : env ⟨1, by omega⟩ with
      | zero => exact Nat.zero_le _
      | succ k =>
        have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · have h1 := ihb hb
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
      have h3 : b.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Check if `∃y. a = b` is AlwaysTrue (one-sided helper). -/
def ex1SurjectiveOne (a b : Term 1) : Bool :=
  let y : Term 1 := .var ⟨0, by omega⟩
  let x : Term 1 := .var ⟨1, by omega⟩
  -- (1) `S(y) = t(x)` with `t ≥ 1`
  (a == .succ y && !b.usesVarAt 0 && termMinWithOnes [] b ≥ 1) ||
  -- (2) `y + x = t(x)` or `x + y = t(x)` with `t ≥ x`
  ((a == .add y x || a == .add x y) && !b.usesVarAt 0 && termGeX1 b) ||
  -- (3) `y + y = t(x)` with `t` always even
  (a == .add y y && !b.usesVarAt 0 && b.parity == some false) ||
  -- (4) `y + y = y + t(x)` or `t(x) + y`
  (a == .add y y && match b with
    | .add b1 b2 => (b1 == y && !b2.usesVarAt 0) || (b2 == y && !b1.usesVarAt 0)
    | _ => false) ||
  -- (5) `y * x = x * t(x)` or `t(x) * x`
  ((a == .mul y x || a == .mul x y) && match b with
    | .mul b1 b2 => (b1 == x && !b2.usesVarAt 0) || (b2 == x && !b1.usesVarAt 0)
    | _ => false)

def ex1Surjective (a b : Term 1) : Bool :=
  ex1SurjectiveOne a b || ex1SurjectiveOne b a

theorem ex1SurjectiveOne_sound (a b : Term 1) (h : ex1SurjectiveOne a b = true) (m : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => m)) = b.eval (extendEnv y (fun _ => m)) := by
  unfold ex1SurjectiveOne at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((⟨⟨rfl, hb0⟩, hb1⟩ | ⟨⟨rfl | rfl, hb0⟩, hbge⟩) | ⟨⟨rfl, hb0⟩, hpar⟩) | ⟨rfl, h4⟩) | ⟨rfl | rfl, h5⟩
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hge := termMinWithOnes_le [] b (extendEnv 0 (fun _ => m)) (by intro _ hi; simp at hi)
    refine ⟨tv - 1, ?_⟩; rw [term_eval_indep_y0 b hb0 (tv - 1) 0 m]; simp only [Term.eval, extendEnv]; omega
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hge := termGeX1_sound b hbge (extendEnv 0 (fun _ => m)); simp only [extendEnv] at hge
    refine ⟨tv - m, ?_⟩; rw [term_eval_indep_y0 b hb0 (tv - m) 0 m]; simp only [Term.eval, extendEnv]; omega
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hge := termGeX1_sound b hbge (extendEnv 0 (fun _ => m)); simp only [extendEnv] at hge
    refine ⟨tv - m, ?_⟩; rw [term_eval_indep_y0 b hb0 (tv - m) 0 m]; simp only [Term.eval, extendEnv]; omega
  · let tv := b.eval (extendEnv 0 (fun _ => m))
    have hev : tv % 2 = 0 := by simpa [tv] using Term.eval_parity b false hpar (extendEnv 0 (fun _ => m))
    refine ⟨tv / 2, ?_⟩; rw [term_eval_indep_y0 b hb0 (tv / 2) 0 m]; simp only [Term.eval, extendEnv]; omega
  · cases b with
    | add b1 b2 =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h4
      rcases h4 with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩
      · let tv := b2.eval (extendEnv 0 (fun _ => m))
        refine ⟨tv, ?_⟩; simp only [Term.eval, extendEnv]; rw [term_eval_indep_y0 b2 hb2 tv 0 m]
      · let tv := b1.eval (extendEnv 0 (fun _ => m))
        refine ⟨tv, ?_⟩; simp only [Term.eval, extendEnv]; rw [term_eval_indep_y0 b1 hb1 tv 0 m]
    | _ => simp at h4
  · cases b with
    | mul b1 b2 =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h5
      rcases h5 with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩
      · let tv := b2.eval (extendEnv 0 (fun _ => m))
        refine ⟨tv, ?_⟩; simp only [Term.eval, extendEnv]; rw [term_eval_indep_y0 b2 hb2 tv 0 m, Nat.mul_comm]
      · let tv := b1.eval (extendEnv 0 (fun _ => m))
        refine ⟨tv, ?_⟩; simp only [Term.eval, extendEnv]; rw [term_eval_indep_y0 b1 hb1 tv 0 m]
    | _ => simp at h5
  · cases b with
    | mul b1 b2 =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h5
      rcases h5 with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩
      · let tv := b2.eval (extendEnv 0 (fun _ => m))
        refine ⟨tv, ?_⟩; simp only [Term.eval, extendEnv]; rw [term_eval_indep_y0 b2 hb2 tv 0 m]
      · let tv := b1.eval (extendEnv 0 (fun _ => m))
        refine ⟨tv, ?_⟩; simp only [Term.eval, extendEnv]; rw [term_eval_indep_y0 b1 hb1 tv 0 m, Nat.mul_comm]
    | _ => simp at h5

theorem ex1Surjective_sound (a b : Term 1) (h : ex1Surjective a b = true) (m : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => m)) = b.eval (extendEnv y (fun _ => m)) := by
  unfold ex1Surjective at h
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact ex1SurjectiveOne_sound a b h1 m
  · rcases ex1SurjectiveOne_sound b a h2 m with ⟨y, hy⟩; exact ⟨y, hy.symm⟩

/-- Single positive-core EPNF decider on `p : PNF 1` (interpreting `∃v. p(v, x)`).
    Negated EPNFs (`¬∃v. p(v, x)`) are handled automatically via `Verdict.neg`! -/
def verdictDiophPos (k : Nat) (p : PNF 1) : Verdict :=
  if checkExEqUnsat p || (checkExEqOne p).1 || (checkExSuccEq p).1 then .unsat
  else if (checkExEqOne p).2 || (checkExSuccEq p).2 then .allLe 1
  else match p with
  | .qf (.eq a b) =>
    if ex1Surjective a b then .satAll
    else if ex1ShiftSatAbove0 a b then .satAbove 0
    else if ex1LinDivUnsatAbove k a b || ex1SqSandwichUnsatAbove k a b then .allLe k
    else .unknown
  | .qf (.neq a b) =>
    if decideQFUnsat (.eq (termSubstYConst 2 a) (termSubstYConst 2 b)) then .satAll
    else if twoPointRefutesEq a b then .satAbove 0
    else .unknown
  | .ex (.qf (.eq a b)) =>
    if ex2ShiftSatAbove0 a b then .satAbove 0 else .unknown
  | .all (.all (.qf (.neq a b))) =>
    if exAllAllNeqRefute a b || exAllAllNeqPair13 a b || exAllAllNeqPair13 b a then .unsat else .unknown
  | .all (.ex (.qf (.eq a b))) =>
    if exAllExRefute a b || exAllExUnsatPair a b || exAllExUnsatPair b a then .unsat else .unknown
  | _ => .unknown

theorem verdictDiophPos_sound (k : Nat) (p : PNF 1) :
    (verdictDiophPos k p).HoldsP (fun m => ∃ v : Nat, p.eval (extendEnv v (fun _ => m))) := by
  unfold verdictDiophPos
  split
  · rename_i hu
    intro m ⟨v, hv⟩
    simp only [Bool.or_eq_true] at hu
    rcases hu with (h1 | h2) | h3
    · exact checkExEqUnsat_sound p h1 (extendEnv v (fun _ => m)) hv
    · exact checkExEqOne_unsat p h2 (extendEnv v (fun _ => m)) hv
    · exact checkExSuccEq_unsat p h3 (extendEnv v (fun _ => m)) hv
  · split
    · rename_i hx1
      intro m ⟨v, hv⟩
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
          · rename_i hsurj; intro m; exact ex1Surjective_sound a b hsurj m
          · split
            · rename_i hsh; intro m hm
              cases m with | zero => omega | succ m' => exact ex1ShiftSatAbove0_sound a b hsh m'
            · split
              · rename_i hle; intro m hm
                by_cases hmk : m ≤ k
                · exact hmk
                · exfalso
                  simp only [Bool.or_eq_true] at hle
                  rcases hle with h1 | h2
                  · exact ex1LinDivUnsatAbove_sound k a b h1 m (by omega) hm
                  · exact ex1SqSandwichUnsatAbove_sound k a b h2 m (by omega) hm
              · trivial
        | neq a b =>
          dsimp only
          split
          · rename_i hu2; intro m
            have hne := decideQFUnsat_sound (.eq (termSubstYConst 2 a) (termSubstYConst 2 b)) hu2 m
            simp only [Sat, Formula.eval, termSubstYConst_eval] at hne
            exact ⟨2, hne⟩
          · split
            · rename_i htp; intro m hm
              cases m with
              | zero => omega
              | succ m' =>
                apply Classical.byContradiction
                intro hne
                have hall : ∀ y : Nat, a.eval (extendEnv y (envShiftX1 (fun _ => m'))) =
                    b.eval (extendEnv y (envShiftX1 (fun _ => m'))) := by
                  intro y
                  have hshift : envShiftX1 (fun _ : Fin 1 => m') = (fun _ : Fin 1 => m' + 1) := by
                    funext i; rcases i with ⟨iv, hiv⟩; match iv with | 0 => rfl | iv' + 1 => omega
                  rw [hshift]
                  exact Classical.byContradiction fun hneq => hne ⟨y, hneq⟩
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
            · rename_i hsh; intro m hm
              cases m with | zero => omega | succ m' => exact ex2ShiftSatAbove0_sound a b hsh m'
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
              · rename_i hne; intro m ⟨y1, hy1⟩
                simp only [Bool.or_eq_true] at hne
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
              · rename_i hu; intro m ⟨y1, hy1⟩
                simp only [Bool.or_eq_true] at hu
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

/-- Anti-witnesses on positive core `∃y. a = b` (`unsatAt w`, which flips to `satAt w` under `neg`). -/
def verdictDiophAntiWitness (p : PNF 1) : Verdict :=
  match p with
  | .qf (.eq a b) =>
    if ex1UnsatAtPoly 0 a b then .unsatAt 0
    else if ex1UnsatAtPoly 1 a b then .unsatAt 1
    else if ex1UnsatAtPoly 2 a b then .unsatAt 2
    else if ex1UnsatAtPoly 3 a b then .unsatAt 3
    else if ex1UnsatAtPoly 4 a b then .unsatAt 4
    else if ex1UnsatAtPoly 5 a b then .unsatAt 5
    else .unknown
  | _ => .unknown

theorem verdictDiophAntiWitness_sound (p : PNF 1) :
    (verdictDiophAntiWitness p).HoldsP (fun m => ∃ v : Nat, p.eval (extendEnv v (fun _ => m))) := by
  unfold verdictDiophAntiWitness
  cases p with
  | qf q =>
    cases q with
    | eq a b =>
      dsimp only
      split
      · rename_i h0; exact ex1UnsatAtPoly_sound 0 a b h0
      · split
        · rename_i h1; exact ex1UnsatAtPoly_sound 1 a b h1
        · split
          · rename_i h2; exact ex1UnsatAtPoly_sound 2 a b h2
          · split
            · rename_i h3; exact ex1UnsatAtPoly_sound 3 a b h3
            · split
              · rename_i h4; exact ex1UnsatAtPoly_sound 4 a b h4
              · split
                · rename_i h5; exact ex1UnsatAtPoly_sound 5 a b h5
                · trivial
    | _ => trivial
  | _ => trivial

/-- Lift `verdictDiophPos` and `verdictDiophAntiWitness` to any `Formula 0` via `Formula.toEPNF` and `Verdict.neg`! -/
def verdictDioph (k : Nat) (φ : Formula 0) : Verdict :=
  match φ.toEPNF with
  | .qf _ => .unknown
  | .ex false p => verdictDiophPos k p
  | .ex true p => ((verdictDiophPos k p).neg).orElse k (verdictDiophAntiWitness p).neg

theorem verdictDioph_sound (k : Nat) (φ : Formula 0) : (verdictDioph k φ).Holds φ := by
  have hm_epnf : ∀ n, Sat φ n ↔ φ.toEPNF.eval n := fun n => (φ.eval_toEPNF n).symm
  unfold verdictDioph
  cases he : φ.toEPNF with
  | qf _ => trivial
  | ex neg p =>
    cases neg with
    | false =>
      exact Verdict.holdsP_of_iff (fun m => by rw [hm_epnf m, he]; rfl) (verdictDiophPos_sound k p)
    | true =>
      exact Verdict.holdsP_of_iff (fun m => by rw [hm_epnf m, he]; rfl)
        (Verdict.orElse_soundP
          (Verdict.neg_sound (verdictDiophPos_sound k p))
          (Verdict.neg_sound (verdictDiophAntiWitness_sound p)))

/-- 6. Legacy unsat deciders (`PolyPos`, `ForallExUnsat`, `UnivInst`, `UnivInst2`, `UnivInst3`, `InnerExTaut`). -/
def verdictUnsatLegacy (φ : Formula 0) : Verdict :=
  if decidePolyPos φ || decideForallExUnsat φ ||
     decideUnivInst φ || decideUnivInst2 φ ||
     decideUnivInst3 φ || decideInnerExTaut φ
  then .unsat else .unknown

theorem verdictUnsatLegacy_sound (φ : Formula 0) : (verdictUnsatLegacy φ).Holds φ := by
  unfold verdictUnsatLegacy
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact decidePolyPos_unsat φ h1
    · exact decideForallExUnsat_sound φ h2
    · exact decideUnivInst_sound φ h3
    · exact decideUnivInst2_sound φ h4
    · exact decideUnivInst3_sound φ h5
    · exact decideInnerExTaut_sound φ h6
  · trivial

/-- Base shared verdict decider (without `∃(∧)` recursion). -/
def decideVerdictBase (exBound k : Nat) (φ : Formula 0) : Verdict :=
  (verdictNoFreeVar φ)
    |>.orElse k (verdictEval exBound k φ)
    |>.orElse k (verdictPolyQF φ)
    |>.orElse k (verdictPNF φ)
    |>.orElse k (verdictDioph k φ)
    |>.orElse k (verdictUnsatLegacy φ)

theorem decideVerdictBase_sound (exBound k : Nat) (φ : Formula 0) :
    (decideVerdictBase exBound k φ).Holds φ :=
  Verdict.orElse_sound
    (Verdict.orElse_sound
      (Verdict.orElse_sound
        (Verdict.orElse_sound
          (Verdict.orElse_sound
            (verdictNoFreeVar_sound φ)
            (verdictEval_sound exBound k φ))
          (verdictPolyQF_sound φ))
        (verdictPNF_sound φ))
      (verdictDioph_sound k φ))
    (verdictUnsatLegacy_sound φ)

/-- Shift a `Verdict` for `ψ(y)` to `φ(x) ↔ ∃ y, x = y + 1 ∧ ψ(y)`. -/
def Verdict.shiftSucc : Verdict → Verdict
  | .unknown     => .unknown
  | .unsat       => .unsat
  | .satAll      => .satAbove 0
  | .constSat    => .unknown
  | .satAt w     => .satAt (w + 1)
  | .unsatAt w   => .unsatAt (w + 1)
  | .minSatAt w  => .minSatAt (w + 1)
  | .uniqSatAt w => .uniqSatAt (w + 1)
  | .allLe b     => .allLe (b + 1)
  | .satAbove b  => .satAbove (b + 1)
  | .multi opt   => .multi (opt.map (· + 1))
  | .infMany opt => .infMany (opt.map (· + 1))

theorem Verdict.shiftSucc_sound {φ ψ : Formula 0} {v : Verdict}
    (heq : ∀ m : Nat, Sat φ m ↔ ∃ y : Nat, m = y + 1 ∧ Sat ψ y)
    (hv : v.Holds ψ) : v.shiftSucc.Holds φ := by
  cases v with
  | unknown => trivial
  | unsat => intro m hm; rcases (heq m).mp hm with ⟨y, _, hy⟩; exact hv y hy
  | satAll => intro m hm; cases m with | zero => omega | succ y => exact (heq (y + 1)).mpr ⟨y, rfl, hv y⟩
  | constSat => trivial
  | satAt w => exact (heq (w + 1)).mpr ⟨w, rfl, hv⟩
  | unsatAt w =>
    intro hw
    rcases (heq (w + 1)).mp hw with ⟨y, hy1, hy2⟩
    have hyw : y = w := by omega
    subst hyw
    exact hv hy2
  | minSatAt w =>
    refine ⟨(heq (w + 1)).mpr ⟨w, rfl, hv.1⟩, fun m hm => ?_⟩
    rcases (heq m).mp hm with ⟨y, rfl, hy⟩; have := hv.2 y hy; omega
  | uniqSatAt w =>
    refine ⟨(heq (w + 1)).mpr ⟨w, rfl, hv.1⟩, fun m hm => ?_⟩
    rcases (heq m).mp hm with ⟨y, rfl, hy⟩; have := hv.2 y hy; omega
  | allLe b =>
    intro m hm; rcases (heq m).mp hm with ⟨y, rfl, hy⟩; have := hv y hy; omega
  | satAbove b =>
    intro m hgt; cases m with | zero => omega | succ y => exact (heq (y + 1)).mpr ⟨y, rfl, hv y (by omega)⟩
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
    · intro N; rcases hv.1 N with ⟨m, hm, hsat⟩
      exact ⟨m + 1, by omega, (heq (m + 1)).mpr ⟨m, rfl, hsat⟩⟩
    · intro w hw
      cases opt with
      | none => simp at hw
      | some w0 =>
        simp only [Option.map_some, Option.some.injEq] at hw; subst hw
        exact (heq (w0 + 1)).mpr ⟨w0, rfl, hv.2 w0 rfl⟩

/-- 7. `∃(∧)` elimination (`x = S(y1)`, `0 ≠ y1`, `y1 = 0`) lifting `decideVerdictBase`. -/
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
              have hmy := (isXEqSuccY_eval ca hca y m).mp hya; subst hmy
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
  (decideVerdictBase exBound k φ).orElse k (verdictExAnd exBound k φ)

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

/-- Holdouts of `l` under `decideVerdict` for BOTH `Rayo` and `Mayo` simultaneously. -/
def holdoutsVerdictBoth (exBound k : Nat) (l : List (Formula 0)) : List (Formula 0) :=
  l.filter (fun f =>
    let v := decideVerdict exBound k f
    !(v.boundsRayo k && v.boundsMayo k))

/-- Safe holdouts of `l` under `decideVerdict` for BOTH `Rayo` and `Mayo` simultaneously
    (filtering by `usesFreeVar` and `!hasPrunableSafe` first). -/
def holdoutsVerdictBothSafe (exBound k : Nat) (l : List (Formula 0)) : List (Formula 0) :=
  ((l.filter Formula.usesFreeVar).filter (fun f => !f.hasPrunableSafe)).filter (fun f =>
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

/-- Unified driver theorem proving BOTH `IsRayoFOA n k` and `IsMayoFOA n k` in a single pass
    over `enumPrunedSafeExact n` (with full Rules 1–4 pruning) using `decideVerdict`. -/
theorem isRayoAndMayo_of_prunedSafe (n k exBound : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : UniqueSol champ k)
    (h_prev_rayo : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ k)
    (h_prev_mayo : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsVerdictBothSafe exBound k (enumPrunedFormulas 0 n),
      (∀ m, UniqueSol φ m → m ≤ k) ∧ (∀ m, MinSol φ m → m ≤ k)) :
    IsRayoFOA n k ∧ IsMayoFOA n k := by
  constructor
  · refine ⟨⟨champ, h_size, h_champ⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumPrunedSafeExact_step_equiv n φ hφsz with hconst | ⟨s', hs', ψ, hψsz, heq⟩ | ⟨ψ, hψmem, heq⟩
    · have h0 : Sat φ 0 := (hconst m).mp hm.1
      have h1 : Sat φ 1 := (hconst 1).mpr h0
      have := hm.2 0 h0; have := hm.2 1 h1; omega
    · exact h_prev_rayo s' hs' ψ hψsz m ⟨(heq m).mpr hm.1, fun m' hm' => hm.2 m' ((heq m').mp hm')⟩
    · have hψu : UniqueSol ψ m := ⟨(heq m).mpr hm.1, fun m' hm' => hm.2 m' ((heq m').mp hm')⟩
      cases hb : ((decideVerdict exBound k ψ).boundsRayo k && (decideVerdict exBound k ψ).boundsMayo k) with
      | true =>
        simp only [Bool.and_eq_true] at hb
        exact decideVerdict_rayo exBound k ψ hb.1 m hψu
      | false =>
        simp only [enumPrunedSafeExact, enumPrunedExact, List.mem_filter] at hψmem
        have hho : ψ ∈ holdoutsVerdictBothSafe exBound k (enumPrunedFormulas 0 n) := by
          simp only [holdoutsVerdictBothSafe, List.mem_filter]
          exact ⟨⟨⟨hψmem.1.1, hψmem.1.2⟩, hψmem.2⟩, by simp [hb]⟩
        exact (h_holdouts ψ hho).1 m hψu
  · refine ⟨⟨champ, h_size, h_champ.toMinSol⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumPrunedSafeExact_step_equiv n φ hφsz with hconst | ⟨s', hs', ψ, hψsz, heq⟩ | ⟨ψ, hψmem, heq⟩
    · have h0 : Sat φ 0 := (hconst m).mp hm.1
      have := hm.2 0 h0; omega
    · exact h_prev_mayo s' hs' ψ hψsz m (minSol_of_equiv (fun n => (heq n).symm) hm)
    · have hψm : MinSol ψ m := minSol_of_equiv (fun n => (heq n).symm) hm
      cases hb : ((decideVerdict exBound k ψ).boundsRayo k && (decideVerdict exBound k ψ).boundsMayo k) with
      | true =>
        simp only [Bool.and_eq_true] at hb
        exact decideVerdict_mayo exBound k ψ hb.2 m hψm
      | false =>
        simp only [enumPrunedSafeExact, enumPrunedExact, List.mem_filter] at hψmem
        have hho : ψ ∈ holdoutsVerdictBothSafe exBound k (enumPrunedFormulas 0 n) := by
          simp only [holdoutsVerdictBothSafe, List.mem_filter]
          exact ⟨⟨⟨hψmem.1.1, hψmem.1.2⟩, hψmem.2⟩, by simp [hb]⟩
        exact (h_holdouts ψ hho).2 m hψm

end RayoFOA
