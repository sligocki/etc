import RayoFOA.Deciders.PNF

/-!
# Diophantine Deciders (`Diophantine`)

Compact, kernel-verified deciders for Σ₁/Π₁ Diophantine formulas in `EPNF`:
1. `Term.parity`: mod-2 parity contradiction (`even = odd`) at any quantifier depth.
2. `Term.leTerm` / `Term.ltTerm` + `eqFactorGapUnsat`: strict monotonicity and factor-gap
   unsatisfiability (`Sv = a * b` with a factor `≥ v + 2`, or `Sv = v + a * b` with a factor `≥ 2`).
3. `negEx1UnsatAt`: univariate bounded-check + `Poly.shiftBy` tail bound for `¬(∃y1. a = b)`.
4. `ex1LinDivUnsatAbove`: linear-in-`y1` and linear-in-`x` polynomial divisibility
   (`P(v) + (q1*v + q0)*w = 0` → `(q1*v + q0) ∣ R` → `v ≤ |R|`).
-/

namespace RayoFOA

/-! ## 1. Mod-2 Parity -/

def Term.parity {d : Nat} : Term d → Option Bool
  | .zero => some false
  | .var _ => none
  | .succ t => (t.parity).map (!·)
  | .add a b =>
    if a == b then some false
    else match a.parity, b.parity with
      | some p, some q => some (xor p q)
      | _, _ => none
  | .mul a b =>
    match a.parity, b.parity with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none

theorem Term.eval_parity {d : Nat} (t : Term d) (b : Bool) (h : t.parity = some b)
    (env : Fin (d + 1) → Nat) :
    t.eval env % 2 = if b then 1 else 0 := by
  induction t generalizing b with
  | zero => simp [Term.parity] at h; subst h; rfl
  | var _ => simp [Term.parity] at h
  | succ t ih =>
    simp only [Term.parity, Option.map_eq_some_iff] at h
    rcases h with ⟨p, hp, rfl⟩
    have := ih p hp
    simp only [Term.eval]
    cases p <;> simp at this ⊢ <;> omega
  | add a1 a2 iha ihb =>
    simp only [Term.parity] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp at h; subst h; simp only [Term.eval]; simp; omega
    · cases ha : a1.parity <;> cases hb : a2.parity <;> simp [ha, hb] at h
      subst h
      have h1 := iha _ ha
      have h2 := ihb _ hb
      simp only [Term.eval]
      cases ‹Bool› <;> cases ‹Bool› <;> simp at h1 h2 ⊢ <;> omega
  | mul a1 a2 iha ihb =>
    simp only [Term.parity] at h
    cases ha : a1.parity <;> cases hb : a2.parity <;> simp [ha, hb] at h
    · rename_i q
      cases q <;> simp at h
      subst h
      have h2 : a2.eval env % 2 = 0 := ihb false hb
      simp only [Term.eval]; rw [Nat.mul_mod, h2]; simp
    · rename_i p
      cases p <;> simp at h
      subst h
      have h1 : a1.eval env % 2 = 0 := iha false ha
      simp only [Term.eval]; rw [Nat.mul_mod, h1]; simp
    · rename_i p q
      cases p <;> cases q <;> simp at h
      · subst h; have h1 : a1.eval env % 2 = 0 := iha false ha
        simp only [Term.eval]; rw [Nat.mul_mod, h1]; simp
      · subst h; have h1 : a1.eval env % 2 = 0 := iha false ha
        simp only [Term.eval]; rw [Nat.mul_mod, h1]; simp
      · subst h; have h2 : a2.eval env % 2 = 0 := ihb false hb
        simp only [Term.eval]; rw [Nat.mul_mod, h2]; simp
      · subst h; have h1 : a1.eval env % 2 = 1 := iha true ha
        have h2 : a2.eval env % 2 = 1 := ihb true hb
        simp only [Term.eval]; rw [Nat.mul_mod, h1, h2]; rfl

def eqParityUnsat {d : Nat} (a b : Term d) : Bool :=
  match a.parity, b.parity with
  | some p, some q => p != q
  | _, _ => false

theorem eqParityUnsat_sound {d : Nat} (a b : Term d) (h : eqParityUnsat a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  unfold eqParityUnsat at h
  cases ha : a.parity <;> cases hb : b.parity <;> simp [ha, hb] at h
  have h1 := a.eval_parity _ ha env
  have h2 := b.eval_parity _ hb env
  intro heq
  rw [heq] at h1
  cases ‹Bool› <;> cases ‹Bool› <;> simp at h h1 h2 <;> omega

/-! ## 2. Structural Monotonicity & Factor-Gap Unsat -/

def Term.leTerm {d : Nat} (a : Term d) : Term d → Bool
  | .zero => a == .zero
  | .var j => a == .zero || a == .var j
  | .succ b' =>
    match a with
    | .zero => true
    | .succ a' => a'.leTerm b'
    | _ => a.leTerm b'
  | .add b1 b2 =>
    match a with
    | .zero => true
    | .add a1 a2 =>
      (a1.leTerm b1 && a2.leTerm b2) || (a1.leTerm b2 && a2.leTerm b1) ||
      a.leTerm b1 || a.leTerm b2
    | _ => a.leTerm b1 || a.leTerm b2
  | .mul b1 b2 =>
    match a with
    | .zero => true
    | .mul a1 a2 =>
      (a1.leTerm b1 && a2.leTerm b2) || (a1.leTerm b2 && a2.leTerm b1)
    | _ => false

theorem Term.leTerm_sound {d : Nat} (a b : Term d) (h : a.leTerm b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≤ b.eval env := by
  induction b generalizing a with
  | zero =>
    simp only [Term.leTerm, beq_iff_eq] at h; subst h; exact Nat.le_refl _
  | var j =>
    simp only [Term.leTerm, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  | succ b' ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a' => exact Nat.succ_le_succ (ih a' h)
    | var _ | add _ _ | mul _ _ => exact Nat.le_trans (ih _ h) (Nat.le_succ _)
  | add b1 b2 ih1 ih2 =>
    cases a with
    | zero => exact Nat.zero_le _
    | add a1 a2 =>
      simp only [Term.leTerm, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h1) | h2
      · exact Nat.add_le_add (ih1 a1 h1) (ih2 a2 h2)
      · rw [Term.eval, Term.eval, Nat.add_comm (b1.eval env)]
        exact Nat.add_le_add (ih2 a1 h1) (ih1 a2 h2)
      · exact Nat.le_trans (ih1 _ h1) (Nat.le_add_right _ _)
      · exact Nat.le_trans (ih2 _ h2) (Nat.le_add_left _ _)
    | var _ | succ _ | mul _ _ =>
      simp only [Term.leTerm, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (ih1 _ h1) (Nat.le_add_right _ _)
      · exact Nat.le_trans (ih2 _ h2) (Nat.le_add_left _ _)
  | mul b1 b2 ih1 ih2 =>
    cases a with
    | zero => exact Nat.zero_le _
    | mul a1 a2 =>
      simp only [Term.leTerm, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Nat.mul_le_mul (ih1 a1 h1) (ih2 a2 h2)
      · rw [Term.eval, Term.eval, Nat.mul_comm (b1.eval env)]
        exact Nat.mul_le_mul (ih2 a1 h1) (ih1 a2 h2)
    | var _ | succ _ | add _ _ => simp [Term.leTerm] at h

def Term.ltTerm {d : Nat} (a : Term d) : Term d → Bool
  | .succ b' => a.leTerm b'
  | .add b1 b2 => a.ltTerm b1 || a.ltTerm b2
  | _ => false

theorem Term.ltTerm_sound {d : Nat} (a b : Term d) (h : a.ltTerm b = true)
    (env : Fin (d + 1) → Nat) : a.eval env < b.eval env := by
  induction b with
  | zero | var _ | mul _ _ => simp [Term.ltTerm] at h
  | succ b' _ =>
    have := Term.leTerm_sound a b' h env
    simp only [Term.eval]; omega
  | add b1 b2 ih1 ih2 =>
    simp only [Term.ltTerm, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · have := ih1 h1; simp only [Term.eval]; omega
    · have := ih2 h2; simp only [Term.eval]; omega

/-- Check if `t` is a product (possibly nested) containing a factor `≥ lo`. -/
def Term.hasFactorGe {d : Nat} (lo : Term d) : Term d → Bool
  | .mul f1 f2 =>
    lo.leTerm f1 || lo.leTerm f2 || Term.hasFactorGe lo f1 || Term.hasFactorGe lo f2
  | _ => false

theorem Term.hasFactorGe_sound {d : Nat} (lo t : Term d) (h : Term.hasFactorGe lo t = true)
    (env : Fin (d + 1) → Nat) : t.eval env = 0 ∨ lo.eval env ≤ t.eval env := by
  induction t with
  | zero | var _ | succ _ | add _ _ => simp [Term.hasFactorGe] at h
  | mul f1 f2 ih1 ih2 =>
    simp only [Term.hasFactorGe, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ((h1 | h2) | h3) | h4
    · have hle := Term.leTerm_sound lo f1 h1 env
      cases f2.eval env with
      | zero => left; simp
      | succ k => right; exact Nat.le_trans hle (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
    · have hle := Term.leTerm_sound lo f2 h2 env
      cases f1.eval env with
      | zero => left; simp
      | succ k => right; exact Nat.le_trans hle (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    · rcases ih1 h3 with h0 | hle
      · left; simp [h0]
      · cases f2.eval env with
        | zero => left; simp
        | succ k => right; exact Nat.le_trans hle (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
    · rcases ih2 h4 with h0 | hle
      · left; simp [h0]
      · cases f1.eval env with
        | zero => left; simp
        | succ k => right; exact Nat.le_trans hle (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

/-- Factor-gap & parity-cancel unsat:
    - `Sv = t` where `t` has a factor `≥ v + 2` (product is `0` or `≥ v + 2`).
    - `Sv = v + w` (or `w + v`) where `w` has a factor `≥ 2` OR `w` is always even (`w.parity = some false`). -/
def eqFactorGapAux {d : Nat} : Term d → Term d → Bool
  | .succ v, .mul f1 f2 => Term.hasFactorGe (.succ (.succ v)) (.mul f1 f2)
  | .succ v, .add u w =>
    ((u == v) && (Term.hasFactorGe (.succ (.succ .zero)) w || w.parity == some false)) ||
    ((w == v) && (Term.hasFactorGe (.succ (.succ .zero)) u || u.parity == some false))
  | _, _ => false

theorem eqFactorGapAux_sound {d : Nat} (a b : Term d) (h : eqFactorGapAux a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  cases a with
  | succ v =>
    cases b with
    | mul f1 f2 =>
      have := Term.hasFactorGe_sound (.succ (.succ v)) (.mul f1 f2) h env
      simp only [Term.eval] at this ⊢; omega
    | add u w =>
      simp only [eqFactorGapAux, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hfg | hpar⟩ | ⟨rfl, hfg | hpar⟩
      · have := Term.hasFactorGe_sound (.succ (.succ .zero)) w hfg env
        simp only [Term.eval] at this ⊢; omega
      · have := Term.eval_parity w false hpar env
        simp only [Term.eval] at this ⊢; simp at this; omega
      · have := Term.hasFactorGe_sound (.succ (.succ .zero)) u hfg env
        simp only [Term.eval] at this ⊢; omega
      · have := Term.eval_parity u false hpar env
        simp only [Term.eval] at this ⊢; simp at this; omega
    | zero | var _ | succ _ => simp [eqFactorGapAux] at h
  | zero | var _ | add _ _ | mul _ _ => simp [eqFactorGapAux] at h

/-- Combined structural unsat for any equality `a = b` at arbitrary depth `d`. -/
def eqDiophUnsat {d : Nat} (a b : Term d) : Bool :=
  eqParityUnsat a b || a.ltTerm b || b.ltTerm a || eqFactorGapAux a b || eqFactorGapAux b a

theorem eqDiophUnsat_sound {d : Nat} (a b : Term d) (h : eqDiophUnsat a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  unfold eqDiophUnsat at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact eqParityUnsat_sound a b h1 env
  · exact Nat.ne_of_lt (Term.ltTerm_sound a b h2 env)
  · exact Nat.ne_of_gt (Term.ltTerm_sound b a h3 env)
  · exact eqFactorGapAux_sound a b h4 env
  · exact (eqFactorGapAux_sound b a h5 env).symm

/-- Check if an all-existential PNF `∃y1...∃yk. a = b` is unsat by `eqDiophUnsat`. -/
def pnfExEqUnsat : {d : Nat} → PNF d → Bool
  | _, .qf (.eq a b) => eqDiophUnsat a b
  | _, .ex body => pnfExEqUnsat body
  | _, _ => false

theorem pnfExEqUnsat_sound {d : Nat} (p : PNF d) (h : pnfExEqUnsat p = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env := by
  induction p with
  | qf q =>
    cases q with
    | eq a b => exact eqDiophUnsat_sound a b h env
    | neq _ _ | and _ _ | or _ _ => simp [pnfExEqUnsat] at h
  | ex body ih =>
    rintro ⟨v, hv⟩
    exact ih h (extendEnv v env) hv
  | all _ _ => simp [pnfExEqUnsat] at h

/-! ## 3. Univariate Bounded-Check + Tail Bound for `¬(∃y1. a = b)` -/

/-- Evaluate a `BivPoly` at fixed `x = c` to get a univariate `Poly` in `y1`. -/
def BivPoly.evalX (c : Int) (bp : BivPoly) : Poly :=
  bp.map (fun p => p.eval c)

theorem BivPoly.evalX_eval (c : Int) (bp : BivPoly) (y : Int) :
    (bp.evalX c).eval y = bp.eval c y := by
  induction bp with
  | nil => rfl
  | cons p rest ih =>
    simp only [BivPoly.evalX, List.map_cons, BivPoly.eval, Poly.eval]
    rw [← BivPoly.evalX, ih]

def allNeqUpTo (p : Poly) : Nat → Bool
  | 0 => p.eval 0 != 0
  | n + 1 => (p.eval (n + 1) != 0) && allNeqUpTo p n

private theorem allNeqUpTo_sound (p : Poly) (n : Nat) (h : allNeqUpTo p n = true) :
    ∀ y : Nat, y ≤ n → p.eval (y : Int) ≠ 0 := by
  induction n with
  | zero =>
    intro y hy
    have : y = 0 := by omega
    subst this
    simp [allNeqUpTo] at h; exact h
  | succ m ih =>
    simp only [allNeqUpTo, Bool.and_eq_true, bne_iff_ne] at h
    intro y hy
    by_cases htop : y = m + 1
    · subst htop; exact h.1
    · exact ih h.2 y (by omega)

/-- Prove `∀ y : Nat, a.eval [y, c] ≠ b.eval [y, c]` by checking `y ∈ 0..12` and
    proving `(a - b)` or `(b - a)` strictly positive for `y ≥ 13`. -/
def ex1UnsatAtPoly (c : Nat) (a b : Term 1) : Bool :=
  let diff := (BivPoly.sub a.toBivPoly b.toBivPoly).evalX (c : Int)
  allNeqUpTo diff 12 &&
    ((diff.shiftBy 13).isStrictlyPosNat || ((Poly.neg diff).shiftBy 13).isStrictlyPosNat)

theorem ex1UnsatAtPoly_sound (c : Nat) (a b : Term 1) (h : ex1UnsatAtPoly c a b = true) :
    ¬ ∃ y : Nat, a.eval (extendEnv y (fun _ => c)) = b.eval (extendEnv y (fun _ => c)) := by
  unfold ex1UnsatAtPoly at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rintro ⟨y, hy⟩
  have hdiff : ((BivPoly.sub a.toBivPoly b.toBivPoly).evalX (c : Int)).eval (y : Int) = 0 := by
    rw [BivPoly.evalX_eval, BivPoly.eval_sub]
    have ha := Term.eval_toBivPoly a c y
    have hb := Term.eval_toBivPoly b c y
    omega
  by_cases hle : y ≤ 12
  · exact allNeqUpTo_sound _ 12 h.1 y hle hdiff
  · have hge : y ≥ 13 := by omega
    rcases h.2 with hpos | hneg
    · have hp := Poly.eval_pos_of_isStrictlyPosNat _ hpos (y - 13)
      rw [Poly.eval_shiftBy] at hp
      have hcast : ((y - 13 : Nat) : Int) + 13 = (y : Int) := by omega
      rw [hcast, hdiff] at hp; omega
    · have hp := Poly.eval_pos_of_isStrictlyPosNat _ hneg (y - 13)
      rw [Poly.eval_shiftBy, Poly.eval_neg] at hp
      have hcast : ((y - 13 : Nat) : Int) + 13 = (y : Int) := by omega
      rw [hcast, hdiff] at hp; omega

/-- Find any `c ≤ min k 12` where `∃y1. a = b` is provably unsat (so `¬∃y1. a = b` is sat at `c ≤ k`). -/
def findEx1UnsatAt (k : Nat) (a b : Term 1) : Nat → Bool
  | 0 => ex1UnsatAtPoly 0 a b
  | n + 1 => (n + 1 ≤ k && ex1UnsatAtPoly (n + 1) a b) || findEx1UnsatAt k a b n

theorem findEx1UnsatAt_sound (k : Nat) (a b : Term 1) (n : Nat)
    (h : findEx1UnsatAt k a b n = true) :
    ∃ c : Nat, c ≤ k ∧ ¬ ∃ y : Nat, a.eval (extendEnv y (fun _ => c)) = b.eval (extendEnv y (fun _ => c)) := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le k, ex1UnsatAtPoly_sound 0 a b h⟩
  | succ m ih =>
    simp only [findEx1UnsatAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hu⟩ | hrest
    · exact ⟨m + 1, hle, ex1UnsatAtPoly_sound (m + 1) a b hu⟩
    · exact ih hrest

/-! ## 4. Bivariate Linear-Variable Polynomial Divisibility -/

/-- Scaled remainder of `p : Poly` modulo `(q1 * v + q0)`:
    satisfies `(q1 * v + q0) ∣ q1^p.length * p.eval v - polyRemLin p q0 q1`. -/
def polyRemLin : Poly → Int → Int → Int
  | [], _, _ => 0
  | c :: rest, q0, q1 => c * (q1 ^ (rest.length + 1)) - q0 * polyRemLin rest q0 q1

theorem polyRemLin_dvd (p : Poly) (q0 q1 v : Int) :
    (q1 * v + q0) ∣ (q1 ^ p.length * p.eval v - polyRemLin p q0 q1) := by
  induction p with
  | nil => simp [Poly.eval, polyRemLin]
  | cons c rest ih =>
    rcases ih with ⟨K, hK⟩
    refine ⟨q1 * v * K + polyRemLin rest q0 q1, ?_⟩
    simp only [List.length_cons, Poly.eval, polyRemLin]
    have hpow : q1 ^ (rest.length + 1) = q1 * q1 ^ rest.length := by
      rw [Int.pow_succ, Int.mul_comm]
    have h1 : q1 ^ rest.length * Poly.eval rest v = (q1 * v + q0) * K + polyRemLin rest q0 q1 := by
      omega
    have h2 : q1 ^ (rest.length + 1) * (c + v * Poly.eval rest v) =
        c * q1 ^ (rest.length + 1) + (q1 * v) * (q1 ^ rest.length * Poly.eval rest v) := by
      rw [hpow]
      have : q1 * q1 ^ rest.length * (c + v * Poly.eval rest v) =
             c * (q1 * q1 ^ rest.length) + q1 * v * (q1 ^ rest.length * Poly.eval rest v) := by
        simp [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      exact this
    rw [h2, h1]
    simp [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

/-- Extract `(q0, q1)` if `Q` is a linear polynomial `q0 + q1 * v` with `q1 > 0` and `q0 ≥ 0`. -/
def polyAsPosLin (Q : Poly) : Option (Int × Int) :=
  match Q with
  | [q0, q1] => if q1 > 0 && q0 ≥ 0 then some (q0, q1) else none
  | q0 :: q1 :: rest =>
    if q1 > 0 && q0 ≥ 0 && rest.all (· == 0) then some (q0, q1) else none
  | _ => none

private theorem poly_eval_all_zero (p : Poly) (h : p.all (· == 0) = true) (v : Int) :
    p.eval v = 0 := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, ih h.2]

theorem polyAsPosLin_eval (Q : Poly) (q0 q1 : Int) (h : polyAsPosLin Q = some (q0, q1)) (v : Int) :
    Q.eval v = q1 * v + q0 ∧ q1 > 0 ∧ q0 ≥ 0 := by
  unfold polyAsPosLin at h
  cases Q with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => simp at h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        · simp at h; rcases h with ⟨rfl, rfl⟩
          rename_i hcond
          refine ⟨by simp [Poly.eval]; rw [Int.mul_comm]; omega, hcond.1, hcond.2⟩
        · simp at h
      | cons c rest3 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        · simp at h; rcases h with ⟨rfl, rfl⟩
          rename_i hcond
          have hz := poly_eval_all_zero (c :: rest3) hcond.2 v
          simp only [Poly.eval] at hz
          refine ⟨by simp only [Poly.eval]; rw [hz]; simp; rw [Int.mul_comm]; omega, hcond.1.1, hcond.1.2⟩
        · simp at h

/-- If `P(v) + Q(v) * w = 0` where `Q(v) = q1*v + q0` (`q1 > 0, q0 ≥ 0`) and
    `R = polyRemLin P q0 q1 ≠ 0`, then any `v : Nat` satisfies `v ≤ (|R| - q0) / q1`. -/
def linDivBound (P Q : Poly) : Option Nat :=
  match polyAsPosLin Q with
  | some (q0, q1) =>
    let R := polyRemLin P q0 q1
    if R != 0 then some ((R.natAbs - q0.toNat) / q1.toNat)
    else none
  | none => none

theorem linDivBound_sound (P Q : Poly) (B : Nat) (h : linDivBound P Q = some B)
    (v : Nat) (w : Int) (heq : P.eval (v : Int) + Q.eval (v : Int) * w = 0) :
    v ≤ B := by
  unfold linDivBound at h
  cases hq : polyAsPosLin Q with
  | none => simp [hq] at h
  | some pair =>
    rcases pair with ⟨q0, q1⟩
    simp only [hq, bne_iff_ne] at h
    split at h
    · rename_i hR
      simp at h; subst h
      obtain ⟨hQeval, hq1, hq0⟩ := polyAsPosLin_eval Q q0 q1 hq (v : Int)
      have hdvd1 : (q1 * (v : Int) + q0) ∣ P.eval (v : Int) := by
        refine ⟨-w, ?_⟩
        rw [hQeval] at heq
        have : P.eval (v : Int) = -((q1 * (v : Int) + q0) * w) := by omega
        rw [this]; simp [Int.mul_neg]
      have hdvd2 : (q1 * (v : Int) + q0) ∣ (q1 ^ P.length * P.eval (v : Int)) :=
        Int.dvd_mul_of_dvd_right hdvd1
      have hdvd3 := polyRemLin_dvd P q0 q1 (v : Int)
      have hdvdR : (q1 * (v : Int) + q0) ∣ polyRemLin P q0 q1 := by
        have hsub := Int.dvd_sub hdvd2 hdvd3
        have : q1 ^ P.length * P.eval (v : Int) -
               (q1 ^ P.length * P.eval (v : Int) - polyRemLin P q0 q1) =
               polyRemLin P q0 q1 := by omega
        rw [this] at hsub
        exact hsub
      by_cases hv0 : v = 0
      · subst hv0; exact Nat.zero_le _
      · have hpos : 0 < q1 * (v : Int) + q0 := by
          have : q1 * (v : Int) ≥ 1 := by
            have hv1 : (v : Int) ≥ 1 := by omega
            have hmul := Int.mul_le_mul hq1 hv1 (by omega) (by omega)
            omega
          omega
        have hnat : (q1 * (v : Int) + q0).natAbs ∣ (polyRemLin P q0 q1).natAbs :=
          Int.natAbs_dvd_natAbs.mpr hdvdR
        have hRpos : 0 < (polyRemLin P q0 q1).natAbs := Int.natAbs_pos.mpr hR
        have hle : (q1 * (v : Int) + q0).natAbs ≤ (polyRemLin P q0 q1).natAbs :=
          Nat.le_of_dvd hRpos hnat
        have hcast : ((q1 * (v : Int) + q0).natAbs : Int) = q1 * (v : Int) + q0 :=
          Int.natAbs_of_nonneg (by omega)
        have hq1_nat : (q1.toNat : Int) = q1 := Int.toNat_of_nonneg (by omega)
        have hq0_nat : (q0.toNat : Int) = q0 := Int.toNat_of_nonneg (by omega)
        have hcast2 : ((q1.toNat * v + q0.toNat : Nat) : Int) = q1 * (v : Int) + q0 := by
          push_cast; rw [hq1_nat, hq0_nat]
        have hle_nat : q1.toNat * v + q0.toNat ≤ (polyRemLin P q0 q1).natAbs := by omega
        have hle2 : q1.toNat * v ≤ (polyRemLin P q0 q1).natAbs - q0.toNat := by omega
        have hq1pos : 0 < q1.toNat := by omega
        exact (Nat.le_div_iff_mul_le hq1pos).mpr (by rw [Nat.mul_comm]; exact hle2)
    · simp at h

/-- Check if `bp : BivPoly` is linear in `y1` (`P(x) + Q(x) * y1`) and extract `(P, Q)`. -/
def bivAsLinY (bp : BivPoly) : Option (Poly × Poly) :=
  match bp with
  | [P, Q] => some (P, Q)
  | P :: Q :: rest =>
    if rest.all (fun p => p.all (· == 0)) then some (P, Q) else none
  | _ => none

theorem biv_eval_all_zero (bp : BivPoly) (h : bp.all (fun p => p.all (· == 0)) = true)
    (x y : Int) : bp.eval x y = 0 := by
  induction bp with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [BivPoly.eval, poly_eval_all_zero p h.1 x, ih h.2]

theorem bivAsLinY_eval (bp : BivPoly) (P Q : Poly) (h : bivAsLinY bp = some (P, Q))
    (x y : Int) : bp.eval x y = P.eval x + Q.eval x * y := by
  unfold bivAsLinY at h
  cases bp with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => simp at h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp at h; rcases h with ⟨rfl, rfl⟩
        simp [BivPoly.eval]; rw [Int.mul_comm]
      | cons c rest3 =>
        simp only at h
        split at h
        · simp at h; rcases h with ⟨rfl, rfl⟩
          rename_i hcond
          have hz := biv_eval_all_zero (c :: rest3) hcond x y
          simp only [BivPoly.eval] at hz
          simp only [BivPoly.eval]; rw [hz]; simp; rw [Int.mul_comm]
        · simp at h

/-- Check if `bp : BivPoly` is linear in `x` (`P(y1) + Q(y1) * x`) and extract `(P, Q)`. -/
def bivAsLinX (bp : BivPoly) : Option (Poly × Poly) :=
  let rec go : BivPoly → Option (Poly × Poly)
    | [] => some ([], [])
    | p :: rest =>
      match go rest with
      | none => none
      | some (P, Q) =>
        match p with
        | [] => some (0 :: P, 0 :: Q)
        | [c0] => some (c0 :: P, 0 :: Q)
        | c0 :: c1 :: r =>
          if r.all (· == 0) then some (c0 :: P, c1 :: Q) else none
  go bp

theorem bivAsLinX_eval (bp : BivPoly) (P Q : Poly) (h : bivAsLinX bp = some (P, Q))
    (x y : Int) : bp.eval x y = P.eval y + Q.eval y * x := by
  unfold bivAsLinX at h
  induction bp generalizing P Q with
  | nil =>
    simp [bivAsLinX.go] at h; rcases h with ⟨rfl, rfl⟩
    simp [BivPoly.eval, Poly.eval]
  | cons p rest ih =>
    simp only [bivAsLinX.go] at h
    cases hgo : bivAsLinX.go rest with
    | none => simp [hgo] at h
    | some pair =>
      rcases pair with ⟨P', Q'⟩
      simp only [hgo] at h
      have hih := ih P' Q' hgo
      cases p with
      | nil =>
        simp at h; rcases h with ⟨rfl, rfl⟩
        simp only [BivPoly.eval, Poly.eval, hih]
        simp [Int.mul_add, Int.mul_left_comm, Int.mul_comm]
      | cons c0 r1 =>
        cases r1 with
        | nil =>
          simp at h; rcases h with ⟨rfl, rfl⟩
          simp only [BivPoly.eval, Poly.eval, hih]
          simp [Int.mul_add, Int.mul_left_comm, Int.mul_comm]; omega
        | cons c1 r2 =>
          simp only at h
          split at h
          · rename_i hcond
            simp at h; rcases h with ⟨rfl, rfl⟩
            have hz := poly_eval_all_zero r2 hcond x
            simp only [BivPoly.eval, Poly.eval, hih, hz]
            simp [Int.mul_add, Int.mul_left_comm, Int.mul_comm]; omega
          · simp at h

/-- Check that for a fixed `y`, `P(y) + Q(y) * x = 0` has NO solution `x : Nat` with `x > k`. -/
def noXAboveAtY (k : Nat) (P Q : Poly) (y : Nat) : Bool :=
  let pv := P.eval (y : Int)
  let qv := Q.eval (y : Int)
  if qv == 0 then pv != 0
  else
    -- x = -pv / qv must not be a Nat > k
    if (-pv) % qv != 0 then true
    else (-pv) / qv ≤ (k : Int)

private theorem noXAboveAtY_sound (k : Nat) (P Q : Poly) (y : Nat)
    (h : noXAboveAtY k P Q y = true) (x : Nat) (hx : x > k) :
    P.eval (y : Int) + Q.eval (y : Int) * (x : Int) ≠ 0 := by
  unfold noXAboveAtY at h
  simp only at h
  intro heq
  by_cases hq0 : Q.eval (y : Int) = 0
  · simp [hq0] at h
    rw [hq0] at heq; simp at heq; exact h heq
  · have hq0b : (Q.eval (y : Int) == 0) = false := beq_false_of_ne hq0
    simp only [hq0b] at h
    have hmul : -P.eval (y : Int) = Q.eval (y : Int) * (x : Int) := by omega
    have hmod : (-P.eval (y : Int)) % Q.eval (y : Int) = 0 := by
      rw [hmul, Int.mul_emod_right]
    have hdiv : (-P.eval (y : Int)) / Q.eval (y : Int) = (x : Int) := by
      rw [hmul, Int.mul_ediv_cancel_left _ hq0]
    simp [hmod, hdiv] at h
    omega

def allNoXAboveUpTo (k : Nat) (P Q : Poly) : Nat → Bool
  | 0 => noXAboveAtY k P Q 0
  | n + 1 => noXAboveAtY k P Q (n + 1) && allNoXAboveUpTo k P Q n

private theorem allNoXAboveUpTo_sound (k : Nat) (P Q : Poly) (n : Nat)
    (h : allNoXAboveUpTo k P Q n = true) (y : Nat) (hy : y ≤ n) (x : Nat) (hx : x > k) :
    P.eval (y : Int) + Q.eval (y : Int) * (x : Int) ≠ 0 := by
  induction n with
  | zero =>
    have : y = 0 := by omega
    subst this; exact noXAboveAtY_sound k P Q 0 h x hx
  | succ m ih =>
    simp only [allNoXAboveUpTo, Bool.and_eq_true] at h
    by_cases htop : y = m + 1
    · subst htop; exact noXAboveAtY_sound k P Q (m + 1) h.1 x hx
    · exact ih h.2 (by omega)

/-- Prove `∀ x > k, ¬ ∃ y1, a.eval [y1, x] = b.eval [y1, x]` via linear-in-`y1` or linear-in-`x`
    polynomial divisibility. -/
def ex1LinDivUnsatAbove (k : Nat) (a b : Term 1) : Bool :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  -- Case 1: linear in y1 → bound x directly
  let okY := match bivAsLinY diff with
    | some (P, Q) =>
      (match linDivBound P Q with | some B => B ≤ k | none => false) ||
      (match linDivBound (Poly.neg P) (Poly.neg Q) with | some B => B ≤ k | none => false)
    | none => false
  -- Case 2: linear in x → bound y1 ≤ B (cap B ≤ 64 for speed), then check all y1 ≤ B
  let okX := match bivAsLinX diff with
    | some (P, Q) =>
      (match linDivBound P Q with
       | some B => B ≤ 64 && allNoXAboveUpTo k P Q B
       | none => false) ||
      (match linDivBound (Poly.neg P) (Poly.neg Q) with
       | some B => B ≤ 64 && allNoXAboveUpTo k P Q B
       | none => false)
    | none => false
  okY || okX

theorem ex1LinDivUnsatAbove_sound (k : Nat) (a b : Term 1) (h : ex1LinDivUnsatAbove k a b = true) :
    ∀ x : Nat, x > k → ¬ ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  intro x hx ⟨y, hy⟩
  have hdiff : (BivPoly.sub a.toBivPoly b.toBivPoly).eval (x : Int) (y : Int) = 0 := by
    rw [BivPoly.eval_sub]
    have ha := Term.eval_toBivPoly a x y
    have hb := Term.eval_toBivPoly b x y
    omega
  unfold ex1LinDivUnsatAbove at h
  simp only [Bool.or_eq_true] at h
  rcases h with hY | hX
  · cases hlin : bivAsLinY (BivPoly.sub a.toBivPoly b.toBivPoly) with
    | none => simp [hlin] at hY
    | some pair =>
      rcases pair with ⟨P, Q⟩
      simp only [hlin, Bool.or_eq_true] at hY
      have hev := bivAsLinY_eval _ P Q hlin (x : Int) (y : Int)
      rw [hdiff] at hev
      rcases hY with h1 | h2
      · cases hb : linDivBound P Q with
        | none => simp [hb] at h1
        | some B =>
          simp only [hb, decide_eq_true_eq] at h1
          have hle := linDivBound_sound P Q B hb x (y : Int) hev.symm
          omega
      · cases hb : linDivBound (Poly.neg P) (Poly.neg Q) with
        | none => simp [hb] at h2
        | some B =>
          simp only [hb, decide_eq_true_eq] at h2
          have hev' : (Poly.neg P).eval (x : Int) + (Poly.neg Q).eval (x : Int) * (y : Int) = 0 := by
            rw [Poly.eval_neg, Poly.eval_neg]
            have : -(P.eval (x : Int)) + -(Q.eval (x : Int)) * (y : Int) =
                   -(P.eval (x : Int) + Q.eval (x : Int) * (y : Int)) := by
              simp [Int.neg_mul]; omega
            omega
          have hle := linDivBound_sound (Poly.neg P) (Poly.neg Q) B hb x (y : Int) hev'
          omega
  · cases hlin : bivAsLinX (BivPoly.sub a.toBivPoly b.toBivPoly) with
    | none => simp [hlin] at hX
    | some pair =>
      rcases pair with ⟨P, Q⟩
      simp only [hlin, Bool.or_eq_true] at hX
      have hev := bivAsLinX_eval _ P Q hlin (x : Int) (y : Int)
      rw [hdiff] at hev
      rcases hX with h1 | h2
      · cases hb : linDivBound P Q with
        | none => simp [hb] at h1
        | some B =>
          simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at h1
          have hle := linDivBound_sound P Q B hb y (x : Int) hev.symm
          exact allNoXAboveUpTo_sound k P Q B h1.2 y hle x hx hev.symm
      · cases hb : linDivBound (Poly.neg P) (Poly.neg Q) with
        | none => simp [hb] at h2
        | some B =>
          simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at h2
          have hev' : (Poly.neg P).eval (y : Int) + (Poly.neg Q).eval (y : Int) * (x : Int) = 0 := by
            rw [Poly.eval_neg, Poly.eval_neg]
            have : -(P.eval (y : Int)) + -(Q.eval (y : Int)) * (x : Int) =
                   -(P.eval (y : Int) + Q.eval (y : Int) * (x : Int)) := by
              simp [Int.neg_mul]; omega
            omega
          have hle := linDivBound_sound (Poly.neg P) (Poly.neg Q) B hb y (x : Int) hev'
          exact allNoXAboveUpTo_sound k P Q B h2.2 y hle x hx hev.symm

/-! ## 5. Square-Sandwich, Small Witness, and `BivPoly` Identity -/

private theorem no_int_sq_between (u m : Int) (hm : 0 ≤ m)
    (hlo : m * m < u * u) (hhi : u * u < (m + 1) * (m + 1)) : False := by
  have h1 : (u.natAbs : Int) * (u.natAbs : Int) = u * u := by
    rcases Int.natAbs_eq u with h | h
    · rw [← h]
    · have h' : (-(u.natAbs : Int)) * (-(u.natAbs : Int)) = u * u := by rw [← h]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h'
      exact h'
  have h2 : (m.toNat : Int) = m := Int.toNat_of_nonneg hm
  have hu_gt : m.toNat < u.natAbs := by
    by_cases hlt : m.toNat < u.natAbs
    · exact hlt
    · have hle' : u.natAbs ≤ m.toNat := Nat.le_of_not_lt hlt
      have hmul : u.natAbs * u.natAbs ≤ m.toNat * m.toNat := Nat.mul_le_mul hle' hle'
      have hcast : ((u.natAbs * u.natAbs : Nat) : Int) ≤ ((m.toNat * m.toNat : Nat) : Int) :=
        Int.ofNat_le.mpr hmul
      rw [Int.natCast_mul, Int.natCast_mul, h1, h2] at hcast; omega
  have hu_ge : m.toNat + 1 ≤ u.natAbs := hu_gt
  have hmul : (m.toNat + 1) * (m.toNat + 1) ≤ u.natAbs * u.natAbs := Nat.mul_le_mul hu_ge hu_ge
  have hcast : (((m.toNat + 1) * (m.toNat + 1) : Nat) : Int) ≤ ((u.natAbs * u.natAbs : Nat) : Int) :=
    Int.ofNat_le.mpr hmul
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, h1, h2] at hcast
  simp only [Int.natCast_one] at hcast; omega

/-- Check if `D(v)` is strictly sandwiched between `(2*v + b)²` and `(2*v + b + 1)²` for all `v ≥ lo`. -/
def polySqSandwichAt (lo : Nat) (D : Poly) (b : Int) : Bool :=
  let m : Poly := [b, 2]
  let m1 : Poly := [b + 1, 2]
  let loDiff := Poly.sub D (Poly.mul m m)
  let hiDiff := Poly.sub (Poly.mul m1 m1) D
  (2 * (lo : Int) + b ≥ 0) &&
  (loDiff.shiftBy lo).isStrictlyPosNat &&
  (hiDiff.shiftBy lo).isStrictlyPosNat

private theorem polySqSandwichAt_sound (lo : Nat) (D : Poly) (b : Int)
    (h : polySqSandwichAt lo D b = true) (v : Nat) (hv : v ≥ lo) (u : Int)
    (hu : u * u = D.eval (v : Int)) : False := by
  unfold polySqSandwichAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := Poly.eval_pos_of_isStrictlyPosNat _ h.1.2 (v - lo)
  have h2 := Poly.eval_pos_of_isStrictlyPosNat _ h.2 (v - lo)
  rw [Poly.eval_shiftBy, Poly.eval_sub, Poly.eval_mul] at h1 h2
  have hcast : ((v - lo : Nat) : Int) + (lo : Int) = (v : Int) := by omega
  rw [hcast] at h1 h2
  have hm : Poly.eval [b, 2] (v : Int) = 2 * (v : Int) + b := by simp [Poly.eval]; rw [Int.mul_comm]; omega
  have hm1 : Poly.eval [b + 1, 2] (v : Int) = (2 * (v : Int) + b) + 1 := by simp [Poly.eval]; rw [Int.mul_comm]; omega
  rw [hm] at h1; rw [hm1] at h2
  exact no_int_sq_between u (2 * (v : Int) + b) (by omega) (by omega) (by omega)

/-- Check if `P(v) + c1 * w + c2 * w² = 0` (`c2 = ±1`, `c1` constant) has no solution for `v ≥ lo`
    by completing the square: `(2*w + c1/c2)² = c1² - 4*c2*P(v)` sandwiched between consecutive squares. -/
def quadSqSandwich (lo : Nat) (bp : BivPoly) : Bool :=
  match bp with
  | [P, [c1], [c2]] =>
    if c2 == 1 || c2 == -1 then
      let D := Poly.sub [c1 * c1] (Poly.mul [4 * c2] P)
      ([-2, -1, 0, 1, 2, 3, 4, 5, 6] : List Int).any (polySqSandwichAt lo D)
    else false
  | _ => false

private theorem quadSqSandwich_sound (lo : Nat) (bp : BivPoly)
    (h : quadSqSandwich lo bp = true) (v : Nat) (hv : v ≥ lo) (w : Int)
    (heq : bp.eval (v : Int) w = 0) : False := by
  unfold quadSqSandwich at h
  match bp with
  | [P, [c1], [c2]] =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    split at h
    · rename_i hc2
      simp only [List.any_eq_true] at h
      rcases h with ⟨b, _, hb⟩
      have hEval : P.eval (v : Int) + c1 * w + c2 * w * w = 0 := by
        simp only [BivPoly.eval, Poly.eval] at heq
        have : P.eval (v : Int) + w * (c1 + (v : Int) * 0 + w * (c2 + (v : Int) * 0 + w * 0)) =
               P.eval (v : Int) + c1 * w + c2 * w * w := by
          simp [Int.mul_add, Int.mul_comm]; omega
        omega
      have hD : (Poly.sub [c1 * c1] (Poly.mul [4 * c2] P)).eval (v : Int) =
          (2 * c2 * w + c1) * (2 * c2 * w + c1) := by
        rw [Poly.eval_sub, Poly.eval_mul]
        simp only [Poly.eval]
        rcases hc2 with rfl | rfl
        · have hsq : (2 * 1 * w + c1) * (2 * 1 * w + c1) = 4 * (w * w) + 4 * (c1 * w) + c1 * c1 := by
            have h1 : (2 * 1 * w + c1) * (2 * 1 * w + c1) = (2 * w) * (2 * w) + (2 * w) * c1 + c1 * (2 * w) + c1 * c1 := by
              simp [Int.mul_add, Int.add_mul]; omega
            have h2 : (2 * w) * (2 * w) = 4 * (w * w) := by
              have : (2 : Int) * 2 = 4 := rfl
              calc (2 * w) * (2 * w) = (2 * 2) * (w * w) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              _ = 4 * (w * w) := by rw [this]
            have h3 : (2 * w) * c1 + c1 * (2 * w) = 4 * (c1 * w) := by
              have : (2 : Int) + 2 = 4 := rfl
              calc (2 * w) * c1 + c1 * (2 * w) = 2 * (c1 * w) + 2 * (c1 * w) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              _ = (2 + 2) * (c1 * w) := by rw [Int.add_mul]
              _ = 4 * (c1 * w) := by rw [this]
            omega
          have hP : 4 * P.eval (v : Int) = -(4 * (c1 * w) + 4 * (w * w)) := by
            have : P.eval (v : Int) = -(c1 * w + w * w) := by
              have : 1 * w * w = w * w := by simp
              omega
            rw [this, Int.mul_neg, Int.mul_add]
          simp only [Int.mul_zero, Int.add_zero]
          have : 4 * 1 * P.eval (v : Int) = 4 * P.eval (v : Int) := by simp
          omega
        · have hsq : (2 * (-1) * w + c1) * (2 * (-1) * w + c1) = 4 * (w * w) - 4 * (c1 * w) + c1 * c1 := by
            have h1 : (2 * (-1) * w + c1) * (2 * (-1) * w + c1) = (-2 * w) * (-2 * w) + (-2 * w) * c1 + c1 * (-2 * w) + c1 * c1 := by
              have : (2 : Int) * (-1) = -2 := rfl
              rw [this]; simp [Int.mul_add, Int.add_mul]; omega
            have h2 : (-2 * w) * (-2 * w) = 4 * (w * w) := by
              have : (-2 : Int) * (-2) = 4 := rfl
              calc (-2 * w) * (-2 * w) = ((-2) * (-2)) * (w * w) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              _ = 4 * (w * w) := by rw [this]
            have h3 : (-2 * w) * c1 + c1 * (-2 * w) = -(4 * (c1 * w)) := by
              have : (-2 : Int) + (-2) = -4 := rfl
              calc (-2 * w) * c1 + c1 * (-2 * w) = (-2) * (c1 * w) + (-2) * (c1 * w) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              _ = ((-2) + (-2)) * (c1 * w) := by rw [Int.add_mul]
              _ = (-4) * (c1 * w) := by rw [this]
              _ = -(4 * (c1 * w)) := by simp [Int.neg_mul]
            omega
          have hP : 4 * (-1) * P.eval (v : Int) = 4 * (c1 * w) - 4 * (w * w) := by
            have : P.eval (v : Int) = w * w - c1 * w := by
              have : (-1) * w * w = -(w * w) := by simp [Int.neg_mul]
              omega
            rw [this]
            have h4 : (4 : Int) * (-1) = -4 := rfl
            rw [h4, Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
          simp only [Int.mul_zero, Int.add_zero]
          omega
      exact polySqSandwichAt_sound lo _ b hb v hv (2 * c2 * w + c1) hD.symm
    · simp at h
  | [] | [_] | [_, _] | [_, [], _] | [_, _ :: _ :: _, _] | [_, _, []] | [_, _, _ :: _ :: _]
  | _ :: _ :: _ :: _ :: _ => simp at h

/-- Check if `∃y1. a = b` has no solution with `x > k` via square-sandwich in `y1` or `x`. -/
def ex1SqSandwichUnsatAbove (k : Nat) (a b : Term 1) : Bool :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  let diffT := BivPoly.sub a.swapXY.toBivPoly b.swapXY.toBivPoly
  quadSqSandwich (k + 1) diff || quadSqSandwich 0 diffT

theorem ex1SqSandwichUnsatAbove_sound (k : Nat) (a b : Term 1)
    (h : ex1SqSandwichUnsatAbove k a b = true) :
    ∀ x : Nat, x > k → ¬ ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  intro x hx ⟨y, hy⟩
  unfold ex1SqSandwichUnsatAbove at h
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · have hdiff : (BivPoly.sub a.toBivPoly b.toBivPoly).eval (x : Int) (y : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly a x y, Term.eval_toBivPoly b x y]; omega
    exact quadSqSandwich_sound (k + 1) _ h1 x (by omega) (y : Int) hdiff
  · have hdiff : (BivPoly.sub a.swapXY.toBivPoly b.swapXY.toBivPoly).eval (y : Int) (x : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly a.swapXY y x, Term.eval_toBivPoly b.swapXY y x,
          Term.eval_swapXY a y x, Term.eval_swapXY b y x]; omega
    exact quadSqSandwich_sound 0 _ h2 y (Nat.zero_le y) (x : Int) hdiff

/-- Check if `∃y1. a = b` has a small witness `(x, y1)` with `x ≤ min k 12` and `y1 ≤ 12`. -/
def ex1HasWitnessAtX (a b : Term 1) (x : Nat) : Nat → Bool
  | 0 => a.eval (extendEnv 0 (fun _ => x)) == b.eval (extendEnv 0 (fun _ => x))
  | y + 1 => (a.eval (extendEnv (y + 1) (fun _ => x)) == b.eval (extendEnv (y + 1) (fun _ => x))) ||
             ex1HasWitnessAtX a b x y

private theorem ex1HasWitnessAtX_sound (a b : Term 1) (x n : Nat)
    (h : ex1HasWitnessAtX a b x n = true) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  induction n with
  | zero => exact ⟨0, beq_iff_eq.mp h⟩
  | succ m ih =>
    simp only [ex1HasWitnessAtX, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h1 | h2
    · exact ⟨m + 1, h1⟩
    · exact ih h2

def ex1HasSmallWitness (k : Nat) (a b : Term 1) : Nat → Bool
  | 0 => ex1HasWitnessAtX a b 0 12
  | x + 1 => (x + 1 ≤ k && ex1HasWitnessAtX a b (x + 1) 12) || ex1HasSmallWitness k a b x

private theorem ex1HasSmallWitness_sound (k : Nat) (a b : Term 1) (n : Nat)
    (h : ex1HasSmallWitness k a b n = true) :
    ∃ c : Nat, c ≤ k ∧ ∃ y : Nat, a.eval (extendEnv y (fun _ => c)) = b.eval (extendEnv y (fun _ => c)) := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le k, ex1HasWitnessAtX_sound a b 0 12 h⟩
  | succ m ih =>
    simp only [ex1HasSmallWitness, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hw⟩ | hrest
    · exact ⟨m + 1, hle, ex1HasWitnessAtX_sound a b (m + 1) 12 hw⟩
    · exact ih hrest

/-! ## 6. Witness Deciders for `¬∃(=)` and `¬∃∃(=)` -/

private theorem poly_eval_mod2 (p : Poly) (x : Nat) :
    p.eval (x : Int) % 2 = p.eval ((x % 2 : Nat) : Int) % 2 := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [Poly.eval]
    rw [Int.add_emod, Int.mul_emod, ih]
    conv => rhs; rw [Int.add_emod, Int.mul_emod]
    have hx : (x : Int) % 2 = ((x % 2 : Nat) : Int) % 2 := by omega
    rw [hx]

private theorem poly_eval_nonneg_of_all_ge0 (p : Poly) (h : p.all (· ≥ 0) = true) (x : Nat) :
    0 ≤ p.eval (x : Int) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Poly.eval]
    have hrest := ih h.2
    have hmul : 0 ≤ (x : Int) * Poly.eval rest (x : Int) := Int.mul_nonneg (by omega) hrest
    omega

/-- Check if `∃y1. a = b` is sat for all `x : Nat` via `2 * y1 = P(x)` with `P(x) ≥ 0` and `P(x)` always even. -/
def ex1EvenDiv2Sat (a b : Term 1) : Bool :=
  match bivAsLinY (BivPoly.sub a.toBivPoly b.toBivPoly) with
  | some (P, Q) =>
    let is2 (q : Poly) : Bool := match q with | c :: r => c == 2 && r.all (· == 0) | [] => false
    let isNeg2 (q : Poly) : Bool := match q with | c :: r => c == -2 && r.all (· == 0) | [] => false
    let checkP (p : Poly) : Bool :=
      p.all (· ≥ 0) && (p.eval 0 % 2 == 0) && (p.eval 1 % 2 == 0)
    (is2 Q && checkP (Poly.neg P)) || (isNeg2 Q && checkP P)
  | none => false

theorem ex1EvenDiv2Sat_sound (a b : Term 1) (h : ex1EvenDiv2Sat a b = true) (x : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  unfold ex1EvenDiv2Sat at h
  cases hlin : bivAsLinY (BivPoly.sub a.toBivPoly b.toBivPoly) with
  | none => simp [hlin] at h
  | some pair =>
    rcases pair with ⟨P, Q⟩
    simp only [hlin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have solve : ∀ (p : Poly), p.all (· ≥ 0) = true → p.eval 0 % 2 = 0 → p.eval 1 % 2 = 0 →
        (∀ y : Nat, BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) =
          -(p.eval (x : Int)) + 2 * (y : Int) ∨
          BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) =
          p.eval (x : Int) + (-2) * (y : Int)) →
        ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
      intro p hnn he0 he1 hform
      have hge0 := poly_eval_nonneg_of_all_ge0 p hnn x
      have heven : p.eval (x : Int) % 2 = 0 := by
        rw [poly_eval_mod2]
        have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with h0 | h1
        · rw [h0]; exact he0
        · rw [h1]; exact he1
      let y : Nat := (p.eval (x : Int)).toNat / 2
      refine ⟨y, ?_⟩
      have hy : 2 * (y : Int) = p.eval (x : Int) := by
        have hnat : ((p.eval (x : Int)).toNat : Int) = p.eval (x : Int) := Int.toNat_of_nonneg hge0
        omega
      have hdiff : (BivPoly.sub a.toBivPoly b.toBivPoly).eval (x : Int) (y : Int) = 0 := by
        rcases hform y with hf | hf <;> omega
      rw [BivPoly.eval_sub, Term.eval_toBivPoly a x y, Term.eval_toBivPoly b x y] at hdiff
      omega
    rcases h with ⟨hQ, ⟨hnn, he0⟩, he1⟩ | ⟨hQ, ⟨hnn, he0⟩, he1⟩
    · cases Q with
      | nil => simp at hQ
      | cons c r =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hQ
        apply solve (Poly.neg P) hnn he0 he1
        intro y; left
        rw [bivAsLinY_eval _ P (c :: r) hlin (x : Int) (y : Int), Poly.eval_neg]
        have hz := poly_eval_all_zero r hQ.2 (x : Int)
        simp only [Poly.eval, hQ.1, hz]; omega
    · cases Q with
      | nil => simp at hQ
      | cons c r =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hQ
        apply solve P hnn he0 he1
        intro y; right
        rw [bivAsLinY_eval _ P (c :: r) hlin (x : Int) (y : Int)]
        have hz := poly_eval_all_zero r hQ.2 (x : Int)
        simp only [Poly.eval, hQ.1, hz]; omega

def dShiftX1 {d : Nat} : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then .succ (.var i) else .var i
  | .succ t => .succ (dShiftX1 t)
  | .add a b => .add (dShiftX1 a) (dShiftX1 b)
  | .mul a b => .mul (dShiftX1 a) (dShiftX1 b)

def dEnvShiftX1 {d : Nat} (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == d then env i + 1 else env i

private theorem eval_dShiftX1 {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    (dShiftX1 t).eval env = t.eval (dEnvShiftX1 env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [dShiftX1]
    by_cases h : (i.val == d) = true
    · simp [h, Term.eval, dEnvShiftX1]
    · simp [h, Term.eval, dEnvShiftX1]
  | succ t ih => simp [dShiftX1, Term.eval, ih]
  | add a b iha ihb => simp [dShiftX1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [dShiftX1, Term.eval, iha, ihb]

/-- Substitute `x := S(var 0)` and `y1 := t` into `Term 1` to get `Term 0` (in `m = x - 1`). -/
def subst1ShiftX (t : Term 0) (u : Term 1) : Term 0 :=
  Term.substAt 0 t (dShiftX1 u)

private theorem eval_subst1ShiftX (t : Term 0) (u : Term 1) (m : Nat) :
    (subst1ShiftX t u).eval (fun _ => m) = u.eval (extendEnv (t.eval (fun _ => m)) (fun _ => m + 1)) := by
  unfold subst1ShiftX
  rw [Term.eval_substAt, pnfInsertEnv_zero, eval_dShiftX1]
  have henv : dEnvShiftX1 (extendEnv (t.eval (fun (_ : Fin 1) => m)) (fun (_ : Fin 1) => m)) =
      extendEnv (t.eval (fun (_ : Fin 1) => m)) (fun (_ : Fin 1) => m + 1) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl
  rw [henv]

def shiftWitnessTerms0 : List (Term 0) :=
  let m : Term 0 := .var ⟨0, by omega⟩
  [ .zero, .succ .zero, .succ (.succ .zero), m, .succ m, .succ (.succ m),
    .add m m, .succ (.add m m), .add (.mul m m) (.add m m), .add (.add m m) (.succ (.succ .zero)) ]

/-- Check if `∃y1. a = b` is sat for all `x ≥ 1` via a witness `y1 = t(x - 1)` from `shiftWitnessTerms0`. -/
def ex1ShiftSatAbove0 (a b : Term 1) : Bool :=
  shiftWitnessTerms0.any fun t =>
    match polyOfTerm (subst1ShiftX t a), polyOfTerm (subst1ShiftX t b) with
    | some pa, some pb => (Poly.sub pa pb).all (· == 0)
    | _, _ => false

theorem ex1ShiftSatAbove0_sound (a b : Term 1) (h : ex1ShiftSatAbove0 a b = true) (m : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => m + 1)) = b.eval (extendEnv y (fun _ => m + 1)) := by
  unfold ex1ShiftSatAbove0 at h
  simp only [List.any_eq_true] at h
  rcases h with ⟨t, _, hz⟩
  cases hpa : polyOfTerm (subst1ShiftX t a) with
  | none => simp [hpa] at hz
  | some pa =>
    cases hpb : polyOfTerm (subst1ShiftX t b) with
    | none => simp [hpa, hpb] at hz
    | some pb =>
      simp only [hpa, hpb] at hz
      refine ⟨t.eval (fun _ => m), ?_⟩
      have hzero := poly_eval_all_zero _ hz (m : Int)
      rw [Poly.eval_sub, polyOfTerm_eval _ pa m (fun _ => m) rfl hpa,
          polyOfTerm_eval _ pb m (fun _ => m) rfl hpb,
          eval_subst1ShiftX t a m, eval_subst1ShiftX t b m] at hzero
      omega

/-- Check if `∃y1. ∃y2. a = b` is sat for all `x ≥ 1` via a pair `(t1, t2)` of witnesses in `m = x - 1`. -/
def ex2ShiftSatAbove0 (a b : Term 2) : Bool :=
  shiftWitnessTerms0.any fun t1 =>
    shiftWitnessTerms0.any fun t2 =>
      let a1 : Term 1 := Term.substAt 0 (t2.liftAt 0) a
      let b1 : Term 1 := Term.substAt 0 (t2.liftAt 0) b
      match polyOfTerm (subst1ShiftX t1 a1), polyOfTerm (subst1ShiftX t1 b1) with
      | some pa, some pb => (Poly.sub pa pb).all (· == 0)
      | _, _ => false

private theorem eval_liftAt0_0 (t : Term 0) (v : Nat) (env : Fin 1 → Nat) :
    (t.liftAt 0).eval (extendEnv v env) = t.eval env := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨idx, hidx⟩; match idx with | 0 => rfl
  | succ t ih => simp [Term.liftAt, Term.eval, ih]
  | add a b iha ihb => simp [Term.liftAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.liftAt, Term.eval, iha, ihb]

theorem ex2ShiftSatAbove0_sound (a b : Term 2) (h : ex2ShiftSatAbove0 a b = true) (m : Nat) :
    ∃ y1 y2 : Nat,
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => m + 1))) =
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => m + 1))) := by
  unfold ex2ShiftSatAbove0 at h
  simp only [List.any_eq_true] at h
  rcases h with ⟨t1, _, t2, _, hz⟩
  cases hpa : polyOfTerm (subst1ShiftX t1 (Term.substAt 0 (t2.liftAt 0) a)) with
  | none => simp [hpa] at hz
  | some pa =>
    cases hpb : polyOfTerm (subst1ShiftX t1 (Term.substAt 0 (t2.liftAt 0) b)) with
    | none => simp [hpa, hpb] at hz
    | some pb =>
      simp only [hpa, hpb] at hz
      refine ⟨t1.eval (fun _ => m), t2.eval (fun _ => m + 1), ?_⟩
      have hzero := poly_eval_all_zero _ hz (m : Int)
      rw [Poly.eval_sub, polyOfTerm_eval _ pa m (fun _ => m) rfl hpa,
          polyOfTerm_eval _ pb m (fun _ => m) rfl hpb,
          eval_subst1ShiftX t1 _ m, eval_subst1ShiftX t1 _ m,
          Term.eval_substAt, pnfInsertEnv_zero, Term.eval_substAt, pnfInsertEnv_zero,
          eval_liftAt0_0] at hzero
      omega

/-! ## 7. Combined Diophantine Decider on `EPNF` -/

def decideDiophantine (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex false body =>
    pnfExEqUnsat body ||
    match body with
    | .qf (.eq a b) =>
      ex1LinDivUnsatAbove k a b ||
      ex1SqSandwichUnsatAbove k a b ||
      ex1HasSmallWitness k a b (min k 12)
    | .qf (.neq a b) =>
      (BivPoly.sub a.toBivPoly b.toBivPoly).all (fun p => p.all (· == 0))
    | _ => false
  | .ex true body =>
    pnfExEqUnsat body ||
    match body with
    | .qf (.eq a b) =>
      findEx1UnsatAt k a b (min k 12) ||
      ex1EvenDiv2Sat a b ||
      ex1ShiftSatAbove0 a b
    | .ex (.qf (.eq a b)) =>
      ex2ShiftSatAbove0 a b
    | _ => false
  | .qf _ => false

theorem decideDiophantine_sound (k : Nat) (φ : Formula 0) (h : decideDiophantine k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hm, huniq⟩
  have hm' : φ.toEPNF.eval m := (φ.eval_toEPNF m).mpr hm
  unfold decideDiophantine at h
  cases he : φ.toEPNF with
  | qf _ => simp [he] at h
  | ex neg body =>
    simp only [he] at h
    rw [he] at hm'
    cases neg with
    | false =>
      simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases hm' with ⟨v, hv⟩
        exact absurd hv (pnfExEqUnsat_sound body h1 (extendEnv v (fun _ => m)))
      · cases body with
        | qf q =>
          cases q with
          | eq a b =>
            simp only [Bool.or_eq_true] at h2
            rcases h2 with (hlin | hsq) | hw
            · by_cases hle : m ≤ k
              · exact hle
              · exact absurd hm' (ex1LinDivUnsatAbove_sound k a b hlin m (by omega))
            · by_cases hle : m ≤ k
              · exact hle
              · exact absurd hm' (ex1SqSandwichUnsatAbove_sound k a b hsq m (by omega))
            · obtain ⟨c, hcle, hcw⟩ := ex1HasSmallWitness_sound k a b (min k 12) hw
              have sc : Sat φ c := (φ.eval_toEPNF c).mp (by rw [he]; exact hcw)
              have ec := huniq c sc; omega
          | neq a b =>
            rcases hm' with ⟨y, hy⟩
            have hz := biv_eval_all_zero _ h2 (m : Int) (y : Int)
            rw [BivPoly.eval_sub, Term.eval_toBivPoly a m y, Term.eval_toBivPoly b m y] at hz
            exact absurd (by omega) hy
          | and _ _ | or _ _ => simp at h2
        | ex _ | all _ => simp at h2
    | true =>
      simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · have s1 : Sat φ (k + 1) := (φ.eval_toEPNF (k + 1)).mp (by
          rw [he]; rintro ⟨v, hv⟩; exact pnfExEqUnsat_sound body h1 (extendEnv v (fun _ => k + 1)) hv)
        have s2 : Sat φ (k + 2) := (φ.eval_toEPNF (k + 2)).mp (by
          rw [he]; rintro ⟨v, hv⟩; exact pnfExEqUnsat_sound body h1 (extendEnv v (fun _ => k + 2)) hv)
        have e1 := huniq (k + 1) s1; have e2 := huniq (k + 2) s2; omega
      · cases body with
        | qf q =>
          cases q with
          | eq a b =>
            simp only [Bool.or_eq_true] at h2
            rcases h2 with (hf | hev) | hsh
            · obtain ⟨c, hcle, hcu⟩ := findEx1UnsatAt_sound k a b (min k 12) hf
              have sc : Sat φ c := (φ.eval_toEPNF c).mp (by rw [he]; exact hcu)
              have ec := huniq c sc; omega
            · exact absurd (ex1EvenDiv2Sat_sound a b hev m) hm'
            · by_cases h0 : m = 0
              · omega
              · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
                exact absurd (ex1ShiftSatAbove0_sound a b hsh n) hm'
          | neq _ _ | and _ _ | or _ _ => simp at h2
        | ex body2 =>
          cases body2 with
          | qf q =>
            cases q with
            | eq a b =>
              by_cases h0 : m = 0
              · omega
              · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
                exact absurd (ex2ShiftSatAbove0_sound a b h2 n) hm'
            | neq _ _ | and _ _ | or _ _ => simp at h2
          | ex _ | all _ => simp at h2
        | all _ => simp at h2

/-- Verdict decider for Σ₁/Π₁ Diophantine formulas operating directly on `PNF 0`. -/
def verdictDioph (k : Nat) (φ : Formula 0) : Verdict :=
  match φ.toPNF with
  | .qf _ => .unknown
  | .ex p =>
    let body := p.elimEq
    if pnfExEqUnsat body then .unsat
    else match body with
    | .qf (.eq a b) =>
      if ex1LinDivUnsatAbove k a b || ex1SqSandwichUnsatAbove k a b then .allLe k
      else .unknown
    | .qf (.neq a b) =>
      if (BivPoly.sub a.toBivPoly b.toBivPoly).all (fun p => p.all (· == 0)) then .unsat
      else .unknown
    | _ => .unknown
  | .all p =>
    let body := p.neg.elimEq
    if pnfExEqUnsat body then .constSat
    else match body with
    | .qf (.eq a b) =>
      if ex1UnsatAtPoly 0 a b then .witness 0
      else if ex1UnsatAtPoly 1 a b then .witness 1
      else if ex1UnsatAtPoly 2 a b then .witness 2
      else if ex1UnsatAtPoly 3 a b then .witness 3
      else if ex1UnsatAtPoly 4 a b then .witness 4
      else if ex1UnsatAtPoly 5 a b then .witness 5
      else if ex1ShiftSatAbove0 a b then .allLe 0
      else .unknown
    | .ex (.qf (.eq a b)) =>
      if ex2ShiftSatAbove0 a b then .allLe 0
      else .unknown
    | _ => .unknown

theorem verdictDioph_sound (k : Nat) (φ : Formula 0) : (verdictDioph k φ).Holds φ := by
  unfold verdictDioph
  cases hpnf : φ.toPNF with
  | qf _ => trivial
  | ex p =>
    have heq : ∀ m, Sat φ m ↔ ∃ v, p.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      exact ⟨fun hm => let ⟨v, hv⟩ := h.mpr hm; ⟨v, (p.eval_elimEq _).mpr hv⟩,
             fun ⟨v, hv⟩ => h.mp ⟨v, (p.eval_elimEq _).mp hv⟩⟩
    dsimp only
    split
    · rename_i hu
      intro m hm
      rcases (heq m).mp hm with ⟨v, hv⟩
      exact pnfExEqUnsat_sound p.elimEq hu (extendEnv v (fun _ => m)) hv
    · cases hbody : p.elimEq with
      | qf q =>
        cases q with
        | eq a b =>
          simp only []
          split
          · rename_i hle
            intro m hm
            rcases (heq m).mp hm with ⟨v, hv⟩
            rw [hbody] at hv; simp only [PNF.eval, QF.eval] at hv
            simp only [Bool.or_eq_true] at hle
            by_cases hmk : m ≤ k
            · exact hmk
            · exfalso
              rcases hle with h1 | h2
              · exact ex1LinDivUnsatAbove_sound k a b h1 m (by omega) ⟨v, hv⟩
              · exact ex1SqSandwichUnsatAbove_sound k a b h2 m (by omega) ⟨v, hv⟩
          · trivial
        | neq a b =>
          simp only []
          split
          · rename_i hz
            intro m hm
            rcases (heq m).mp hm with ⟨v, hv⟩
            rw [hbody] at hv; simp only [PNF.eval, QF.eval] at hv
            have hz' := biv_eval_all_zero _ hz (m : Int) (v : Int)
            rw [BivPoly.eval_sub, Term.eval_toBivPoly a m v, Term.eval_toBivPoly b m v] at hz'
            exact hv (by omega)
          · trivial
        | _ => trivial
      | _ => trivial
  | all p =>
    have heq : ∀ m, Sat φ m ↔ ¬ ∃ v, p.neg.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      constructor
      · intro hm ⟨v, hv⟩
        exact (p.eval_neg _).mp ((p.neg.eval_elimEq _).mp hv) (h.mpr hm v)
      · intro hnot
        apply h.mp; intro v
        match Classical.em (p.eval (extendEnv v (fun _ => m))) with
        | Or.inl hv => exact hv
        | Or.inr hnv => exact absurd ⟨v, (p.neg.eval_elimEq _).mpr ((p.eval_neg _).mpr hnv)⟩ hnot
    dsimp only
    split
    · rename_i hu
      intro m
      have hall : ∀ n, Sat φ n := fun n => (heq n).mpr (fun ⟨v, hv⟩ =>
        pnfExEqUnsat_sound p.neg.elimEq hu (extendEnv v (fun _ => n)) hv)
      exact ⟨fun _ => hall 0, fun _ => hall m⟩
    · cases hbody : p.neg.elimEq with
      | qf q =>
        cases q with
        | eq a b =>
          have satAt : ∀ w, ex1UnsatAtPoly w a b = true → Sat φ w := fun w hu =>
            (heq w).mpr (by rw [hbody]; exact ex1UnsatAtPoly_sound w a b hu)
          simp only []
          split; · exact satAt 0 ‹_›
          split; · exact satAt 1 ‹_›
          split; · exact satAt 2 ‹_›
          split; · exact satAt 3 ‹_›
          split; · exact satAt 4 ‹_›
          split; · exact satAt 5 ‹_›
          split
          · rename_i hsh
            intro m hm
            cases m with
            | zero => exact Nat.le_refl 0
            | succ m' =>
              exfalso
              have hnot := (heq (m' + 1)).mp hm
              rw [hbody] at hnot
              exact hnot (ex1ShiftSatAbove0_sound a b hsh m')
          · trivial
        | _ => trivial
      | ex inner =>
        cases inner with
        | qf q =>
          cases q with
          | eq a b =>
            simp only []
            split
            · rename_i hsh
              intro m hm
              cases m with
              | zero => exact Nat.le_refl 0
              | succ m' =>
                exfalso
                have hnot := (heq (m' + 1)).mp hm
                rw [hbody] at hnot
                exact hnot (ex2ShiftSatAbove0_sound a b hsh m')
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial

def diophDecider (k : Nat) : Decider := ⟨verdictDioph k, verdictDioph_sound k⟩


/-! ## 1. Unit-product / `1 = t` decider -/

/-- Variable indices forced to equal `1` whenever `t.eval env = 1` (from top-level `mul`). -/
def termForcedOneVars {d : Nat} : Term d → List Nat
  | .var i   => [i.val]
  | .mul a b => termForcedOneVars a ++ termForcedOneVars b
  | _        => []

theorem termForcedOneVars_sound {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat)
    (h1 : t.eval env = 1) :
    ∀ i : Fin (d + 1), i.val ∈ termForcedOneVars t → env i = 1 := by
  induction t with
  | zero => simp [termForcedOneVars]
  | var j =>
    intro i hi
    simp only [termForcedOneVars, List.mem_singleton] at hi
    have hij : i = j := Fin.ext hi
    subst hij
    simpa [Term.eval] using h1
  | succ _ => simp [termForcedOneVars]
  | add _ _ => simp [termForcedOneVars]
  | mul a b iha ihb =>
    intro i hi
    simp only [Term.eval] at h1
    have hab : a.eval env = 1 ∧ b.eval env = 1 := by
      cases ha : a.eval env with
      | zero => rw [ha] at h1; simp at h1
      | succ a' =>
        cases hb : b.eval env with
        | zero => rw [hb] at h1; simp at h1
        | succ b' =>
          rw [ha, hb] at h1
          cases a' with
          | zero => cases b' with | zero => exact ⟨rfl, rfl⟩ | succ _ => simp at h1
          | succ a'' =>
            simp [Nat.mul_add, Nat.add_mul] at h1; omega
    simp only [termForcedOneVars, List.mem_append] at hi
    rcases hi with ha | hb
    · exact iha hab.1 i ha
    · exact ihb hab.2 i hb

/-- Lower bound on `t.eval env` assuming `env i ≥ 1` for all `i.val ∈ ones`. -/
def termMinWithOnes {d : Nat} (ones : List Nat) : Term d → Nat
  | .zero    => 0
  | .var i   => if ones.contains i.val then 1 else 0
  | .succ u  => 1 + termMinWithOnes ones u
  | .add a b => termMinWithOnes ones a + termMinWithOnes ones b
  | .mul a b => termMinWithOnes ones a * termMinWithOnes ones b

theorem termMinWithOnes_le {d : Nat} (ones : List Nat) (t : Term d) (env : Fin (d + 1) → Nat)
    (hones : ∀ i : Fin (d + 1), i.val ∈ ones → 1 ≤ env i) :
    termMinWithOnes ones t ≤ t.eval env := by
  induction t with
  | zero => simp [termMinWithOnes, Term.eval]
  | var i =>
    simp only [termMinWithOnes, Term.eval]
    cases hc : ones.contains i.val with
    | false => exact Nat.zero_le _
    | true =>
      have hmem : i.val ∈ ones := by simpa [List.contains_iff_mem] using hc
      exact hones i hmem
  | succ u ih =>
    simp only [termMinWithOnes, Term.eval]; omega
  | add a b iha ihb =>
    simp only [termMinWithOnes, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termMinWithOnes, Term.eval]
    exact Nat.mul_le_mul iha ihb

/-- Check if `t = 1` is unsatisfiable over `ℕ` via forced-1 factors or `a + a * c` patterns. -/
def termEqOneUnsat {d : Nat} (t : Term d) : Bool :=
  let ones := termForcedOneVars t
  if termMinWithOnes ones t ≥ 2 then true
  else
    match t with
    | .add a (.mul x y) =>
      (a == x && termMinWithOnes [] y ≥ 1) || (a == y && termMinWithOnes [] x ≥ 1)
    | .add (.mul x y) a =>
      (a == x && termMinWithOnes [] y ≥ 1) || (a == y && termMinWithOnes [] x ≥ 1)
    | _ => false

theorem termEqOneUnsat_sound {d : Nat} (t : Term d) (h : termEqOneUnsat t = true)
    (env : Fin (d + 1) → Nat) : t.eval env ≠ 1 := by
  intro heq
  unfold termEqOneUnsat at h
  by_cases hge : termMinWithOnes (termForcedOneVars t) t ≥ 2
  · have hones : ∀ i : Fin (d + 1), i.val ∈ termForcedOneVars t → 1 ≤ env i := by
      intro i hi; have := termForcedOneVars_sound t env heq i hi; omega
    have hle := termMinWithOnes_le (termForcedOneVars t) t env hones
    omega
  · simp only [hge, ↓reduceIte] at h
    have aux : ∀ x y : Nat, 1 ≤ y → x + x * y ≠ 1 := by
      intro x y hy
      cases x with
      | zero => simp
      | succ k =>
        have : (k + 1) * y ≥ 1 := Nat.mul_pos (Nat.succ_pos k) (by omega)
        omega
    cases t with
    | add l r =>
      have checkMul : ∀ (p x y : Term d),
          ((p == x && decide (termMinWithOnes [] y ≥ 1)) || (p == y && decide (termMinWithOnes [] x ≥ 1))) = true →
          p.eval env + x.eval env * y.eval env = 1 → False := by
        intro p x y hm heq'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        rcases hm with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
        · have hle := termMinWithOnes_le [] y env (by intro _ hi; simp at hi)
          exact aux (p.eval env) (y.eval env) (by omega) heq'
        · have hle := termMinWithOnes_le [] x env (by intro _ hi; simp at hi)
          rw [Nat.mul_comm] at heq'
          exact aux (p.eval env) (x.eval env) (by omega) heq'
      cases r with
      | mul x y =>
        simp only [Term.eval] at heq
        exact checkMul l x y h heq
      | zero | var _ | succ _ | add _ _ =>
        cases l with
        | mul x y =>
          simp only [Term.eval] at heq
          rw [Nat.add_comm] at heq
          exact checkMul _ x y h heq
        | _ => simp at h
    | _ => simp at h

/-- Extract the non-`1` side of an equality `1 = t` or `t = 1`. -/
def extractEqOne {d : Nat} (a b : Term d) : Option (Term d) :=
  if a == .succ .zero then some b
  else if b == .succ .zero then some a
  else none

/-- Peel a chain of `∃` quantifiers to reach `.qf (.eq a b)` and check `1 = t`.
    Returns `(isUnsat, forcesXEq1)`. -/
def checkExEqOne : {d : Nat} → PNF d → Bool × Bool
  | _, .ex body => checkExEqOne body
  | d, .qf (.eq a b) =>
    match extractEqOne a b with
    | none => (false, false)
    | some t =>
      (termEqOneUnsat t, (termForcedOneVars t).contains d)
  | _, _ => (false, false)

theorem checkExEqOne_unsat {d : Nat} (p : PNF d) (h : (checkExEqOne p).1 = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env := by
  induction p with
  | ex body ih =>
    rintro ⟨v, hv⟩
    exact ih h (extendEnv v env) hv
  | all _ => simp [checkExEqOne] at h
  | qf q =>
    cases q with
    | eq a b =>
      simp only [checkExEqOne] at h
      unfold extractEqOne at h
      by_cases ha : a = .succ .zero
      · subst ha; simp only [beq_self_eq_true, ↓reduceIte] at h
        intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
        exact termEqOneUnsat_sound b h env heq.symm
      · have hba : (a == .succ .zero) = false := beq_false_of_ne ha
        simp only [hba, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : b = .succ .zero
        · subst hb; simp only [beq_self_eq_true, ↓reduceIte] at h
          intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
          exact termEqOneUnsat_sound a h env heq
        · have hbb : (b == .succ .zero) = false := beq_false_of_ne hb
          simp [hbb] at h
    | neq _ _ => simp [checkExEqOne] at h
    | and _ _ => simp [checkExEqOne] at h
    | or _ _ => simp [checkExEqOne] at h

theorem checkExEqOne_x1 {d : Nat} (p : PNF d) (h : (checkExEqOne p).2 = true)
    (env : Fin (d + 1) → Nat) (hp : p.eval env) : env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  induction p with
  | ex body ih =>
    rcases hp with ⟨v, hv⟩
    have := ih h (extendEnv v env) hv
    simpa [extendEnv] using this
  | all _ => simp [checkExEqOne] at h
  | qf q =>
    cases q with
    | eq a b =>
      simp only [checkExEqOne] at h
      unfold extractEqOne at h
      by_cases ha : a = .succ .zero
      · subst ha; simp only [beq_self_eq_true, ↓reduceIte] at h
        simp only [PNF.eval, QF.eval, Term.eval] at hp
        have hmem : _ ∈ termForcedOneVars b := List.contains_iff_mem.mp h
        exact termForcedOneVars_sound b env hp.symm ⟨_, Nat.lt_succ_self _⟩ hmem
      · have hba : (a == .succ .zero) = false := beq_false_of_ne ha
        simp only [hba, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : b = .succ .zero
        · subst hb; simp only [beq_self_eq_true, ↓reduceIte] at h
          simp only [PNF.eval, QF.eval, Term.eval] at hp
          have hmem : _ ∈ termForcedOneVars a := List.contains_iff_mem.mp h
          exact termForcedOneVars_sound a env hp ⟨_, Nat.lt_succ_self _⟩ hmem
        · have hbb : (b == .succ .zero) = false := beq_false_of_ne hb
          simp [hbb] at h
    | neq _ _ => simp [checkExEqOne] at h
    | and _ _ => simp [checkExEqOne] at h
    | or _ _ => simp [checkExEqOne] at h


/-! ## 5. `S(v) = rhs` decider (`decideSuccEq`) -/

/-- Check if `t.eval env ≥ env v` for all `env`. -/
def termGeVar {d : Nat} (v : Nat) : Term d → Bool
  | .var i => i.val == v
  | .succ u => termGeVar v u
  | .add a b => termGeVar v a || termGeVar v b
  | .mul a b => (termGeVar v a && termMinWithOnes [] b ≥ 1) || (termGeVar v b && termMinWithOnes [] a ≥ 1)
  | .zero => false

theorem termGeVar_sound {d : Nat} (v : Fin (d + 1)) (t : Term d) (h : termGeVar v.val t = true)
    (env : Fin (d + 1) → Nat) : env v ≤ t.eval env := by
  induction t with
  | zero => simp [termGeVar] at h
  | var i =>
    simp only [termGeVar, beq_iff_eq] at h
    have hi : i = v := Fin.ext h
    rw [hi]; exact Nat.le_refl _
  | succ u ih =>
    simp only [termGeVar] at h
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVar, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 := ihb hb
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
      have h3 : b.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Check if `t.eval env ≥ env v + 1` for all `env`. -/
def termGeSuccVar {d : Nat} (v : Nat) : Term d → Bool
  | .succ u => termGeVar v u
  | .add a b => (termGeVar v a && termMinWithOnes [] b ≥ 1) ||
                (termGeVar v b && termMinWithOnes [] a ≥ 1) ||
                termGeSuccVar v a || termGeSuccVar v b
  | .mul a b => (termGeSuccVar v a && termMinWithOnes [] b ≥ 1) ||
                (termGeSuccVar v b && termMinWithOnes [] a ≥ 1)
  | _ => false

theorem termGeSuccVar_sound {d : Nat} (v : Fin (d + 1)) (t : Term d) (h : termGeSuccVar v.val t = true)
    (env : Fin (d + 1) → Nat) : env v + 1 ≤ t.eval env := by
  induction t with
  | zero => simp [termGeSuccVar] at h
  | var _ => simp [termGeSuccVar] at h
  | succ u =>
    simp only [termGeSuccVar] at h
    have := termGeVar_sound v u h env; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeSuccVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ((⟨ha, hb⟩ | ⟨hb, ha⟩) | ha) | hb
    · have h1 := termGeVar_sound v a ha env
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi); omega
    · have h1 := termGeVar_sound v b hb env
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi); omega
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeSuccVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 := ihb hb
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
      have h3 : b.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Check if `t.eval env ≥ env v + 2` assuming `env i ≥ 1` for `i ∈ ones`. -/
def termGtSuccVarWithOnes {d : Nat} (v : Nat) (ones : List Nat) : Term d → Bool
  | .succ u =>
    match u with
    | .add a b => (termGeVar v a && termMinWithOnes ones b ≥ 1) ||
                  (termGeVar v b && termMinWithOnes ones a ≥ 1)
    | .succ w => termGeVar v w
    | _ => false
  | _ => false

theorem termGtSuccVarWithOnes_sound {d : Nat} (v : Fin (d + 1)) (ones : List Nat) (t : Term d)
    (h : termGtSuccVarWithOnes v.val ones t = true) (env : Fin (d + 1) → Nat)
    (hones : ∀ i : Fin (d + 1), i.val ∈ ones → 1 ≤ env i) :
    env v + 2 ≤ t.eval env := by
  cases t with
  | succ u =>
    cases u with
    | add a b =>
      simp only [termGtSuccVarWithOnes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Term.eval]
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have h1 := termGeVar_sound v a ha env
        have h2 := termMinWithOnes_le ones b env hones; omega
      · have h1 := termGeVar_sound v b hb env
        have h2 := termMinWithOnes_le ones a env hones; omega
    | succ w =>
      simp only [termGtSuccVarWithOnes] at h
      have h1 := termGeVar_sound v w h env
      simp only [Term.eval]; omega
    | _ => simp [termGtSuccVarWithOnes] at h
  | _ => simp [termGtSuccVarWithOnes] at h

/-- Check `S(v) = rhs`: returns `(isUnsat, forcesXEq1)`. -/
def checkSuccVarEq {d : Nat} (v : Fin (d + 1)) (rhs : Term d) : Bool × Bool :=
  match rhs with
  | .add a b =>
    if a == .var v then (termEqOneUnsat b, (termForcedOneVars b).contains d)
    else if b == .var v then (termEqOneUnsat a, (termForcedOneVars a).contains d)
    else (false, false)
  | .mul a b =>
    -- (A) `S(v) = v * b` with `b ≥ 3` → unsat
    if a == .var v && termMinWithOnes [] b ≥ 3 then (true, false)
    else if b == .var v && termMinWithOnes [] a ≥ 3 then (true, false)
    -- (B/C) `S(v) = a * b` with `b ≥ S(v)` → `a = 1` forced!
    else if termGeSuccVar v.val b then
      let ones := termForcedOneVars a
      let unsat := termMinWithOnes ones a ≥ 2 || termGtSuccVarWithOnes v.val ones b
      (unsat, ones.contains d)
    else if termGeSuccVar v.val a then
      let ones := termForcedOneVars b
      let unsat := termMinWithOnes ones b ≥ 2 || termGtSuccVarWithOnes v.val ones a
      (unsat, ones.contains d)
    else (false, false)
  | _ => (false, false)

theorem checkSuccVarEq_unsat {d : Nat} (v : Fin (d + 1)) (rhs : Term d)
    (h : (checkSuccVarEq v rhs).1 = true) (env : Fin (d + 1) → Nat) :
    env v + 1 ≠ rhs.eval env := by
  intro heq
  unfold checkSuccVarEq at h
  cases rhs with
  | add a b =>
    dsimp only at h
    split at h
    · rename_i ha; have : a = .var v := by simpa [beq_iff_eq] using ha
      subst this; simp only [Term.eval] at heq
      exact termEqOneUnsat_sound b h env (by omega)
    · split at h
      · rename_i hb; have : b = .var v := by simpa [beq_iff_eq] using hb
        subst this; simp only [Term.eval] at heq
        exact termEqOneUnsat_sound a h env (by omega)
      · simp at h
  | mul a b =>
    dsimp only at h
    have aux3 : ∀ x y : Nat, y ≥ 3 → x + 1 ≠ x * y := by
      intro x y hy he
      cases x with
      | zero => simp at he
      | succ k =>
        have : (k + 1) * y ≥ (k + 1) * 3 := Nat.mul_le_mul_left (k + 1) hy
        omega
    have auxGe : ∀ (p q : Term d), termGeSuccVar v.val q = true →
        (decide (termMinWithOnes (termForcedOneVars p) p ≥ 2) ||
         termGtSuccVarWithOnes v.val (termForcedOneVars p) q) = true →
        env v + 1 = p.eval env * q.eval env → False := by
      intro p q hq hcond heq'
      have hqle := termGeSuccVar_sound v q hq env
      have hp1 : p.eval env = 1 := by
        cases hp : p.eval env with
        | zero => rw [hp] at heq'; simp at heq'
        | succ p' =>
          cases p' with
          | zero => rfl
          | succ p'' =>
            have : (p'' + 1 + 1) * q.eval env ≥ 2 * (env v + 1) := Nat.mul_le_mul (by omega) hqle
            rw [hp] at heq'; omega
      have hones : ∀ i : Fin (d + 1), i.val ∈ termForcedOneVars p → 1 ≤ env i := by
        intro i hi; have := termForcedOneVars_sound p env hp1 i hi; omega
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with h2 | hgt
      · have := termMinWithOnes_le (termForcedOneVars p) p env hones; omega
      · have := termGtSuccVarWithOnes_sound v (termForcedOneVars p) q hgt env hones
        rw [hp1, Nat.one_mul] at heq'; omega
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨rfl, hb⟩
      have := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      simp only [Term.eval] at heq
      exact aux3 (env v) (b.eval env) (by omega) heq
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨rfl, ha⟩
        have := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
        simp only [Term.eval] at heq; rw [Nat.mul_comm] at heq
        exact aux3 (env v) (a.eval env) (by omega) heq
      · split at h
        · rename_i hq; simp only [Term.eval] at heq
          exact auxGe a b hq h heq
        · split at h
          · rename_i hq; simp only [Term.eval] at heq; rw [Nat.mul_comm] at heq
            exact auxGe b a hq h heq
          · simp at h
  | _ => simp at h

theorem checkSuccVarEq_x1 {d : Nat} (v : Fin (d + 1)) (rhs : Term d)
    (h : (checkSuccVarEq v rhs).2 = true) (env : Fin (d + 1) → Nat)
    (heq : env v + 1 = rhs.eval env) : env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  unfold checkSuccVarEq at h
  cases rhs with
  | add a b =>
    dsimp only at h
    split at h
    · rename_i ha; have : a = .var v := by simpa [beq_iff_eq] using ha
      subst this; simp only [Term.eval] at heq
      have hmem : d ∈ termForcedOneVars b := List.contains_iff_mem.mp h
      exact termForcedOneVars_sound b env (by omega) ⟨d, Nat.lt_succ_self d⟩ hmem
    · split at h
      · rename_i hb; have : b = .var v := by simpa [beq_iff_eq] using hb
        subst this; simp only [Term.eval] at heq
        have hmem : d ∈ termForcedOneVars a := List.contains_iff_mem.mp h
        exact termForcedOneVars_sound a env (by omega) ⟨d, Nat.lt_succ_self d⟩ hmem
      · simp at h
  | mul a b =>
    dsimp only at h
    have auxGe : ∀ (p q : Term d), termGeSuccVar v.val q = true →
        (termForcedOneVars p).contains d = true →
        env v + 1 = p.eval env * q.eval env → env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
      intro p q hq hmem heq'
      have hqle := termGeSuccVar_sound v q hq env
      have hp1 : p.eval env = 1 := by
        cases hp : p.eval env with
        | zero => rw [hp] at heq'; simp at heq'
        | succ p' =>
          cases p' with
          | zero => rfl
          | succ p'' =>
            have : (p'' + 1 + 1) * q.eval env ≥ 2 * (env v + 1) := Nat.mul_le_mul (by omega) hqle
            rw [hp] at heq'; omega
      exact termForcedOneVars_sound p env hp1 ⟨d, Nat.lt_succ_self d⟩ (List.contains_iff_mem.mp hmem)
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i hq; simp only [Term.eval] at heq
          exact auxGe a b hq h heq
        · split at h
          · rename_i hq; simp only [Term.eval] at heq; rw [Nat.mul_comm] at heq
            exact auxGe b a hq h heq
          · simp at h
  | _ => simp at h

def checkExSuccEq : {d : Nat} → PNF d → Bool × Bool
  | _, .ex body => checkExSuccEq body
  | _, .qf (.eq (.succ (.var v)) rhs) => checkSuccVarEq v rhs
  | _, .qf (.eq lhs (.succ (.var v))) => checkSuccVarEq v lhs
  | _, _ => (false, false)

theorem checkExSuccEq_unsat {d : Nat} (p : PNF d) (h : (checkExSuccEq p).1 = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env := by
  induction p with
  | ex body ih =>
    rintro ⟨v, hv⟩; exact ih h (extendEnv v env) hv
  | all _ => simp [checkExSuccEq] at h
  | qf q =>
    cases q with
    | eq a b =>
      cases a with
      | succ a' =>
        cases a' with
        | var v =>
          simp only [checkExSuccEq] at h
          intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
          exact checkSuccVarEq_unsat v b h env heq
        | _ =>
          cases b with
          | succ b' =>
            cases b' with
            | var v =>
              simp only [checkExSuccEq] at h
              intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
              exact checkSuccVarEq_unsat v _ h env heq.symm
            | _ => simp [checkExSuccEq] at h
          | _ => simp [checkExSuccEq] at h
      | _ =>
        cases b with
        | succ b' =>
          cases b' with
          | var v =>
            simp only [checkExSuccEq] at h
            intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
            exact checkSuccVarEq_unsat v _ h env heq.symm
          | _ => simp [checkExSuccEq] at h
        | _ => simp [checkExSuccEq] at h
    | _ => simp [checkExSuccEq] at h

theorem checkExSuccEq_x1 {d : Nat} (p : PNF d) (h : (checkExSuccEq p).2 = true)
    (env : Fin (d + 1) → Nat) (hp : p.eval env) : env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  induction p with
  | ex body ih =>
    rcases hp with ⟨v, hv⟩
    have := ih h (extendEnv v env) hv
    simpa [extendEnv] using this
  | all _ => simp [checkExSuccEq] at h
  | qf q =>
    cases q with
    | eq a b =>
      cases a with
      | succ a' =>
        cases a' with
        | var v =>
          simp only [checkExSuccEq] at h
          simp only [PNF.eval, QF.eval, Term.eval] at hp
          exact checkSuccVarEq_x1 v b h env hp
        | _ =>
          cases b with
          | succ b' =>
            cases b' with
            | var v =>
              simp only [checkExSuccEq] at h
              simp only [PNF.eval, QF.eval, Term.eval] at hp
              exact checkSuccVarEq_x1 v _ h env hp.symm
            | _ => simp [checkExSuccEq] at h
          | _ => simp [checkExSuccEq] at h
      | _ =>
        cases b with
        | succ b' =>
          cases b' with
          | var v =>
            simp only [checkExSuccEq] at h
            simp only [PNF.eval, QF.eval, Term.eval] at hp
            exact checkSuccVarEq_x1 v _ h env hp.symm
          | _ => simp [checkExSuccEq] at h
        | _ => simp [checkExSuccEq] at h
    | _ => simp [checkExSuccEq] at h

/-- Verdict decider for unit-product (`1 = t`) and `S(v) = rhs` formulas on `PNF 0`. -/
def verdictUnitSucc (φ : Formula 0) : Verdict :=
  match φ.toPNF with
  | .qf _ => .unknown
  | .ex p =>
    let body := p.elimEq
    let (u1, x1) := checkExEqOne body
    let (u2, x2) := checkExSuccEq body
    if u1 || u2 then .unsat
    else if x1 || x2 then .allLe 1
    else .unknown
  | .all p =>
    let body := p.neg.elimEq
    if (checkExEqOne body).1 || (checkExSuccEq body).1 then .constSat
    else .unknown

theorem verdictUnitSucc_sound (φ : Formula 0) : (verdictUnitSucc φ).Holds φ := by
  unfold verdictUnitSucc
  cases hpnf : φ.toPNF with
  | qf _ => trivial
  | ex p =>
    have heq : ∀ m, Sat φ m ↔ ∃ v, p.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      exact ⟨fun hm => let ⟨v, hv⟩ := h.mpr hm; ⟨v, (p.eval_elimEq _).mpr hv⟩,
             fun ⟨v, hv⟩ => h.mp ⟨v, (p.eval_elimEq _).mp hv⟩⟩
    dsimp only
    split
    · rename_i hu
      simp only [Bool.or_eq_true] at hu
      intro m hm
      rcases (heq m).mp hm with ⟨v, hv⟩
      rcases hu with h1 | h2
      · exact checkExEqOne_unsat p.elimEq h1 (extendEnv v (fun _ => m)) hv
      · exact checkExSuccEq_unsat p.elimEq h2 (extendEnv v (fun _ => m)) hv
    split
    · rename_i hx
      simp only [Bool.or_eq_true] at hx
      intro m hm
      rcases (heq m).mp hm with ⟨v, hv⟩
      rcases hx with h1 | h2
      · have := checkExEqOne_x1 p.elimEq h1 (extendEnv v (fun _ => m)) hv
        simp only [extendEnv] at this; omega
      · have := checkExSuccEq_x1 p.elimEq h2 (extendEnv v (fun _ => m)) hv
        simp only [extendEnv] at this; omega
    · trivial
  | all p =>
    have heq : ∀ m, Sat φ m ↔ ¬ ∃ v, p.neg.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      constructor
      · intro hm ⟨v, hv⟩
        exact (p.eval_neg _).mp ((p.neg.eval_elimEq _).mp hv) (h.mpr hm v)
      · intro hnot
        apply h.mp; intro v
        match Classical.em (p.eval (extendEnv v (fun _ => m))) with
        | Or.inl hv => exact hv
        | Or.inr hnv => exact absurd ⟨v, (p.neg.eval_elimEq _).mpr ((p.eval_neg _).mpr hnv)⟩ hnot
    dsimp only
    split
    · rename_i hu
      simp only [Bool.or_eq_true] at hu
      intro m
      have hall : ∀ n, Sat φ n := fun n => (heq n).mpr (fun ⟨v, hv⟩ => by
        rcases hu with h1 | h2
        · exact checkExEqOne_unsat p.neg.elimEq h1 (extendEnv v (fun _ => n)) hv
        · exact checkExSuccEq_unsat p.neg.elimEq h2 (extendEnv v (fun _ => n)) hv)
      exact ⟨fun _ => hall 0, fun _ => hall m⟩
    · trivial

def unitSuccDecider : Decider := ⟨verdictUnitSucc, verdictUnitSucc_sound⟩

/-- `decideBivMod` as a `Verdict` decider (`.unsat`). -/
def verdictBivMod (φ : Formula 0) : Verdict :=
  if decideBivMod φ then .unsat else .unknown

theorem verdictBivMod_sound (φ : Formula 0) : (verdictBivMod φ).Holds φ := by
  unfold verdictBivMod
  split
  · rename_i h; exact decideBivMod_sound φ h
  · trivial

def bivModDecider : Decider := ⟨verdictBivMod, verdictBivMod_sound⟩

/-- `decideNotExAddBound k` as a `Verdict` decider (`.allLe k`). -/
def verdictNotExAddBound (k : Nat) (φ : Formula 0) : Verdict :=
  if decideNotExAddBound k φ then .allLe k else .unknown

theorem verdictNotExAddBound_sound (k : Nat) (φ : Formula 0) :
    (verdictNotExAddBound k φ).Holds φ := by
  unfold verdictNotExAddBound
  split
  · rename_i h
    intro m hsat
    by_cases hle : m ≤ k
    · exact hle
    · exfalso
      have hgt : k < m := by omega
      match φ with
      | .not (.ex (.eq a b)) =>
        simp only [decideNotExAddBound, Bool.or_eq_true] at h
        rcases h with (h1 | h2) | h3
        · obtain ⟨y, hy⟩ := addEqSatAbove_sound k a b h1 m hgt; exact hsat ⟨y, hy⟩
        · obtain ⟨y, hy⟩ := addEqSatAbove_sound k b a h2 m hgt; exact hsat ⟨y, hy.symm⟩
        · obtain ⟨y, hy⟩ := bivLinY1SatAbove_sound k a b h3 m hgt; exact hsat ⟨y, hy⟩
      | .not (.ex (.ex (.eq a b))) =>
        simp only [decideNotExAddBound, Bool.or_eq_true] at h
        rcases h with ((h1 | h2) | h3) | h4
        · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h1 m hgt
          rw [Term.eval_substY1, Term.eval_substY1] at hy2; exact hsat ⟨0, y2, hy2⟩
        · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h2 m hgt
          rw [Term.eval_substY1, Term.eval_substY1] at hy2; exact hsat ⟨1, y2, hy2⟩
        · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h3 m hgt
          rw [Term.eval_substY2, Term.eval_substY2] at hy1; exact hsat ⟨y1, 0, hy1⟩
        · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h4 m hgt
          rw [Term.eval_substY2, Term.eval_substY2] at hy1; exact hsat ⟨y1, 1, hy1⟩
      | .eq _ _ | .and _ _ | .ex _
      | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
      | .not (.ex (.not _)) | .not (.ex (.and _ _))
      | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
        simp [decideNotExAddBound] at h
  · trivial

def notExAddBoundDecider (k : Nat) : Decider :=
  ⟨verdictNotExAddBound k, verdictNotExAddBound_sound k⟩

/-- `decideExBivBound k` as a `Verdict` decider (`.allLe k`). -/
def verdictExBivBound (k : Nat) (φ : Formula 0) : Verdict :=
  if decideExBivBound k φ then .allLe k else .unknown

theorem verdictExBivBound_sound (k : Nat) (φ : Formula 0) :
    (verdictExBivBound k φ).Holds φ := by
  unfold verdictExBivBound
  split
  · rename_i h; exact decideExBivBound_allLe k φ h
  · trivial

def exBivBoundDecider (k : Nat) : Decider :=
  ⟨verdictExBivBound k, verdictExBivBound_sound k⟩

end RayoFOA
