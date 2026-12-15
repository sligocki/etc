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

def Term.leTerm {d : Nat} : Term d → Term d → Bool
  | .zero, _ => true
  | a, b =>
    if a == b then true
    else match a, b with
      | .succ a', .succ b' => a'.leTerm b'
      | a, .succ b' => a.leTerm b'
      | .add a1 a2, .add b1 b2 =>
        (a1.leTerm b1 && a2.leTerm b2) || (a1.leTerm b2 && a2.leTerm b1)
      | a, .add b1 b2 => a.leTerm b1 || a.leTerm b2
      | .mul a1 a2, .mul b1 b2 =>
        (a1.leTerm b1 && a2.leTerm b2) || (a1.leTerm b2 && a2.leTerm b1)
      | _, _ => false

theorem Term.leTerm_sound {d : Nat} (a b : Term d) (h : a.leTerm b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≤ b.eval env := by
  match a, b with
  | .zero, _ => simp [Term.eval]
  | .var i, .zero => simp [Term.leTerm] at h
  | .var i, .var j =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp at h
  | .var i, .succ b' =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · exact Nat.le_trans (Term.leTerm_sound (.var i) b' h env) (Nat.le_succ _)
  | .var i, .add b1 b2 =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (Term.leTerm_sound (.var i) b1 h1 env) (Nat.le_add_right _ _)
      · exact Nat.le_trans (Term.leTerm_sound (.var i) b2 h2 env) (Nat.le_add_left _ _)
  | .var i, .mul b1 b2 =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp at h
  | .succ a', .zero => simp [Term.leTerm] at h
  | .succ a', .var j => simp [Term.leTerm] at h
  | .succ a', .succ b' =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · exact Nat.succ_le_succ (Term.leTerm_sound a' b' h env)
  | .succ a', .add b1 b2 =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (Term.leTerm_sound (.succ a') b1 h1 env) (Nat.le_add_right _ _)
      · exact Nat.le_trans (Term.leTerm_sound (.succ a') b2 h2 env) (Nat.le_add_left _ _)
  | .succ a', .mul b1 b2 => simp [Term.leTerm] at h
  | .add a1 a2, .zero => simp [Term.leTerm] at h
  | .add a1 a2, .var j => simp [Term.leTerm] at h
  | .add a1 a2, .succ b' =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · exact Nat.le_trans (Term.leTerm_sound (.add a1 a2) b' h env) (Nat.le_succ _)
  | .add a1 a2, .add b1 b2 =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Nat.add_le_add (Term.leTerm_sound a1 b1 h1 env) (Term.leTerm_sound a2 b2 h2 env)
      · rw [Term.eval, Term.eval, Nat.add_comm (b1.eval env)]
        exact Nat.add_le_add (Term.leTerm_sound a1 b2 h1 env) (Term.leTerm_sound a2 b1 h2 env)
  | .add a1 a2, .mul b1 b2 => simp [Term.leTerm] at h
  | .mul a1 a2, .zero => simp [Term.leTerm] at h
  | .mul a1 a2, .var j => simp [Term.leTerm] at h
  | .mul a1 a2, .succ b' =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · exact Nat.le_trans (Term.leTerm_sound (.mul a1 a2) b' h env) (Nat.le_succ _)
  | .mul a1 a2, .add b1 b2 =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (Term.leTerm_sound (.mul a1 a2) b1 h1 env) (Nat.le_add_right _ _)
      · exact Nat.le_trans (Term.leTerm_sound (.mul a1 a2) b2 h2 env) (Nat.le_add_left _ _)
  | .mul a1 a2, .mul b1 b2 =>
    unfold Term.leTerm at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]; exact Nat.le_refl _
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Nat.mul_le_mul (Term.leTerm_sound a1 b1 h1 env) (Term.leTerm_sound a2 b2 h2 env)
      · rw [Term.eval, Term.eval, Nat.mul_comm (b1.eval env)]
        exact Nat.mul_le_mul (Term.leTerm_sound a1 b2 h1 env) (Term.leTerm_sound a2 b1 h2 env)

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

/-- Factor-gap unsat:
    - `Sv = f1 * f2` where `f1 ≥ v + 2` or `f2 ≥ v + 2` (product is `0` or `≥ v + 2`).
    - `Sv = v + f1 * f2` (or `f1 * f2 + v`) where `f1 ≥ 2` or `f2 ≥ 2` (product is `0` or `≥ 2`, never `1`). -/
def eqFactorGapAux {d : Nat} : Term d → Term d → Bool
  | .succ v, .mul f1 f2 =>
    Term.leTerm (.succ (.succ v)) f1 || Term.leTerm (.succ (.succ v)) f2
  | .succ v, .add u (.mul f1 f2) =>
    (u == v) && (Term.leTerm (.succ (.succ .zero)) f1 || Term.leTerm (.succ (.succ .zero)) f2)
  | .succ v, .add (.mul f1 f2) u =>
    (u == v) && (Term.leTerm (.succ (.succ .zero)) f1 || Term.leTerm (.succ (.succ .zero)) f2)
  | _, _ => false

theorem eqFactorGapAux_sound {d : Nat} (a b : Term d) (h : eqFactorGapAux a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  cases a with
  | succ v =>
    cases b with
    | mul f1 f2 =>
      simp only [eqFactorGapAux, Bool.or_eq_true] at h
      simp only [Term.eval]
      rcases h with h1 | h2
      · have := Term.leTerm_sound (.succ (.succ v)) f1 h1 env
        simp only [Term.eval] at this
        cases h0 : f2.eval env with
        | zero => simp
        | succ k => have : (f1.eval env) * (k + 1) ≥ f1.eval env := Nat.le_mul_of_pos_right _ (Nat.succ_pos k); omega
      · have := Term.leTerm_sound (.succ (.succ v)) f2 h2 env
        simp only [Term.eval] at this
        cases h0 : f1.eval env with
        | zero => simp
        | succ k => have : (k + 1) * (f2.eval env) ≥ f2.eval env := Nat.le_mul_of_pos_left _ (Nat.succ_pos k); omega
    | add u w =>
      cases w with
      | mul f1 f2 =>
        cases u with
        | mul g1 g2 =>
          simp only [eqFactorGapAux, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          rcases h with ⟨rfl, h1 | h2⟩
          · have := Term.leTerm_sound (.succ (.succ .zero)) f1 h1 env
            simp only [Term.eval] at this ⊢
            cases f2.eval env with
            | zero => omega
            | succ k => have : f1.eval env * (k + 1) ≥ f1.eval env := Nat.le_mul_of_pos_right _ (Nat.succ_pos k); omega
          · have := Term.leTerm_sound (.succ (.succ .zero)) f2 h2 env
            simp only [Term.eval] at this ⊢
            cases f1.eval env with
            | zero => omega
            | succ k => have : (k + 1) * f2.eval env ≥ f2.eval env := Nat.le_mul_of_pos_left _ (Nat.succ_pos k); omega
        | zero | var _ | succ _ | add _ _ =>
          simp only [eqFactorGapAux, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          rcases h with ⟨rfl, h1 | h2⟩
          · have := Term.leTerm_sound (.succ (.succ .zero)) f1 h1 env
            simp only [Term.eval] at this ⊢
            cases f2.eval env with
            | zero => omega
            | succ k => have : f1.eval env * (k + 1) ≥ f1.eval env := Nat.le_mul_of_pos_right _ (Nat.succ_pos k); omega
          · have := Term.leTerm_sound (.succ (.succ .zero)) f2 h2 env
            simp only [Term.eval] at this ⊢
            cases f1.eval env with
            | zero => omega
            | succ k => have : (k + 1) * f2.eval env ≥ f2.eval env := Nat.le_mul_of_pos_left _ (Nat.succ_pos k); omega
      | zero | var _ | succ _ | add _ _ =>
        cases u with
        | mul f1 f2 =>
          simp only [eqFactorGapAux, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          rcases h with ⟨rfl, h1 | h2⟩
          · have := Term.leTerm_sound (.succ (.succ .zero)) f1 h1 env
            simp only [Term.eval] at this ⊢
            cases f2.eval env with
            | zero => omega
            | succ k => have : f1.eval env * (k + 1) ≥ f1.eval env := Nat.le_mul_of_pos_right _ (Nat.succ_pos k); omega
          · have := Term.leTerm_sound (.succ (.succ .zero)) f2 h2 env
            simp only [Term.eval] at this ⊢
            cases f1.eval env with
            | zero => omega
            | succ k => have : (k + 1) * f2.eval env ≥ f2.eval env := Nat.le_mul_of_pos_left _ (Nat.succ_pos k); omega
        | zero | var _ | succ _ | add _ _ => simp [eqFactorGapAux] at h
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

private def allNeqUpTo (p : Poly) : Nat → Bool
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

private theorem biv_eval_all_zero (bp : BivPoly) (h : bp.all (fun p => p.all (· == 0)) = true)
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
private def noXAboveAtY (k : Nat) (P Q : Poly) (y : Nat) : Bool :=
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

private def allNoXAboveUpTo (k : Nat) (P Q : Poly) : Nat → Bool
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

/-! ## 5. Combined Diophantine Decider on `EPNF` -/

def decideDiophantine (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex false body =>
    pnfExEqUnsat body ||
    match body with
    | .qf (.eq a b) => ex1LinDivUnsatAbove k a b
    | _ => false
  | .ex true body =>
    pnfExEqUnsat body ||
    match body with
    | .qf (.eq a b) => findEx1UnsatAt k a b (min k 12)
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
            by_cases hle : m ≤ k
            · exact hle
            · exact absurd hm' (ex1LinDivUnsatAbove_sound k a b h2 m (by omega))
          | neq _ _ | and _ _ | or _ _ => simp at h2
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
            obtain ⟨c, hcle, hcu⟩ := findEx1UnsatAt_sound k a b (min k 12) h2
            have sc : Sat φ c := (φ.eval_toEPNF c).mp (by rw [he]; exact hcu)
            have ec := huniq c sc; omega
          | neq _ _ | and _ _ | or _ _ => simp at h2
        | ex _ | all _ => simp at h2

end RayoFOA

