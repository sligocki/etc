import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.Verdict

/-!
# Decider 6: Bivariate Polynomial Positivity & Product-1 Unsat (`PolyPos`)

Represents a polynomial in `(x, y)` (at quantifier depth 1) as `BivPoly := List Poly`.

1. **Positivity (`n² ≥ n`)**: If `P(x, y) - Q(x, y)` (or `Q - P`) is strictly
   positive for all `x, y : Nat` (using non-negative coefficients plus the
   natural-number inequality `n² ≥ n`, so `c1 + c2 ≥ 0` handles `n² - n`),
   then `P(x, y) ≠ Q(x, y)` for all `x, y : Nat`.
2. **Product-equals-1**: If `a = S(0)` and `b = u * v` (or vice versa) where
   `u` or `v` is always `≥ 2` or always even, then `a ≠ b` for all `x, y : Nat`.
-/

namespace RayoFOA

abbrev BivPoly := List Poly

def BivPoly.eval : BivPoly → Int → Int → Int
  | [], _, _ => 0
  | p :: ps, x, y => Poly.eval p x + y * BivPoly.eval ps x y

def BivPoly.add : BivPoly → BivPoly → BivPoly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => Poly.add a b :: BivPoly.add ps qs

def BivPoly.neg : BivPoly → BivPoly
  | [] => []
  | p :: ps => Poly.neg p :: BivPoly.neg ps

def BivPoly.sub (p q : BivPoly) : BivPoly :=
  BivPoly.add p (BivPoly.neg q)

def BivPoly.scalePoly (c : Poly) : BivPoly → BivPoly
  | [] => []
  | p :: ps => Poly.mul c p :: BivPoly.scalePoly c ps

def BivPoly.mul : BivPoly → BivPoly → BivPoly
  | [], _ => []
  | a :: ps, q => BivPoly.add (BivPoly.scalePoly a q) ([] :: BivPoly.mul ps q)

theorem BivPoly.eval_add (p q : BivPoly) (x y : Int) :
    BivPoly.eval (BivPoly.add p q) x y = BivPoly.eval p x y + BivPoly.eval q x y := by
  induction p generalizing q with
  | nil => simp [BivPoly.add, BivPoly.eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [BivPoly.add, BivPoly.eval]
    | cons b qs =>
      simp only [BivPoly.add, BivPoly.eval, Poly.eval_add, ih qs]
      rw [Int.mul_add]
      omega

theorem BivPoly.eval_neg (p : BivPoly) (x y : Int) :
    BivPoly.eval (BivPoly.neg p) x y = - BivPoly.eval p x y := by
  induction p with
  | nil => simp [BivPoly.neg, BivPoly.eval]
  | cons a ps ih =>
    simp only [BivPoly.neg, BivPoly.eval, Poly.eval_neg, ih]
    rw [Int.mul_neg]
    omega

theorem BivPoly.eval_sub (p q : BivPoly) (x y : Int) :
    BivPoly.eval (BivPoly.sub p q) x y = BivPoly.eval p x y - BivPoly.eval q x y := by
  simp only [BivPoly.sub, BivPoly.eval_add, BivPoly.eval_neg]
  omega

theorem BivPoly.eval_scalePoly (c : Poly) (p : BivPoly) (x y : Int) :
    BivPoly.eval (BivPoly.scalePoly c p) x y = Poly.eval c x * BivPoly.eval p x y := by
  induction p with
  | nil => simp [BivPoly.scalePoly, BivPoly.eval]
  | cons a ps ih =>
    simp only [BivPoly.scalePoly, BivPoly.eval, Poly.eval_mul, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm y (Poly.eval c x), Int.mul_assoc]

theorem BivPoly.eval_mul (p q : BivPoly) (x y : Int) :
    BivPoly.eval (BivPoly.mul p q) x y = BivPoly.eval p x y * BivPoly.eval q x y := by
  induction p with
  | nil => simp [BivPoly.mul, BivPoly.eval]
  | cons a ps ih =>
    simp only [BivPoly.mul, BivPoly.eval_add, BivPoly.eval_scalePoly, BivPoly.eval, ih]
    rw [Poly.eval, Int.zero_add, Int.add_mul, Int.mul_assoc]

/-- Convert a `Term 1` (variables: `0 = y`, `1 = x`) to a `BivPoly`. -/
def Term.toBivPoly : Term 1 → BivPoly
  | .zero       => []
  | .var ⟨0, _⟩ => [[], [1]]       -- y
  | .var ⟨1, _⟩ => [[0, 1]]        -- x
  | .succ t     => BivPoly.add [[1]] t.toBivPoly
  | .add a b    => BivPoly.add a.toBivPoly b.toBivPoly
  | .mul a b    => BivPoly.mul a.toBivPoly b.toBivPoly

theorem Term.eval_toBivPoly (t : Term 1) (x y : Nat) :
    BivPoly.eval t.toBivPoly (x : Int) (y : Int) = (t.eval (extendEnv y (fun _ => x)) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => simp [Term.toBivPoly, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1, _ => simp [Term.toBivPoly, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [Term.toBivPoly, BivPoly.eval_add, ih, Term.eval]
    simp [BivPoly.eval, Poly.eval]; omega
  | add a b iha ihb =>
    simp only [Term.toBivPoly, BivPoly.eval_add, iha, ihb, Term.eval]
    omega
  | mul a b iha ihb =>
    simp only [Term.toBivPoly, BivPoly.eval_mul, iha, ihb, Term.eval]
    simp [Int.natCast_mul]

/-- True iff all coefficients of `p : Poly` are `≥ 0`. -/
def Poly.allNonNeg : Poly → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && Poly.allNonNeg cs

theorem Poly.eval_nonneg_of_allNonNeg (p : Poly) (h : p.allNonNeg = true) (x : Nat) :
    0 ≤ Poly.eval p (x : Int) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons c cs ih =>
    simp only [Poly.allNonNeg, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Poly.eval]
    have hcs := ih h.2
    have hmul : 0 ≤ (x : Int) * Poly.eval cs (x : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg x) hcs
    omega

private theorem int_linear_quad_nonneg (c1 c2 : Int) (x : Nat)
    (h12 : 0 ≤ c1 + c2) (h2 : 0 ≤ c2) :
    0 ≤ (x : Int) * (c1 + (x : Int) * c2) := by
  cases x with
  | zero => simp
  | succ n =>
    have hx1 : (1 : Int) ≤ (Nat.succ n : Int) := by omega
    have hmul : c2 * 1 ≤ c2 * (Nat.succ n : Int) := Int.mul_le_mul_of_nonneg_left hx1 h2
    have hinner : 0 ≤ c1 + (Nat.succ n : Int) * c2 := by
      rw [Int.mul_comm (Nat.succ n : Int) c2]
      omega
    exact Int.mul_nonneg (Int.natCast_nonneg _) hinner

/-- Abel-summation non-negativity check for the tail `c_1, c_2, ...` of a polynomial:
    returns `some (c_1 + c_2 + ...)` iff every suffix sum `c_k + ... + c_n ≥ 0`. -/
def Poly.suffixSumsNonNeg : List Int → Option Int
  | [] => some 0
  | c :: cs =>
    match Poly.suffixSumsNonNeg cs with
    | some s => if 0 ≤ c + s then some (c + s) else none
    | none => none

private theorem Poly.eval_ge_suffixSum (cs : List Int) (s : Int)
    (h : Poly.suffixSumsNonNeg cs = some s) (x : Nat) (hx : 1 ≤ x) :
    0 ≤ s ∧ s ≤ Poly.eval cs (x : Int) := by
  induction cs generalizing s with
  | nil => simp [Poly.suffixSumsNonNeg] at h; subst h; simp [Poly.eval]
  | cons c rest ih =>
    simp only [Poly.suffixSumsNonNeg] at h
    cases hr : Poly.suffixSumsNonNeg rest with
    | none => simp [hr] at h
    | some s' =>
      simp only [hr] at h
      split at h
      · rename_i hge
        simp at h; subst h
        obtain ⟨hs'0, hs'ev⟩ := ih s' hr
        simp only [Poly.eval]
        have hmul : s' ≤ (x : Int) * Poly.eval rest (x : Int) := by
          have h1 : 1 * s' ≤ (x : Int) * s' := Int.mul_le_mul_of_nonneg_right (by omega) hs'0
          have h2 : (x : Int) * s' ≤ (x : Int) * Poly.eval rest (x : Int) :=
            Int.mul_le_mul_of_nonneg_left hs'ev (Int.natCast_nonneg x)
          omega
        exact ⟨hge, by omega⟩
      · simp at h

/-- Non-negativity over `Nat` for ANY degree via Abel summation (`x^k ≥ x` for `x ≥ 1`). -/
def Poly.allNonNegNat : Poly → Bool
  | [] => true
  | c0 :: cs => decide (0 ≤ c0) && (Poly.suffixSumsNonNeg cs).isSome

theorem Poly.eval_nonneg_of_allNonNegNat (p : Poly) (h : p.allNonNegNat = true) (x : Nat) :
    0 ≤ Poly.eval p (x : Int) := by
  cases p with
  | nil => simp [Poly.eval]
  | cons c0 cs =>
    simp only [Poly.allNonNegNat, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hsu : Poly.suffixSumsNonNeg cs with
    | none => simp [hsu] at h
    | some s =>
      simp only [Poly.eval]
      cases x with
      | zero => simp; omega
      | succ n =>
        obtain ⟨hs0, hsev⟩ := Poly.eval_ge_suffixSum cs s hsu (n + 1) (by omega)
        have hmul : 0 ≤ ((n + 1 : Nat) : Int) * Poly.eval cs ((n + 1 : Nat) : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        omega

/-- Strictly positive over `Nat` for ANY degree (`c0 > 0` and tail non-negative). -/
def Poly.isStrictlyPosNat : Poly → Bool
  | [] => false
  | c0 :: cs => decide (0 < c0) && (Poly.suffixSumsNonNeg cs).isSome

theorem Poly.eval_pos_of_isStrictlyPosNat (p : Poly) (h : p.isStrictlyPosNat = true) (x : Nat) :
    0 < Poly.eval p (x : Int) := by
  cases p with
  | nil => simp [Poly.isStrictlyPosNat] at h
  | cons c0 cs =>
    simp only [Poly.isStrictlyPosNat, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hsu : Poly.suffixSumsNonNeg cs with
    | none => simp [hsu] at h
    | some s =>
      simp only [Poly.eval]
      cases x with
      | zero => simp; omega
      | succ n =>
        obtain ⟨hs0, hsev⟩ := Poly.eval_ge_suffixSum cs s hsu (n + 1) (by omega)
        have hmul : 0 ≤ ((n + 1 : Nat) : Int) * Poly.eval cs ((n + 1 : Nat) : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
        omega

/-- True iff all `Poly` entries of `bp : BivPoly` are non-negative over `Nat`. -/
def BivPoly.allNonNegNat : BivPoly → Bool
  | [] => true
  | p :: ps => p.allNonNegNat && BivPoly.allNonNegNat ps

theorem BivPoly.eval_nonneg_of_allNonNegNat (bp : BivPoly) (h : bp.allNonNegNat = true) (x y : Nat) :
    0 ≤ BivPoly.eval bp (x : Int) (y : Int) := by
  induction bp with
  | nil => simp [BivPoly.eval]
  | cons p ps ih =>
    simp only [BivPoly.allNonNegNat, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    have hp := Poly.eval_nonneg_of_allNonNegNat p h.1 x
    have hps := ih h.2
    have hmul : 0 ≤ (y : Int) * BivPoly.eval ps (x : Int) (y : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y) hps
    omega

/-- True iff `bp(x, y) > 0` for all `x, y : Nat`, using `y² ≥ y` when `p1` has
    negative entries compensated by `p2`. -/
def BivPoly.isStrictlyPosNat : BivPoly → Bool
  | [] => false
  | [p0] => p0.isStrictlyPosNat
  | [p0, p1] => p0.isStrictlyPosNat && p1.allNonNegNat
  | p0 :: p1 :: p2 :: ps =>
    p0.isStrictlyPosNat &&
    (p1.allNonNegNat || (Poly.add p1 p2).allNonNegNat) &&
    p2.allNonNegNat && BivPoly.allNonNegNat ps

theorem BivPoly.eval_pos_of_isStrictlyPosNat (bp : BivPoly) (h : bp.isStrictlyPosNat = true)
    (x y : Nat) : 0 < BivPoly.eval bp (x : Int) (y : Int) := by
  match bp with
  | [] => simp [BivPoly.isStrictlyPosNat] at h
  | [p0] =>
    simp only [BivPoly.isStrictlyPosNat] at h
    simp only [BivPoly.eval]
    have hp0 := Poly.eval_pos_of_isStrictlyPosNat p0 h x
    omega
  | [p0, p1] =>
    simp only [BivPoly.isStrictlyPosNat, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    have hp0 := Poly.eval_pos_of_isStrictlyPosNat p0 h.1 x
    have hp1 := Poly.eval_nonneg_of_allNonNegNat p1 h.2 x
    have hm : 0 ≤ (y : Int) * (Poly.eval p1 (x : Int) + (y : Int) * 0) :=
      Int.mul_nonneg (Int.natCast_nonneg y) (by omega)
    omega
  | p0 :: p1 :: p2 :: ps =>
    simp only [BivPoly.isStrictlyPosNat, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨⟨⟨hp0, hp1⟩, hp2⟩, hps⟩
    simp only [BivPoly.eval]
    have hv0 := Poly.eval_pos_of_isStrictlyPosNat p0 hp0 x
    have hv2 := Poly.eval_nonneg_of_allNonNegNat p2 hp2 x
    have hvs := BivPoly.eval_nonneg_of_allNonNegNat ps hps x y
    have hm3 : 0 ≤ (y : Int) * BivPoly.eval ps (x : Int) (y : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y) hvs
    have hm2 : 0 ≤ (y : Int) * ((y : Int) * BivPoly.eval ps (x : Int) (y : Int)) :=
      Int.mul_nonneg (Int.natCast_nonneg y) hm3
    have hm4 : 0 ≤ (y : Int) * ((y : Int) * ((y : Int) * BivPoly.eval ps (x : Int) (y : Int))) :=
      Int.mul_nonneg (Int.natCast_nonneg y) hm2
    have hquad : 0 ≤ (y : Int) * (Poly.eval p1 (x : Int) + (y : Int) * Poly.eval p2 (x : Int)) := by
      rcases hp1 with h1 | h12
      · have hv1 := Poly.eval_nonneg_of_allNonNegNat p1 h1 x
        exact Int.mul_nonneg (Int.natCast_nonneg y)
          (by have := Int.mul_nonneg (Int.natCast_nonneg y) hv2; omega)
      · have hv12 := Poly.eval_nonneg_of_allNonNegNat (Poly.add p1 p2) h12 x
        rw [Poly.eval_add] at hv12
        exact int_linear_quad_nonneg (Poly.eval p1 (x : Int)) (Poly.eval p2 (x : Int)) y hv12 hv2
    have hrew : (y : Int) * (Poly.eval p1 (x : Int) + (y : Int) * (Poly.eval p2 (x : Int) +
        (y : Int) * BivPoly.eval ps (x : Int) (y : Int))) =
        (y : Int) * (Poly.eval p1 (x : Int) + (y : Int) * Poly.eval p2 (x : Int)) +
        (y : Int) * ((y : Int) * ((y : Int) * BivPoly.eval ps (x : Int) (y : Int))) := by
      rw [Int.mul_add (y : Int) (Poly.eval p2 (x : Int)),
          Int.mul_add (y : Int) (Poly.eval p1 (x : Int)),
          Int.mul_add (y : Int) (Poly.eval p1 (x : Int)),
          Int.mul_add (y : Int) ((y : Int) * Poly.eval p2 (x : Int))]
      omega
    rw [hrew]; omega

/-! ## Product-equals-1 unsat check (`1 = u * v` where `u` or `v` is `≥ 2` or even) -/

def Term.isGeTwo {d : Nat} : Term d → Bool
  | .succ (.succ _) => true
  | .succ t =>
    match t with
    | .add a b => a.isGeTwo || b.isGeTwo
    | _ => false
  | .add a b => a.isGeTwo || b.isGeTwo
  | _ => false

theorem Term.eval_ge_two {d : Nat} (t : Term d) (h : t.isGeTwo = true) (env : Fin (d + 1) → Nat) :
    2 ≤ t.eval env := by
  induction t with
  | zero | var _ | mul _ _ => simp [Term.isGeTwo] at h
  | succ s ih =>
    cases s with
    | succ s' => simp [Term.eval]
    | add a b =>
      simp only [Term.isGeTwo, Bool.or_eq_true] at h
      have hge : 2 ≤ (Term.add a b).eval env := by
        have h' : (Term.add a b).isGeTwo = true := by simp [Term.isGeTwo, h]
        exact ih h'
      simp only [Term.eval] at hge ⊢; omega
    | zero | var _ | mul _ _ => simp [Term.isGeTwo] at h
  | add a b iha ihb =>
    simp only [Term.isGeTwo, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega

def Term.isAlwaysEven {d : Nat} : Term d → Bool
  | .zero => true
  | .add a b => (a == b) || (a.isAlwaysEven && b.isAlwaysEven)
  | .mul a b => a.isAlwaysEven || b.isAlwaysEven
  | _ => false

theorem Term.eval_even {d : Nat} (t : Term d) (h : t.isAlwaysEven = true) (env : Fin (d + 1) → Nat) :
    t.eval env % 2 = 0 := by
  induction t with
  | zero => rfl
  | var _ | succ _ => simp [Term.isAlwaysEven] at h
  | add a b iha ihb =>
    simp only [Term.isAlwaysEven, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Term.eval]
    rcases h with rfl | ⟨ha, hb⟩
    · omega
    · have ea := iha ha; have eb := ihb hb; omega
  | mul a b iha ihb =>
    simp only [Term.isAlwaysEven, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have ea := iha ha; rw [Nat.mul_mod, ea]; simp
    · have eb := ihb hb; rw [Nat.mul_mod, eb]; simp

/-- True if `t` cannot equal `1` (recursing into nested products). -/
def Term.hasNonOneFactor {d : Nat} : Term d → Bool
  | .mul a b => a.hasNonOneFactor || b.hasNonOneFactor
  | t => t.isGeTwo || t.isAlwaysEven

private theorem Term.eval_ne_one_of_hasNonOneFactor {d : Nat} (t : Term d)
    (h : t.hasNonOneFactor = true) (env : Fin (d + 1) → Nat) : t.eval env ≠ 1 := by
  induction t with
  | mul a b iha ihb =>
    simp only [Term.hasNonOneFactor, Bool.or_eq_true] at h
    intro heq
    have ha1 : a.eval env = 1 := Nat.eq_one_of_mul_eq_one_right heq
    have hb1 : b.eval env = 1 := Nat.eq_one_of_mul_eq_one_left heq
    rcases h with ha | hb
    · exact iha ha ha1
    · exact ihb hb hb1
  | zero | var _ | succ _ | add _ _ =>
    simp only [Term.hasNonOneFactor, Bool.or_eq_true] at h
    intro heq
    rcases h with hge | hev
    · have := Term.eval_ge_two _ hge env; omega
    · have := Term.eval_even _ hev env; omega

private def mulNeOne {d : Nat} (u v : Term d) : Bool :=
  u.hasNonOneFactor || v.hasNonOneFactor

private theorem mulNeOne_sound {d : Nat} (u v : Term d) (h : mulNeOne u v = true)
    (env : Fin (d + 1) → Nat) : u.eval env * v.eval env ≠ 1 := by
  simp only [mulNeOne, Bool.or_eq_true] at h
  intro heq
  have hu1 : u.eval env = 1 := Nat.eq_one_of_mul_eq_one_right heq
  have hv1 : v.eval env = 1 := Nat.eq_one_of_mul_eq_one_left heq
  rcases h with h1 | h2
  · exact Term.eval_ne_one_of_hasNonOneFactor u h1 env hu1
  · exact Term.eval_ne_one_of_hasNonOneFactor v h2 env hv1

def eqProdOneUnsat {d : Nat} : Term d → Term d → Bool
  | .succ .zero, .mul u v => mulNeOne u v
  | .mul u v, .succ .zero => mulNeOne u v
  | _, _ => false

theorem eqProdOneUnsat_sound {d : Nat} (a b : Term d) (h : eqProdOneUnsat a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  match a, b with
  | .succ .zero, .mul u v =>
    simp only [Term.eval]
    intro heq
    exact mulNeOne_sound u v h env heq.symm
  | .mul u v, .succ .zero =>
    simp only [Term.eval]
    exact mulNeOne_sound u v h env
  | .zero, _ | .var _, _ | .add _ _, _
  | .succ .zero, .zero | .succ .zero, .var _ | .succ .zero, .succ _ | .succ .zero, .add _ _
  | .succ (.var _), _ | .succ (.succ _), _ | .succ (.add _ _), _ | .succ (.mul _ _), _
  | .mul _ _, .zero | .mul _ _, .var _ | .mul _ _, .add _ _ | .mul _ _, .mul _ _
  | .mul _ _, .succ (.var _) | .mul _ _, .succ (.succ _)
  | .mul _ _, .succ (.add _ _) | .mul _ _, .succ (.mul _ _) =>
    simp [eqProdOneUnsat] at h

/-! ## Parity unsat check (`bp(x, y)` is always odd, using `n² ≡ n (mod 2)`) -/

private theorem int_mul_even_right (x e : Int) (he : e % 2 = 0) : (x * e) % 2 = 0 := by
  rw [Int.mul_emod, he]; simp

private theorem int_mul_self_mod2 (x : Int) : (x * x) % 2 = x % 2 := by
  have h := Int.emod_nonneg x (by omega : (2 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by omega : (0 : Int) < 2)
  rw [Int.mul_emod]
  have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

def Poly.sumInt : Poly → Int
  | [] => 0
  | c :: cs => c + Poly.sumInt cs

private theorem Poly.eval_mod2_eq_sum (p : Poly) (x : Int) :
    (x * Poly.eval p x) % 2 = (x * Poly.sumInt p) % 2 := by
  induction p with
  | nil => simp [Poly.eval, Poly.sumInt]
  | cons c cs ih =>
    simp only [Poly.eval, Poly.sumInt]
    rw [Int.mul_add, Int.mul_add, Int.add_emod, Int.add_emod]
    have hassoc : (x * (x * Poly.eval cs x)) % 2 = (x * Poly.eval cs x) % 2 := by
      rw [← Int.mul_assoc, Int.mul_emod, int_mul_self_mod2, ← Int.mul_emod]
    rw [hassoc, ih]; omega

def Poly.allEven : Poly → Bool
  | [] => true
  | c :: cs => (c % 2 == 0) && (Poly.sumInt cs % 2 == 0)

theorem Poly.eval_even_of_allEven (p : Poly) (h : p.allEven = true) (x : Int) :
    Poly.eval p x % 2 = 0 := by
  cases p with
  | nil => rfl
  | cons c cs =>
    simp only [Poly.allEven, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Poly.eval]
    rw [Int.add_emod, Poly.eval_mod2_eq_sum]
    have hmul := int_mul_even_right x (Poly.sumInt cs) h.2
    omega

def Poly.isAlwaysOdd : Poly → Bool
  | [] => false
  | c :: cs => (c % 2 != 0) && (Poly.sumInt cs % 2 == 0)

theorem Poly.eval_odd_of_isAlwaysOdd (p : Poly) (h : p.isAlwaysOdd = true) (x : Int) :
    Poly.eval p x % 2 ≠ 0 := by
  cases p with
  | nil => simp [Poly.isAlwaysOdd] at h
  | cons c cs =>
    simp only [Poly.isAlwaysOdd, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    simp only [Poly.eval]
    rw [Int.add_emod, Poly.eval_mod2_eq_sum]
    have hmul := int_mul_even_right x (Poly.sumInt cs) h.2
    omega

def BivPoly.sumPoly : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.add p (BivPoly.sumPoly ps)

private theorem BivPoly.eval_mod2_eq_sum (bp : BivPoly) (x y : Int) :
    (y * BivPoly.eval bp x y) % 2 = (y * Poly.eval (BivPoly.sumPoly bp) x) % 2 := by
  induction bp with
  | nil => simp [BivPoly.eval, BivPoly.sumPoly, Poly.eval]
  | cons p ps ih =>
    simp only [BivPoly.eval, BivPoly.sumPoly, Poly.eval_add]
    rw [Int.mul_add, Int.mul_add, Int.add_emod, Int.add_emod]
    have hassoc : (y * (y * BivPoly.eval ps x y)) % 2 = (y * BivPoly.eval ps x y) % 2 := by
      rw [← Int.mul_assoc, Int.mul_emod, int_mul_self_mod2, ← Int.mul_emod]
    rw [hassoc, ih]; omega

def BivPoly.allEven : BivPoly → Bool
  | [] => true
  | p :: ps => p.allEven && (BivPoly.sumPoly ps).allEven

theorem BivPoly.eval_even_of_allEven (bp : BivPoly) (h : bp.allEven = true) (x y : Int) :
    BivPoly.eval bp x y % 2 = 0 := by
  cases bp with
  | nil => rfl
  | cons p ps =>
    simp only [BivPoly.allEven, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    rw [Int.add_emod, BivPoly.eval_mod2_eq_sum]
    have hp := Poly.eval_even_of_allEven p h.1 x
    have hmul := int_mul_even_right y _ (Poly.eval_even_of_allEven _ h.2 x)
    omega

def BivPoly.isAlwaysOdd : BivPoly → Bool
  | [] => false
  | p :: ps => p.isAlwaysOdd && (BivPoly.sumPoly ps).allEven

theorem BivPoly.eval_odd_of_isAlwaysOdd (bp : BivPoly) (h : bp.isAlwaysOdd = true) (x y : Int) :
    BivPoly.eval bp x y % 2 ≠ 0 := by
  cases bp with
  | nil => simp [BivPoly.isAlwaysOdd] at h
  | cons p ps =>
    simp only [BivPoly.isAlwaysOdd, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    rw [Int.add_emod, BivPoly.eval_mod2_eq_sum]
    have hp := Poly.eval_odd_of_isAlwaysOdd p h.1 x
    have hmul := int_mul_even_right y _ (Poly.eval_even_of_allEven _ h.2 x)
    omega

/-- Shift a `BivPoly` by `y ↦ y + 1`: `eval (shiftY bp) x y = eval bp x (y + 1)`. -/
def BivPoly.shiftY : BivPoly → BivPoly
  | [] => []
  | p :: ps => BivPoly.add [p] (BivPoly.mul [[1], [1]] (BivPoly.shiftY ps))

theorem BivPoly.eval_shiftY (bp : BivPoly) (x y : Int) :
    BivPoly.eval bp.shiftY x y = BivPoly.eval bp x (y + 1) := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.shiftY, BivPoly.eval_add, BivPoly.eval_mul, BivPoly.eval, ih]
    simp [Poly.eval]
    rw [Int.add_comm 1 y]

/-- Check if a single `BivPoly` difference `d1 = pa - pb` and `d2 = pb - pa`
    never vanish for any `x, y : Nat`. -/
private def bivDiffUnsat (d1 d2 : BivPoly) : Bool :=
  d1.isAlwaysOdd || d1.isStrictlyPosNat || d2.isStrictlyPosNat

private theorem bivDiffUnsat_sound (d1 d2 : BivPoly) (h : bivDiffUnsat d1 d2 = true)
    (x y : Nat) (hneg : BivPoly.eval d2 (x : Int) (y : Int) = - BivPoly.eval d1 (x : Int) (y : Int)) :
    BivPoly.eval d1 (x : Int) (y : Int) ≠ 0 := by
  simp only [bivDiffUnsat, Bool.or_eq_true] at h
  rcases h with (hodd | h1) | h2
  · intro heq
    have hne := BivPoly.eval_odd_of_isAlwaysOdd d1 hodd (x : Int) (y : Int)
    rw [heq] at hne; omega
  · intro heq
    have hpos := BivPoly.eval_pos_of_isStrictlyPosNat d1 h1 x y
    omega
  · intro heq
    have hpos := BivPoly.eval_pos_of_isStrictlyPosNat d2 h2 x y
    omega

/-- Check if `d1(x, 0) ≠ 0` for all `x : Nat`. -/
private def bivAtZeroUnsat (d1 d2 : BivPoly) : Bool :=
  match d1, d2 with
  | p1 :: _, p2 :: _ => p1.isAlwaysOdd || p1.isStrictlyPosNat || p2.isStrictlyPosNat
  | p1 :: _, [] => p1.isAlwaysOdd || p1.isStrictlyPosNat
  | [], p2 :: _ => p2.isStrictlyPosNat
  | [], [] => false

private theorem bivAtZeroUnsat_sound (d1 d2 : BivPoly) (h : bivAtZeroUnsat d1 d2 = true)
    (x : Nat) (hneg : BivPoly.eval d2 (x : Int) 0 = - BivPoly.eval d1 (x : Int) 0) :
    BivPoly.eval d1 (x : Int) 0 ≠ 0 := by
  cases d1 with
  | nil =>
    cases d2 with
    | nil => simp [bivAtZeroUnsat] at h
    | cons p2 ps2 =>
      simp only [bivAtZeroUnsat] at h
      have hpos := Poly.eval_pos_of_isStrictlyPosNat p2 h x
      simp only [BivPoly.eval, Int.zero_mul, Int.add_zero] at hneg ⊢
      omega
  | cons p1 ps1 =>
    cases d2 with
    | nil =>
      simp only [bivAtZeroUnsat, Bool.or_eq_true] at h
      simp only [BivPoly.eval, Int.zero_mul, Int.add_zero]
      rcases h with hodd | hpos
      · intro heq; have := Poly.eval_odd_of_isAlwaysOdd p1 hodd (x : Int); rw [heq] at this; omega
      · have := Poly.eval_pos_of_isStrictlyPosNat p1 hpos x; omega
    | cons p2 ps2 =>
      simp only [bivAtZeroUnsat, Bool.or_eq_true] at h
      simp only [BivPoly.eval, Int.zero_mul, Int.add_zero] at hneg ⊢
      rcases h with (hodd | h1) | h2
      · intro heq; have := Poly.eval_odd_of_isAlwaysOdd p1 hodd (x : Int); rw [heq] at this; omega
      · have := Poly.eval_pos_of_isStrictlyPosNat p1 h1 x; omega
      · have := Poly.eval_pos_of_isStrictlyPosNat p2 h2 x; omega

/-- Shift a `Poly` by `x ↦ x + 1`: `eval (shiftX p) x = eval p (x + 1)`. -/
def Poly.shiftX : Poly → Poly
  | [] => []
  | c :: cs => Poly.add [c] (Poly.mul [1, 1] (Poly.shiftX cs))

theorem Poly.eval_shiftX (p : Poly) (x : Int) :
    Poly.eval p.shiftX x = Poly.eval p (x + 1) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly.shiftX, Poly.eval_add, Poly.eval_mul, Poly.eval, ih]
    simp [Int.add_comm 1 x]

/-- Shift a `BivPoly` by `x ↦ x + 1`: `eval (shiftX bp) x y = eval bp (x + 1) y`. -/
def BivPoly.shiftX : BivPoly → BivPoly
  | [] => []
  | p :: ps => p.shiftX :: BivPoly.shiftX ps

theorem BivPoly.eval_shiftX (bp : BivPoly) (x y : Int) :
    BivPoly.eval bp.shiftX x y = BivPoly.eval bp (x + 1) y := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.shiftX, BivPoly.eval, Poly.eval_shiftX, ih]

/-- Evaluate a `BivPoly` at `x = 0`, yielding a univariate `Poly` in `y`. -/
def BivPoly.atXZero : BivPoly → Poly
  | [] => []
  | p :: ps => (match p with | [] => 0 | c :: _ => c) :: BivPoly.atXZero ps

theorem BivPoly.eval_atXZero (bp : BivPoly) (y : Int) :
    Poly.eval bp.atXZero y = BivPoly.eval bp 0 y := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | nil => simp [BivPoly.atXZero, Poly.eval, BivPoly.eval, ih]
    | cons c cs => simp [BivPoly.atXZero, Poly.eval, BivPoly.eval, ih]

private def bivAtXZeroUnsat (d1 d2 : BivPoly) : Bool :=
  let q1 := d1.atXZero
  let q2 := d2.atXZero
  q1.isAlwaysOdd || q1.isStrictlyPosNat || q2.isStrictlyPosNat

private theorem bivAtXZeroUnsat_sound (d1 d2 : BivPoly) (h : bivAtXZeroUnsat d1 d2 = true)
    (y : Nat) (hneg : BivPoly.eval d2 0 (y : Int) = - BivPoly.eval d1 0 (y : Int)) :
    BivPoly.eval d1 0 (y : Int) ≠ 0 := by
  simp only [bivAtXZeroUnsat, Bool.or_eq_true] at h
  rcases h with (hodd | h1) | h2
  · intro heq
    have := Poly.eval_odd_of_isAlwaysOdd d1.atXZero hodd (y : Int)
    rw [BivPoly.eval_atXZero, heq] at this; omega
  · have := Poly.eval_pos_of_isStrictlyPosNat d1.atXZero h1 y
    rw [BivPoly.eval_atXZero] at this; omega
  · have := Poly.eval_pos_of_isStrictlyPosNat d2.atXZero h2 y
    rw [BivPoly.eval_atXZero] at this; omega

/-- Check if an equation `a = b` at depth 1 is unsatisfiable for all `x, y : Nat`. -/
def eqBivUnsat (a b : Term 1) : Bool :=
  eqProdOneUnsat a b ||
  let pa := a.toBivPoly
  let pb := b.toBivPoly
  let d1 := BivPoly.sub pa pb
  let d2 := BivPoly.sub pb pa
  bivDiffUnsat d1 d2 ||
  (bivAtZeroUnsat d1 d2 && bivDiffUnsat d1.shiftY d2.shiftY) ||
  (bivAtXZeroUnsat d1 d2 && bivDiffUnsat d1.shiftX d2.shiftX) ||
  (bivAtXZeroUnsat d1 d2 && bivAtZeroUnsat d1 d2 && bivDiffUnsat d1.shiftX.shiftY d2.shiftX.shiftY)

theorem eqBivUnsat_sound (a b : Term 1) (h : eqBivUnsat a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [eqBivUnsat, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hprod | (((hdiff | ⟨h0, hshift⟩) | ⟨hx0, hxshift⟩) | ⟨⟨hx0, hy0⟩, hxyshift⟩)
  · exact eqProdOneUnsat_sound a b hprod (extendEnv y (fun _ => x))
  · intro heq
    have hne := bivDiffUnsat_sound _ _ hdiff x y (by simp [BivPoly.eval_sub]; omega)
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
    omega
  · intro heq
    cases y with
    | zero =>
      have hne := bivAtZeroUnsat_sound _ _ h0 x (by simp [BivPoly.eval_sub]; omega)
      rw [BivPoly.eval_sub] at hne
      have ha := Term.eval_toBivPoly a x 0
      have hb := Term.eval_toBivPoly b x 0
      simp only [Int.ofNat_zero] at ha hb
      rw [ha, hb, heq] at hne
      omega
    | succ y' =>
      have hne := bivDiffUnsat_sound _ _ hshift x y'
        (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; simp [BivPoly.eval_sub]; omega)
      rw [BivPoly.eval_shiftY, BivPoly.eval_sub] at hne
      have hcast : ((y' : Int) + 1) = ((y' + 1 : Nat) : Int) := by omega
      rw [hcast, Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
      omega
  · intro heq
    cases x with
    | zero =>
      have hne := bivAtXZeroUnsat_sound _ _ hx0 y (by simp [BivPoly.eval_sub]; omega)
      rw [BivPoly.eval_sub] at hne
      have ha := Term.eval_toBivPoly a 0 y
      have hb := Term.eval_toBivPoly b 0 y
      simp only [Int.ofNat_zero] at ha hb
      rw [ha, hb, heq] at hne
      omega
    | succ x' =>
      have hne := bivDiffUnsat_sound _ _ hxshift x' y
        (by rw [BivPoly.eval_shiftX, BivPoly.eval_shiftX]; simp [BivPoly.eval_sub]; omega)
      rw [BivPoly.eval_shiftX, BivPoly.eval_sub] at hne
      have hcast : ((x' : Int) + 1) = ((x' + 1 : Nat) : Int) := by omega
      rw [hcast, Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
      omega
  · intro heq
    cases x with
    | zero =>
      have hne := bivAtXZeroUnsat_sound _ _ hx0 y (by simp [BivPoly.eval_sub]; omega)
      rw [BivPoly.eval_sub] at hne
      have ha := Term.eval_toBivPoly a 0 y
      have hb := Term.eval_toBivPoly b 0 y
      simp only [Int.ofNat_zero] at ha hb
      rw [ha, hb, heq] at hne
      omega
    | succ x' =>
      cases y with
      | zero =>
        have hne := bivAtZeroUnsat_sound _ _ hy0 (x' + 1) (by simp [BivPoly.eval_sub]; omega)
        rw [BivPoly.eval_sub] at hne
        have ha := Term.eval_toBivPoly a (x' + 1) 0
        have hb := Term.eval_toBivPoly b (x' + 1) 0
        simp only [Int.ofNat_zero] at ha hb
        rw [ha, hb, heq] at hne
        omega
      | succ y' =>
        have hne := bivDiffUnsat_sound _ _ hxyshift x' y'
          (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY, BivPoly.eval_shiftX, BivPoly.eval_shiftX]
              simp [BivPoly.eval_sub]; omega)
        rw [BivPoly.eval_shiftY, BivPoly.eval_shiftX, BivPoly.eval_sub] at hne
        have hcx : ((x' : Int) + 1) = ((x' + 1 : Nat) : Int) := by omega
        have hcy : ((y' : Int) + 1) = ((y' + 1 : Nat) : Int) := by omega
        rw [hcx, hcy, Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
        omega

/-! ## Arbitrary-depth syntactic positivity (`a < b` for all `env`) -/

def Term.isAlwaysPos {d : Nat} : Term d → Bool
  | .succ _ => true
  | .add a b => a.isAlwaysPos || b.isAlwaysPos
  | .mul a b => a.isAlwaysPos && b.isAlwaysPos
  | _ => false

theorem Term.eval_pos_of_isAlwaysPos {d : Nat} (t : Term d) (h : t.isAlwaysPos = true)
    (env : Fin (d + 1) → Nat) : 0 < t.eval env := by
  induction t with
  | zero | var _ => simp [Term.isAlwaysPos] at h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [Term.isAlwaysPos, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [Term.isAlwaysPos, Bool.and_eq_true] at h
    simp only [Term.eval]
    exact Nat.mul_pos (iha h.1) (ihb h.2)

/-- True if `b.eval env ≤ a.eval env` for all `env`. -/
def Term.geTerm {d : Nat} (a b : Term d) : Bool :=
  if a == b || b == .zero then true
  else match a with
  | .succ a' => a'.geTerm b
  | .add u v => u.geTerm b || v.geTerm b
  | .mul u v => (u.geTerm b && v.isAlwaysPos) || (v.geTerm b && u.isAlwaysPos)
  | _ => false

theorem Term.eval_geTerm {d : Nat} (a b : Term d) (h : a.geTerm b = true)
    (env : Fin (d + 1) → Nat) : b.eval env ≤ a.eval env := by
  induction a with
  | zero | var _ =>
    unfold Term.geTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp at h
  | succ a' ih =>
    unfold Term.geTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · have := ih h; simp [Term.eval]; omega
  | add u v ihu ihv =>
    unfold Term.geTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp only [Bool.or_eq_true] at h
      simp only [Term.eval]
      rcases h with hu | hv
      · have := ihu hu; omega
      · have := ihv hv; omega
  | mul u v ihu ihv =>
    unfold Term.geTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have h1 := ihu hu
        have h2 := Term.eval_pos_of_isAlwaysPos v hv env
        have h3 : u.eval env * 1 ≤ u.eval env * v.eval env := Nat.mul_le_mul_left _ h2
        omega
      · have h1 := ihv hv
        have h2 := Term.eval_pos_of_isAlwaysPos u hu env
        have h3 : 1 * v.eval env ≤ u.eval env * v.eval env := Nat.mul_le_mul_right _ h2
        omega

/-- True if `b.eval env < a.eval env` for all `env`. -/
def Term.gtTerm {d : Nat} (a b : Term d) : Bool :=
  if b == .zero && a.isAlwaysPos then true
  else match a with
  | .succ a' => a'.geTerm b
  | .add u v => (u.geTerm b && v.isAlwaysPos) || (v.geTerm b && u.isAlwaysPos) ||
                u.gtTerm b || v.gtTerm b
  | .mul u v => (u.gtTerm b && v.isAlwaysPos) || (v.gtTerm b && u.isAlwaysPos)
  | _ => false

theorem Term.eval_gtTerm {d : Nat} (a b : Term d) (h : a.gtTerm b = true)
    (env : Fin (d + 1) → Nat) : b.eval env < a.eval env := by
  induction a with
  | zero | var _ =>
    unfold Term.gtTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hcond.2 env
    · simp at h
  | succ a' =>
    unfold Term.gtTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.1]; simp [Term.eval]
    · have := Term.eval_geTerm a' b h env; simp [Term.eval]; omega
  | add u v ihu ihv =>
    unfold Term.gtTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hcond.2 env
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ((⟨hu, hv⟩ | ⟨hv, hu⟩) | hu) | hv
      · have := Term.eval_geTerm u b hu env; have := Term.eval_pos_of_isAlwaysPos v hv env; omega
      · have := Term.eval_geTerm v b hv env; have := Term.eval_pos_of_isAlwaysPos u hu env; omega
      · have := ihu hu; omega
      · have := ihv hv; omega
  | mul u v ihu ihv =>
    unfold Term.gtTerm at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hcond.2 env
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have h1 := ihu hu
        have h2 := Term.eval_pos_of_isAlwaysPos v hv env
        have h3 : u.eval env * 1 ≤ u.eval env * v.eval env := Nat.mul_le_mul_left _ h2
        omega
      · have h1 := ihv hv
        have h2 := Term.eval_pos_of_isAlwaysPos u hu env
        have h3 : 1 * v.eval env ≤ u.eval env * v.eval env := Nat.mul_le_mul_right _ h2
        omega

def eqSyntacticUnsat {d : Nat} (a b : Term d) : Bool :=
  a.gtTerm b || b.gtTerm a || eqProdOneUnsat a b

theorem eqSyntacticUnsat_sound {d : Nat} (a b : Term d) (h : eqSyntacticUnsat a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  simp only [eqSyntacticUnsat, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · have := Term.eval_gtTerm a b h1 env; omega
  · have := Term.eval_gtTerm b a h2 env; omega
  · exact eqProdOneUnsat_sound a b h3 env

/-- Decider 6: proves `∀ m, ¬ Sat φ m` when `φ` is `∃y. a = b`, `∃y1. ∃y2. a = b`,
    or `∃y. (a = b ∧ ...)` and the equation is unsatisfiable. -/
def decidePolyPos : Formula 0 → Bool
  | .ex (.eq a b) => eqBivUnsat a b
  | .ex (.ex (.eq a b)) => eqSyntacticUnsat a b
  | .ex (.ex (.and (.eq a b) (.eq c d))) => eqSyntacticUnsat a b || eqSyntacticUnsat c d
  | .ex (.and (.eq a b) (.eq c d)) => eqBivUnsat a b || eqBivUnsat c d
  | .ex (.and (.eq a b) _) => eqBivUnsat a b
  | .ex (.and _ (.eq c d)) => eqBivUnsat c d
  | _ => false

theorem decidePolyPos_unsat (φ : Formula 0) (h : decidePolyPos φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.eq a b) =>
    intro m ⟨y, hy⟩
    exact eqBivUnsat_sound a b h m y hy
  | .ex (.ex (.eq a b)) =>
    intro m ⟨y1, y2, hy⟩
    exact eqSyntacticUnsat_sound a b h (extendEnv y2 (extendEnv y1 (fun _ => m))) hy
  | .ex (.ex (.and (.eq a b) (.eq c d))) =>
    simp only [decidePolyPos, Bool.or_eq_true] at h
    intro m ⟨y1, y2, hy1, hy2⟩
    rcases h with h1 | h2
    · exact eqSyntacticUnsat_sound a b h1 (extendEnv y2 (extendEnv y1 (fun _ => m))) hy1
    · exact eqSyntacticUnsat_sound c d h2 (extendEnv y2 (extendEnv y1 (fun _ => m))) hy2
  | .ex (.and (.eq a b) (.eq c d)) =>
    simp only [decidePolyPos, Bool.or_eq_true] at h
    intro m ⟨y, hy1, hy2⟩
    rcases h with h1 | h2
    · exact eqBivUnsat_sound a b h1 m y hy1
    · exact eqBivUnsat_sound c d h2 m y hy2
  | .ex (.and (.eq a b) (.not _)) | .ex (.and (.eq a b) (.and _ _)) | .ex (.and (.eq a b) (.ex _)) =>
    intro m ⟨y, hy1, _⟩
    exact eqBivUnsat_sound a b h m y hy1
  | .ex (.and (.not _) (.eq c d)) | .ex (.and (.and _ _) (.eq c d)) | .ex (.and (.ex _) (.eq c d)) =>
    intro m ⟨y, _, hy2⟩
    exact eqBivUnsat_sound c d h m y hy2
  | .ex (.not _) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.and (.not _) (.not _)) | .ex (.and (.not _) (.and _ _)) | .ex (.and (.not _) (.ex _))
  | .ex (.and (.and _ _) (.not _)) | .ex (.and (.and _ _) (.and _ _)) | .ex (.and (.and _ _) (.ex _))
  | .ex (.and (.ex _) (.not _)) | .ex (.and (.ex _) (.and _ _)) | .ex (.and (.ex _) (.ex _))
  | .eq _ _ | .not _ | .and _ _ =>
    simp [decidePolyPos] at h

theorem decidePolyPos_sound (φ : Formula 0) (h : decidePolyPos φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m :=
  fun m hm => decidePolyPos_unsat φ h m hm.1

/-- Bonus decider: if `φ = ∃y. S(0) = u * v` (or `u * v = S(0)`) and `x` is a
    direct factor (`u = x` or `v = x`), then any solution `m` must equal `1 ≤ k`. -/
def decideProdOneXLe (k : Nat) : Formula 0 → Bool
  | .ex (.eq (.succ .zero) (.mul u v)) => decide (1 ≤ k) && (u == .var 1 || v == .var 1)
  | .ex (.eq (.mul u v) (.succ .zero)) => decide (1 ≤ k) && (u == .var 1 || v == .var 1)
  | _ => false

theorem decideProdOneXLe_sound (k : Nat) (φ : Formula 0) (h : decideProdOneXLe k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .ex (.eq (.succ .zero) (.mul u v)) =>
    simp only [decideProdOneXLe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro m ⟨⟨y, hy⟩, _⟩
    simp only [Formula.eval, Term.eval] at hy
    rcases h.2 with rfl | rfl
    · have := Nat.eq_one_of_mul_eq_one_right hy.symm
      simp [Term.eval, extendEnv] at this; omega
    · have := Nat.eq_one_of_mul_eq_one_left hy.symm
      simp [Term.eval, extendEnv] at this; omega
  | .ex (.eq (.mul u v) (.succ .zero)) =>
    simp only [decideProdOneXLe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro m ⟨⟨y, hy⟩, _⟩
    simp only [Formula.eval, Term.eval] at hy
    rcases h.2 with rfl | rfl
    · have := Nat.eq_one_of_mul_eq_one_right hy
      simp [Term.eval, extendEnv] at this; omega
    · have := Nat.eq_one_of_mul_eq_one_left hy
      simp [Term.eval, extendEnv] at this; omega
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.eq .zero _) | .ex (.eq (.var _) _) | .ex (.eq (.add _ _) _)
  | .ex (.eq (.succ .zero) .zero) | .ex (.eq (.succ .zero) (.var _))
  | .ex (.eq (.succ .zero) (.succ _)) | .ex (.eq (.succ .zero) (.add _ _))
  | .ex (.eq (.succ (.var _)) _) | .ex (.eq (.succ (.succ _)) _)
  | .ex (.eq (.succ (.add _ _)) _) | .ex (.eq (.succ (.mul _ _)) _)
  | .ex (.eq (.mul _ _) .zero) | .ex (.eq (.mul _ _) (.var _))
  | .ex (.eq (.mul _ _) (.add _ _)) | .ex (.eq (.mul _ _) (.mul _ _))
  | .ex (.eq (.mul _ _) (.succ (.var _))) | .ex (.eq (.mul _ _) (.succ (.succ _)))
  | .ex (.eq (.mul _ _) (.succ (.add _ _))) | .ex (.eq (.mul _ _) (.succ (.mul _ _))) =>
    simp [decideProdOneXLe] at h

/-- Numeral term `S^c(0)` at arbitrary depth `d`. -/
def Term.numeralAt (d : Nat) : Nat → Term d
  | 0 => .zero
  | c + 1 => .succ (Term.numeralAt d c)

theorem Term.eval_numeralAt (d c : Nat) (env : Fin (d + 1) → Nat) :
    (Term.numeralAt d c).eval env = c := by
  induction c with
  | zero => rfl
  | succ n ih => simp [Term.numeralAt, Term.eval, ih]

/-- Specialize the free variable `x` (`var 2`) in `Term 2` to constant `c : Nat`,
    producing a `Term 1` in `(y2, y1)`. -/
def Term.substX2 (c : Nat) : Term 2 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => .var 1
  | .var ⟨2, _⟩ => Term.numeralAt 1 c
  | .succ t => .succ (t.substX2 c)
  | .add a b => .add (a.substX2 c) (b.substX2 c)
  | .mul a b => .mul (a.substX2 c) (b.substX2 c)

theorem Term.eval_substX2 (c : Nat) (t : Term 2) (y1 y2 : Nat) :
    (t.substX2 c).eval (extendEnv y2 (fun _ => y1)) =
    t.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => simp [Term.substX2, Term.eval_numeralAt, Term.eval, extendEnv]
  | succ s ih => simp [Term.substX2, Term.eval, ih]
  | add a b iha ihb => simp [Term.substX2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substX2, Term.eval, iha, ihb]

/-- Decider for `¬(∃y1. ∃y2. a = b)`: uses `eqBivUnsat` at `x = 0`, `1`, or `2`
    (dominated when `≤ k`). -/
def decideNotExExDom (k : Nat) : Formula 0 → Bool
  | .not (.ex (.ex (.eq a b))) =>
    eqBivUnsat (a.substX2 0) (b.substX2 0) ||
    (decide (1 ≤ k) && eqBivUnsat (a.substX2 1) (b.substX2 1)) ||
    (decide (2 ≤ k) && eqBivUnsat (a.substX2 2) (b.substX2 2))
  | _ => false

theorem decideNotExExDom_sound (k : Nat) (φ : Formula 0) (h : decideNotExExDom k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [decideNotExExDom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m ⟨_, huniq⟩
    have satAt : ∀ c : Nat, eqBivUnsat (a.substX2 c) (b.substX2 c) = true →
        Sat (.not (.ex (.ex (.eq a b)))) c := by
      intro c hc
      rintro ⟨y1, y2, hy⟩
      have hne := eqBivUnsat_sound (a.substX2 c) (b.substX2 c) hc y1 y2
      rw [Term.eval_substX2, Term.eval_substX2] at hne
      exact hne hy
    rcases h with (h0 | ⟨hk1, h1⟩) | ⟨hk2, h2⟩
    · have := huniq 0 (satAt 0 h0); omega
    · have := huniq 1 (satAt 1 h1); omega
    · have := huniq 2 (satAt 2 h2); omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    simp [decideNotExExDom] at h

/-- Specialize `y1` (`var 1`) in `Term 2` to constant `c : Nat`, producing a `Term 1`
    in `(y2, x)`. -/
def Term.substY1 (c : Nat) : Term 2 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => Term.numeralAt 1 c
  | .var ⟨2, _⟩ => .var 1
  | .succ t => .succ (t.substY1 c)
  | .add a b => .add (a.substY1 c) (b.substY1 c)
  | .mul a b => .mul (a.substY1 c) (b.substY1 c)

theorem Term.eval_substY1 (c : Nat) (t : Term 2) (x y2 : Nat) :
    (t.substY1 c).eval (extendEnv y2 (fun _ => x)) =
    t.eval (extendEnv y2 (extendEnv c (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => simp [Term.substY1, Term.eval_numeralAt, Term.eval, extendEnv]
    | 2, _ => rfl
  | succ s ih => simp [Term.substY1, Term.eval, ih]
  | add a b iha ihb => simp [Term.substY1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substY1, Term.eval, iha, ihb]

/-- Specialize `y1` (`var 1`) in `Term 2` to `repl : Term 1` (in `(y2, x)`). -/
def Term.substY1Term (t : Term 2) (repl : Term 1) : Term 1 :=
  match t with
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => repl
  | .var ⟨2, _⟩ => .var 1
  | .succ s => .succ (s.substY1Term repl)
  | .add a b => .add (a.substY1Term repl) (b.substY1Term repl)
  | .mul a b => .mul (a.substY1Term repl) (b.substY1Term repl)

theorem Term.eval_substY1Term (repl : Term 1) (t : Term 2) (x y2 : Nat)
    (hno0 : ∀ u, repl.eval (extendEnv u (fun _ => x)) = repl.eval (extendEnv 0 (fun _ => x))) :
    (t.substY1Term repl).eval (extendEnv y2 (fun _ => x)) =
    t.eval (extendEnv y2 (extendEnv (repl.eval (extendEnv 0 (fun _ => x))) (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => simp [Term.substY1Term, Term.eval, extendEnv, hno0 y2]
    | 2, _ => rfl
  | succ s ih => simp [Term.substY1Term, Term.eval, ih]
  | add a b iha ihb => simp [Term.substY1Term, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substY1Term, Term.eval, iha, ihb]

/-- Decider for `¬(∃y1. ¬(∃y2. a = b))` (i.e. `∀y1. ∃y2. a = b`):
    if `y1 ∈ {0, 1, S(x)}` makes `a = b` unsatisfiable for all `(x, y2)` via
    `eqBivUnsat`, then the formula is UNSAT for all `x`. -/
def decideForallExUnsat : Formula 0 → Bool
  | .not (.ex (.not (.ex (.eq a b)))) =>
    eqBivUnsat (a.substY1 0) (b.substY1 0) ||
    eqBivUnsat (a.substY1 1) (b.substY1 1) ||
    eqBivUnsat (a.substY1Term (.succ (.var 1))) (b.substY1Term (.succ (.var 1)))
  | _ => false

theorem decideForallExUnsat_sound (φ : Formula 0) (h : decideForallExUnsat φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    simp only [decideForallExUnsat, Bool.or_eq_true] at h
    intro m hm
    rcases h with (h0 | h1) | hsx
    · apply hm; refine ⟨0, ?_⟩
      rintro ⟨y2, hy2⟩
      have hne := eqBivUnsat_sound (a.substY1 0) (b.substY1 0) h0 m y2
      rw [Term.eval_substY1, Term.eval_substY1] at hne
      exact hne hy2
    · apply hm; refine ⟨1, ?_⟩
      rintro ⟨y2, hy2⟩
      have hne := eqBivUnsat_sound (a.substY1 1) (b.substY1 1) h1 m y2
      rw [Term.eval_substY1, Term.eval_substY1] at hne
      exact hne hy2
    · apply hm; refine ⟨m + 1, ?_⟩
      rintro ⟨y2, hy2⟩
      have hne := eqBivUnsat_sound (a.substY1Term (.succ (.var 1))) (b.substY1Term (.succ (.var 1))) hsx m y2
      rw [Term.eval_substY1Term (.succ (.var 1)) a m y2 (fun _ => rfl),
          Term.eval_substY1Term (.succ (.var 1)) b m y2 (fun _ => rfl)] at hne
      exact hne hy2
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    simp [decideForallExUnsat] at h

/-- True if every entry of `bp : BivPoly` is identically zero. -/
def BivPoly.isIdentZero : BivPoly → Bool
  | [] => true
  | p :: ps => (Poly.trim p == []) && BivPoly.isIdentZero ps

theorem BivPoly.eval_zero_of_isIdentZero (bp : BivPoly) (h : bp.isIdentZero = true) (x y : Int) :
    BivPoly.eval bp x y = 0 := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.isIdentZero, Bool.and_eq_true, beq_iff_eq] at h
    simp only [BivPoly.eval, ih h.2, Int.mul_zero, Int.add_zero]
    rw [← Poly.eval_trim, h.1]; rfl

/-- Substitute `y2` (`var 0`) in `Term 2` with `repl : Term 1` (in `(y1, x)`). -/
def Term.substY2 (t : Term 2) (repl : Term 1) : Term 1 :=
  match t with
  | .zero => .zero
  | .var ⟨0, _⟩ => repl
  | .var ⟨1, _⟩ => .var 0
  | .var ⟨2, _⟩ => .var 1
  | .succ s => .succ (s.substY2 repl)
  | .add a b => .add (a.substY2 repl) (b.substY2 repl)
  | .mul a b => .mul (a.substY2 repl) (b.substY2 repl)

theorem Term.eval_substY2 (repl : Term 1) (t : Term 2) (x y1 : Nat) :
    (t.substY2 repl).eval (extendEnv y1 (fun _ => x)) =
    t.eval (extendEnv (repl.eval (extendEnv y1 (fun _ => x))) (extendEnv y1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  | succ s ih => simp [Term.substY2, Term.eval, ih]
  | add a b iha ihb => simp [Term.substY2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substY2, Term.eval, iha, ihb]

private def eqBivAlwaysSatY2 (a b : Term 2) : Bool :=
  let check (r : Term 1) : Bool :=
    (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly).isIdentZero
  check .zero || check (.succ .zero) || check (.var 0) || check (.var 1) ||
  check (.succ (.var 0)) || check (.succ (.var 1))

private theorem eqBivAlwaysSatY2_sound (a b : Term 2) (h : eqBivAlwaysSatY2 a b = true)
    (x y1 : Nat) : ∃ y2 : Nat, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
                                b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  have go : ∀ r : Term 1,
      (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly).isIdentZero = true →
      ∃ y2 : Nat, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
                  b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
    intro r hr
    refine ⟨r.eval (extendEnv y1 (fun _ => x)), ?_⟩
    have hz := BivPoly.eval_zero_of_isIdentZero _ hr (x : Int) (y1 : Int)
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        Term.eval_substY2, Term.eval_substY2] at hz
    omega
  simp only [eqBivAlwaysSatY2, Bool.or_eq_true] at h
  rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact go .zero h1
  · exact go (.succ .zero) h2
  · exact go (.var 0) h3
  · exact go (.var 1) h4
  · exact go (.succ (.var 0)) h5
  · exact go (.succ (.var 1)) h6

/-- Decider for `∃y1. ¬(∃y2. a = b)` (UNSAT) and `¬(∃y1. ¬(∃y2. a = b))` (multiple)
    when `a = b` is identically satisfied by `y2 ∈ {0, 1, y1, x, S(y1), S(x)}`. -/
def decideExNotExIdent : Formula 0 → Bool
  | .ex (.not (.ex (.eq a b))) => eqBivAlwaysSatY2 a b
  | .not (.ex (.not (.ex (.eq a b)))) => eqBivAlwaysSatY2 a b
  | _ => false

theorem decideExNotExIdent_sound (φ : Formula 0) (h : decideExNotExIdent φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    intro m ⟨⟨y1, hy1⟩, _⟩
    exact hy1 (eqBivAlwaysSatY2_sound a b h m y1)
  | .not (.ex (.not (.ex (.eq a b)))) =>
    intro m ⟨_, huniq⟩
    have hsat : ∀ k : Nat, Sat (.not (.ex (.not (.ex (.eq a b))))) k := fun k => by
      rintro ⟨y1, hy1⟩
      exact hy1 (eqBivAlwaysSatY2_sound a b h k y1)
    have e0 := huniq 0 (hsat 0)
    have e1 := huniq 1 (hsat 1)
    omega
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    simp [decideExNotExIdent] at h

/-- Decider for `¬(∃y1. ¬(∃y2. a = b))`: if `x = 0` or `x = 1` makes `a = b`
    identically true for all `y1` via `y2 ∈ {0, 1, y1, S(y1)}`, then `m ≤ 1 ≤ k`. -/
def decideForallExDom (k : Nat) : Formula 0 → Bool
  | .not (.ex (.not (.ex (.eq a b)))) =>
    let checkAt (c : Nat) (r : Term 1) : Bool :=
      let d := BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly
      if c == 0 then Poly.trim d.atXZero == []
      else Poly.trim d.shiftX.atXZero == []
    let at0 := checkAt 0 .zero || checkAt 0 (.succ .zero) || checkAt 0 (.var 0) || checkAt 0 (.succ (.var 0))
    let at1 := decide (1 ≤ k) && (checkAt 1 .zero || checkAt 1 (.succ .zero) || checkAt 1 (.var 0) || checkAt 1 (.succ (.var 0)))
    at0 || at1
  | _ => false

theorem decideForallExDom_sound (k : Nat) (φ : Formula 0) (h : decideForallExDom k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    have sat0 : ∀ r : Term 1,
        (Poly.trim (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly).atXZero == []) = true →
        Sat (.not (.ex (.not (.ex (.eq a b))))) 0 := by
      intro r hr
      simp only [beq_iff_eq] at hr
      rintro ⟨y1, hy1⟩
      refine hy1 ⟨r.eval (extendEnv y1 (fun _ => 0)), ?_⟩
      have hz : Poly.eval (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly).atXZero (y1 : Int) = 0 := by
        rw [← Poly.eval_trim, hr]; rfl
      rw [BivPoly.eval_atXZero, BivPoly.eval_sub] at hz
      have ha := Term.eval_toBivPoly (a.substY2 r) 0 y1
      have hb := Term.eval_toBivPoly (b.substY2 r) 0 y1
      simp only [Int.ofNat_zero] at ha hb
      rw [ha, hb, Term.eval_substY2, Term.eval_substY2] at hz
      simp only [Formula.eval]; omega
    have sat1 : ∀ r : Term 1,
        (Poly.trim (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly).shiftX.atXZero == []) = true →
        Sat (.not (.ex (.not (.ex (.eq a b))))) 1 := by
      intro r hr
      simp only [beq_iff_eq] at hr
      rintro ⟨y1, hy1⟩
      refine hy1 ⟨r.eval (extendEnv y1 (fun _ => 1)), ?_⟩
      have hz : Poly.eval (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly).shiftX.atXZero (y1 : Int) = 0 := by
        rw [← Poly.eval_trim, hr]; rfl
      rw [BivPoly.eval_atXZero, BivPoly.eval_shiftX, BivPoly.eval_sub] at hz
      have ha := Term.eval_toBivPoly (a.substY2 r) 1 y1
      have hb := Term.eval_toBivPoly (b.substY2 r) 1 y1
      have h01 : (0 : Int) + 1 = ((1 : Nat) : Int) := rfl
      rw [h01, ha, hb, Term.eval_substY2, Term.eval_substY2] at hz
      simp only [Formula.eval]; omega
    simp only [decideForallExDom, beq_self_eq_true, ↓reduceIte,
      show (1 == 0) = false from rfl, Bool.false_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m ⟨_, huniq⟩
    rcases h with (((h0a | h0b) | h0c) | h0d) | ⟨hk1, (((h1a | h1b) | h1c) | h1d)⟩
    · have := huniq 0 (sat0 .zero h0a); omega
    · have := huniq 0 (sat0 (.succ .zero) h0b); omega
    · have := huniq 0 (sat0 (.var 0) h0c); omega
    · have := huniq 0 (sat0 (.succ (.var 0)) h0d); omega
    · have := huniq 1 (sat1 .zero h1a); omega
    · have := huniq 1 (sat1 (.succ .zero) h1b); omega
    · have := huniq 1 (sat1 (.var 0) h1c); omega
    · have := huniq 1 (sat1 (.succ (.var 0)) h1d); omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    simp [decideForallExDom] at h

/-- Divisibility decider for `∃y. S(a) = a * rhs` (or `S(0) = y * rhs`):
    - If `a = x` (factor `x` of `x + 1`), then `x = 1 ≤ k`.
    - If `a = y` (factor `y` of `y + 1`), then `y = 1`, so `rhs[y := 1] = 2`,
      checked by `decideQFUnsat`.
    - If `S(0) = y * rhs`, then `y = 1`, so `rhs[y := 1] = 1`, checked by `decideQFUnsat`. -/
def Term.substY1To0 (c : Nat) : Term 1 → Term 0
  | .zero => .zero
  | .var ⟨0, _⟩ => Term.numeralAt 0 c
  | .var ⟨1, _⟩ => .var 0
  | .succ s => .succ (s.substY1To0 c)
  | .add a b => .add (a.substY1To0 c) (b.substY1To0 c)
  | .mul a b => .mul (a.substY1To0 c) (b.substY1To0 c)

theorem Term.eval_substY1To0 (c : Nat) (t : Term 1) (x : Nat) :
    (t.substY1To0 c).eval (fun _ => x) = t.eval (extendEnv c (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => simp [Term.substY1To0, Term.eval_numeralAt, Term.eval, extendEnv]
    | 1, _ => rfl
  | succ s ih => simp [Term.substY1To0, Term.eval, ih]
  | add a b iha ihb => simp [Term.substY1To0, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substY1To0, Term.eval, iha, ihb]

private def hasFactor (v : Fin 2) : Term 1 → Bool
  | .var i => i == v
  | .mul a b => hasFactor v a || hasFactor v b
  | _ => false

private theorem dvd_of_hasFactor (v : Fin 2) (t : Term 1) (h : hasFactor v t = true)
    (env : Fin 2 → Nat) : env v ∣ t.eval env := by
  induction t with
  | zero | succ _ | add _ _ => simp [hasFactor] at h
  | var i =>
    simp only [hasFactor, beq_iff_eq] at h; subst h; exact Nat.dvd_refl _
  | mul a b iha ihb =>
    simp only [hasFactor, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · exact Nat.dvd_mul_right_of_dvd (iha ha) _
    · exact Nat.dvd_mul_left_of_dvd (ihb hb) _

private theorem eq_one_of_dvd_succ (a : Nat) (h : a ∣ a + 1) : a = 1 := by
  have h1 : a ∣ 1 := (Nat.dvd_add_right (Nat.dvd_refl a)).mp h
  exact Nat.eq_one_of_dvd_one h1

def decideSuccDiv (k : Nat) : Formula 0 → Bool
  | .ex (.eq a b) =>
    let check (lhs rhs : Term 1) : Bool :=
      (lhs == .succ (.var 1) && hasFactor 1 rhs && decide (1 ≤ k)) ||
      (lhs == .succ (.var 0) && hasFactor 0 rhs &&
        decideQFUnsat (.eq (Term.numeralAt 0 2) (rhs.substY1To0 1))) ||
      (lhs == .succ .zero && hasFactor 0 rhs &&
        decideQFUnsat (.eq (Term.numeralAt 0 1) (rhs.substY1To0 1)))
    check a b || check b a
  | _ => false

theorem decideSuccDiv_sound (k : Nat) (φ : Formula 0) (h : decideSuccDiv k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .ex (.eq a b) =>
    have check_sound : ∀ (lhs rhs : Term 1) (m y : Nat),
        lhs.eval (extendEnv y (fun _ => m)) = rhs.eval (extendEnv y (fun _ => m)) →
        ((lhs == .succ (.var 1) && hasFactor 1 rhs && decide (1 ≤ k)) ||
         (lhs == .succ (.var 0) && hasFactor 0 rhs &&
           decideQFUnsat (.eq (Term.numeralAt 0 2) (rhs.substY1To0 1))) ||
         (lhs == .succ .zero && hasFactor 0 rhs &&
           decideQFUnsat (.eq (Term.numeralAt 0 1) (rhs.substY1To0 1)))) = true →
        m ≤ k := by
      intro lhs rhs m y heq hchk
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with (⟨⟨rfl, hf⟩, hk⟩ | ⟨⟨rfl, hf⟩, hu⟩) | ⟨⟨rfl, hf⟩, hu⟩
      · have hdvd := dvd_of_hasFactor 1 rhs hf (extendEnv y (fun _ => m))
        rw [← heq] at hdvd
        have hm1 := eq_one_of_dvd_succ m (by simpa [Term.eval, extendEnv] using hdvd)
        omega
      · have hdvd := dvd_of_hasFactor 0 rhs hf (extendEnv y (fun _ => m))
        rw [← heq] at hdvd
        have hy1 := eq_one_of_dvd_succ y (by simpa [Term.eval, extendEnv] using hdvd)
        subst hy1
        exfalso
        apply decideQFUnsat_sound _ hu m
        simp only [Sat, Formula.eval, Term.eval_numeralAt, Term.eval_substY1To0]
        simpa [Term.eval, extendEnv] using heq
      · have hdvd := dvd_of_hasFactor 0 rhs hf (extendEnv y (fun _ => m))
        rw [← heq] at hdvd
        have hy1 : y = 1 := Nat.eq_one_of_dvd_one (by simpa [Term.eval, extendEnv] using hdvd)
        subst hy1
        exfalso
        apply decideQFUnsat_sound _ hu m
        simp only [Sat, Formula.eval, Term.eval_numeralAt, Term.eval_substY1To0]
        simpa [Term.eval, extendEnv] using heq
    simp only [decideSuccDiv] at h
    intro m ⟨⟨y, hy⟩, _⟩
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · exact check_sound a b m y hy h1
    · exact check_sound b a m y hy.symm h2
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) =>
    simp [decideSuccDiv] at h

/-! ## Shifted Bivariate Unsat Above `k` (`x ≥ k + 1`) -/

/-- Shift a univariate polynomial `p(x)` to `p(x + c)`. -/
def Poly.shiftBy (c : Int) : Poly → Poly
  | [] => []
  | a :: ps => Poly.add [a] (Poly.mul [c, 1] (Poly.shiftBy c ps))

theorem Poly.eval_shiftBy (c : Int) (p : Poly) (x : Int) :
    Poly.eval (p.shiftBy c) x = Poly.eval p (x + c) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [Poly.shiftBy, Poly.eval_add, Poly.eval_mul, Poly.eval, ih]
    simp [Int.add_comm]

/-- Shift the `x` variable of a `BivPoly` by `c`: `(bp.shiftXBy c).eval x y = bp.eval (x + c) y`. -/
def BivPoly.shiftXBy (c : Int) (bp : BivPoly) : BivPoly :=
  bp.map (Poly.shiftBy c)

theorem BivPoly.eval_shiftXBy (c : Int) (bp : BivPoly) (x y : Int) :
    BivPoly.eval (bp.shiftXBy c) x y = BivPoly.eval bp (x + c) y := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.shiftXBy, List.map, BivPoly.eval, Poly.eval_shiftBy]
    rw [show BivPoly.eval (ps.map (Poly.shiftBy c)) x y = BivPoly.eval (BivPoly.shiftXBy c ps) x y from rfl, ih]

/-- True if `a(x, y) ≠ b(x, y)` for all `x ≥ k + 1` and all `y : Nat`.
    Shifts `x ↦ x' + (k + 1)` and splits `y = 0`, `y = 1`, `y ≥ 2`. -/
def eqBivUnsatAbove (k : Nat) (a b : Term 1) : Bool :=
  let c : Int := ((k + 1 : Nat) : Int)
  let pa := a.toBivPoly.shiftXBy c
  let pb := b.toBivPoly.shiftXBy c
  let d1 := BivPoly.sub pa pb
  let d2 := BivPoly.sub pb pa
  bivDiffUnsat d1 d2 ||
  (bivAtZeroUnsat d1 d2 && bivDiffUnsat d1.shiftY d2.shiftY) ||
  (bivAtZeroUnsat d1 d2 && bivAtZeroUnsat d1.shiftY d2.shiftY &&
    bivDiffUnsat d1.shiftY.shiftY d2.shiftY.shiftY)

theorem eqBivUnsatAbove_sound (k : Nat) (a b : Term 1) (h : eqBivUnsatAbove k a b = true)
    (m y : Nat) (hm : k < m) :
    a.eval (extendEnv y (fun _ => m)) ≠ b.eval (extendEnv y (fun _ => m)) := by
  simp only [eqBivUnsatAbove, Bool.or_eq_true, Bool.and_eq_true] at h
  let x' : Nat := m - (k + 1)
  have hmx : (x' : Int) + ((k + 1 : Nat) : Int) = (m : Int) := by omega
  intro heq
  have heval : BivPoly.eval (a.toBivPoly.shiftXBy ((k + 1 : Nat) : Int)) (x' : Int) (y : Int) =
               BivPoly.eval (b.toBivPoly.shiftXBy ((k + 1 : Nat) : Int)) (x' : Int) (y : Int) := by
    rw [BivPoly.eval_shiftXBy, BivPoly.eval_shiftXBy, hmx, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]
  have hneg : ∀ (u v : Int),
      BivPoly.eval (BivPoly.sub (b.toBivPoly.shiftXBy ((k + 1 : Nat) : Int)) (a.toBivPoly.shiftXBy ((k + 1 : Nat) : Int))) u v =
      -BivPoly.eval (BivPoly.sub (a.toBivPoly.shiftXBy ((k + 1 : Nat) : Int)) (b.toBivPoly.shiftXBy ((k + 1 : Nat) : Int))) u v := by
    intro u v; simp only [BivPoly.eval_sub]; omega
  rcases h with (h0 | ⟨hz0, hs1⟩) | ⟨⟨hz0, hz1⟩, hs2⟩
  · have hne := bivDiffUnsat_sound _ _ h0 x' y (hneg _ _)
    simp only [BivPoly.eval_sub] at hne; omega
  · cases y with
    | zero =>
      simp only [Int.ofNat_zero] at heval
      have hne := bivAtZeroUnsat_sound _ _ hz0 x' (hneg _ _)
      simp only [BivPoly.eval_sub] at hne; omega
    | succ y' =>
      have hcy : (y' : Int) + 1 = ((y' + 1 : Nat) : Int) := by omega
      have hne := bivDiffUnsat_sound _ _ hs1 x' y' (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _)
      rw [BivPoly.eval_shiftY, hcy, BivPoly.eval_sub] at hne; omega
  · cases y with
    | zero =>
      simp only [Int.ofNat_zero] at heval
      have hne := bivAtZeroUnsat_sound _ _ hz0 x' (hneg _ _)
      simp only [BivPoly.eval_sub] at hne; omega
    | succ y' =>
      cases y' with
      | zero =>
        have hcy : (0 : Int) + 1 = ((0 + 1 : Nat) : Int) := rfl
        have hne := bivAtZeroUnsat_sound _ _ hz1 x' (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _)
        rw [BivPoly.eval_shiftY, hcy, BivPoly.eval_sub] at hne; omega
      | succ y'' =>
        have hcy : (y'' : Int) + 1 + 1 = ((y'' + 1 + 1 : Nat) : Int) := by omega
        have hne := bivDiffUnsat_sound _ _ hs2 x' y''
          (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY, BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _)
        rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY, hcy, BivPoly.eval_sub] at hne; omega

/-- Decider for `∃y1. a = b`, `∃y1. (a = b ∧ _)`, `∃y1. (_ ∧ a = b)` proving no solution `> k`. -/
def decideExBivBound (k : Nat) : Formula 0 → Bool
  | .ex (.eq a b) => eqBivUnsatAbove k a b
  | .ex (.and (.eq a b) (.eq c d)) => eqBivUnsatAbove k a b || eqBivUnsatAbove k c d
  | .ex (.and (.eq a b) _) => eqBivUnsatAbove k a b
  | .ex (.and _ (.eq c d)) => eqBivUnsatAbove k c d
  | _ => false

theorem decideExBivBound_sound (k : Nat) (φ : Formula 0) (h : decideExBivBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hsat, _⟩
  by_cases hle : m ≤ k
  · exact hle
  · exfalso
    have hgt : k < m := by omega
    match φ with
    | .ex (.eq a b) =>
      obtain ⟨y, hy⟩ := hsat
      exact eqBivUnsatAbove_sound k a b h m y hgt hy
    | .ex (.and (.eq a b) (.eq c d)) =>
      simp only [decideExBivBound, Bool.or_eq_true] at h
      obtain ⟨y, hy1, hy2⟩ := hsat
      rcases h with h1 | h2
      · exact eqBivUnsatAbove_sound k a b h1 m y hgt hy1
      · exact eqBivUnsatAbove_sound k c d h2 m y hgt hy2
    | .ex (.and (.eq a b) (.not _)) | .ex (.and (.eq a b) (.and _ _)) | .ex (.and (.eq a b) (.ex _)) =>
      obtain ⟨y, hy1, _⟩ := hsat
      exact eqBivUnsatAbove_sound k a b h m y hgt hy1
    | .ex (.and (.not _) (.eq c d)) | .ex (.and (.and _ _) (.eq c d)) | .ex (.and (.ex _) (.eq c d)) =>
      obtain ⟨y, _, hy2⟩ := hsat
      exact eqBivUnsatAbove_sound k c d h m y hgt hy2
    | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.ex _)
    | .ex (.and (.not _) (.not _)) | .ex (.and (.not _) (.and _ _)) | .ex (.and (.not _) (.ex _))
    | .ex (.and (.and _ _) (.not _)) | .ex (.and (.and _ _) (.and _ _)) | .ex (.and (.and _ _) (.ex _))
    | .ex (.and (.ex _) (.not _)) | .ex (.and (.ex _) (.and _ _)) | .ex (.and (.ex _) (.ex _)) =>
      simp [decideExBivBound] at h

/-! ## Decider for `¬(∃y1. (y1 + t1) = t2)` and `¬(∃y1. (y1 + y1) = t2)` -/

/-- Convert a `Term 1` that does not mention `y1` (`var 0`) into a univariate `Poly` in `x`. -/
def Term.toPolyNoY : Term 1 → Option Poly
  | .zero => some []
  | .var ⟨0, _⟩ => none
  | .var ⟨1, _⟩ => some [0, 1]
  | .succ t => (t.toPolyNoY).map (Poly.add [1])
  | .add a b =>
    match a.toPolyNoY, b.toPolyNoY with
    | some pa, some pb => some (Poly.add pa pb)
    | _, _ => none
  | .mul a b =>
    match a.toPolyNoY, b.toPolyNoY with
    | some pa, some pb => some (Poly.mul pa pb)
    | _, _ => none

theorem Term.eval_toPolyNoY (t : Term 1) (p : Poly) (h : t.toPolyNoY = some p) (x y : Nat) :
    Poly.eval p (x : Int) = (t.eval (extendEnv y (fun _ => x)) : Int) := by
  induction t generalizing p with
  | zero => simp [Term.toPolyNoY] at h; subst h; rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => simp [Term.toPolyNoY] at h
    | 1, _ => simp [Term.toPolyNoY] at h; subst h; simp [Poly.eval, Term.eval, extendEnv]
  | succ s ih =>
    simp only [Term.toPolyNoY, Option.map_eq_some_iff] at h
    obtain ⟨ps, hps, rfl⟩ := h
    simp only [Poly.eval_add, Poly.eval, ih ps hps, Term.eval]; omega
  | add a b iha ihb =>
    simp only [Term.toPolyNoY] at h
    cases ha : a.toPolyNoY with
    | none => simp [ha] at h
    | some pa =>
      cases hb : b.toPolyNoY with
      | none => simp [ha, hb] at h
      | some pb =>
        simp [ha, hb] at h; subst h
        simp only [Poly.eval_add, iha pa ha, ihb pb hb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [Term.toPolyNoY] at h
    cases ha : a.toPolyNoY with
    | none => simp [ha] at h
    | some pa =>
      cases hb : b.toPolyNoY with
      | none => simp [ha, hb] at h
      | some pb =>
        simp [ha, hb] at h; subst h
        simp only [Poly.eval_mul, iha pa ha, ihb pb hb, Term.eval, Int.natCast_mul]

private def addEqSatPair (k : Nat) (t1 rhs : Term 1) : Bool :=
  match t1.toPolyNoY, rhs.toPolyNoY with
  | some p1, some p2 => ((Poly.sub p2 p1).shiftBy ((k + 1 : Nat) : Int)).allNonNegNat
  | _, _ => false

private theorem addEqSatPair_sound (k : Nat) (t1 rhs : Term 1) (h : addEqSatPair k t1 rhs = true)
    (m : Nat) (hm : k < m) :
    ∃ y : Nat, y + t1.eval (extendEnv y (fun _ => m)) = rhs.eval (extendEnv y (fun _ => m)) := by
  let x' : Nat := m - (k + 1)
  have hmx : (x' : Int) + ((k : Int) + 1) = (m : Int) := by omega
  simp only [addEqSatPair] at h
  cases h1 : t1.toPolyNoY with
  | none => simp [h1] at h
  | some p1 =>
    cases h2 : rhs.toPolyNoY with
    | none => simp [h1, h2] at h
    | some p2 =>
      simp [h1, h2] at h
      have hnn := Poly.eval_nonneg_of_allNonNegNat _ h x'
      rw [Poly.eval_shiftBy, hmx, Poly.eval_sub,
          Term.eval_toPolyNoY rhs p2 h2 m 0, Term.eval_toPolyNoY t1 p1 h1 m 0] at hnn
      let y := rhs.eval (extendEnv 0 (fun _ => m)) - t1.eval (extendEnv 0 (fun _ => m))
      refine ⟨y, ?_⟩
      have ht1 : t1.eval (extendEnv y (fun _ => m)) = t1.eval (extendEnv 0 (fun _ => m)) := by
        have e1 := Term.eval_toPolyNoY t1 p1 h1 m y
        have e0 := Term.eval_toPolyNoY t1 p1 h1 m 0
        omega
      have hrhs : rhs.eval (extendEnv y (fun _ => m)) = rhs.eval (extendEnv 0 (fun _ => m)) := by
        have e1 := Term.eval_toPolyNoY rhs p2 h2 m y
        have e0 := Term.eval_toPolyNoY rhs p2 h2 m 0
        omega
      rw [ht1, hrhs]; omega

private def doubleEqSat (rhs : Term 1) : Bool :=
  (match rhs.toPolyNoY with | some pr => pr.allEven | none => false) ||
  (match rhs with
   | .add u v => (u == .var 0 && v.toPolyNoY.isSome) || (v == .var 0 && u.toPolyNoY.isSome)
   | _ => false)

private theorem doubleEqSat_sound (rhs : Term 1) (h : doubleEqSat rhs = true) (m : Nat) :
    ∃ y : Nat, y + y = rhs.eval (extendEnv y (fun _ => m)) := by
  simp only [doubleEqSat, Bool.or_eq_true] at h
  rcases h with hev | hadd
  · cases hr : rhs.toPolyNoY with
    | none => simp [hr] at hev
    | some pr =>
      simp [hr] at hev
      have h2 := Poly.eval_even_of_allEven pr hev (m : Int)
      rw [Term.eval_toPolyNoY rhs pr hr m 0] at h2
      let y := rhs.eval (extendEnv 0 (fun _ => m)) / 2
      refine ⟨y, ?_⟩
      have hrhs : rhs.eval (extendEnv y (fun _ => m)) = rhs.eval (extendEnv 0 (fun _ => m)) := by
        have e1 := Term.eval_toPolyNoY rhs pr hr m y
        have e0 := Term.eval_toPolyNoY rhs pr hr m 0
        omega
      rw [hrhs]; omega
  · cases rhs with
    | add u v =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadd
      rcases hadd with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · cases hvp : v.toPolyNoY with
        | none => simp [hvp] at hv
        | some pv =>
          let y := v.eval (extendEnv 0 (fun _ => m))
          refine ⟨y, ?_⟩
          have hv' : v.eval (extendEnv y (fun _ => m)) = y := by
            have e1 := Term.eval_toPolyNoY v pv hvp m y
            have e0 := Term.eval_toPolyNoY v pv hvp m 0
            omega
          simp [Term.eval, extendEnv, hv']
      · cases hup : u.toPolyNoY with
        | none => simp [hup] at hu
        | some pu =>
          let y := u.eval (extendEnv 0 (fun _ => m))
          refine ⟨y, ?_⟩
          have hu' : u.eval (extendEnv y (fun _ => m)) = y := by
            have e1 := Term.eval_toPolyNoY u pu hup m y
            have e0 := Term.eval_toPolyNoY u pu hup m 0
            omega
          simp [Term.eval, extendEnv, hu']
    | zero | var _ | succ _ | mul _ _ => simp at hadd

private def addEqSatAbove (k : Nat) (lhs rhs : Term 1) : Bool :=
  match lhs with
  | .add u v =>
    (u == .var 0 && v == .var 0 && doubleEqSat rhs) ||
    (u == .var 0 && addEqSatPair k v rhs) ||
    (v == .var 0 && addEqSatPair k u rhs)
  | _ => false

private theorem addEqSatAbove_sound (k : Nat) (lhs rhs : Term 1) (h : addEqSatAbove k lhs rhs = true)
    (m : Nat) (hm : k < m) :
    ∃ y : Nat, lhs.eval (extendEnv y (fun _ => m)) = rhs.eval (extendEnv y (fun _ => m)) := by
  cases lhs with
  | add u v =>
    simp only [addEqSatAbove, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨⟨rfl, rfl⟩, hd⟩ | ⟨rfl, hp⟩) | ⟨rfl, hp⟩
    · obtain ⟨y, hy⟩ := doubleEqSat_sound rhs hd m
      exact ⟨y, by simpa [Term.eval, extendEnv] using hy⟩
    · obtain ⟨y, hy⟩ := addEqSatPair_sound k v rhs hp m hm
      exact ⟨y, by simpa [Term.eval, extendEnv] using hy⟩
    · obtain ⟨y, hy⟩ := addEqSatPair_sound k u rhs hp m hm
      exact ⟨y, by simp only [Term.eval, extendEnv]; omega⟩
  | zero | var _ | succ _ | mul _ _ => simp [addEqSatAbove] at h

/-- True if every polynomial in `bp` trims to `[]` (identically zero). -/
def BivPoly.allZero : BivPoly → Bool
  | [] => true
  | p :: ps => (Poly.trim p == []) && BivPoly.allZero ps

theorem BivPoly.eval_allZero (bp : BivPoly) (h : bp.allZero = true) (x y : Int) :
    BivPoly.eval bp x y = 0 := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.allZero, Bool.and_eq_true, beq_iff_eq] at h
    have hp : Poly.eval p x = 0 := by rw [← Poly.eval_trim, h.1]; rfl
    simp [BivPoly.eval, hp, ih h.2]

/-- True if `d(x, y) = p0(x) - y` with `p0(x) ≥ 0` for all `x ≥ k + 1`. -/
private def bivLinY1SatAboveAux (k : Nat) : BivPoly → Bool
  | p0 :: p1 :: rest =>
    (Poly.trim p1 == [-1]) && BivPoly.allZero rest && (p0.shiftBy ((k + 1 : Nat) : Int)).allNonNegNat
  | _ => false

private theorem bivLinY1SatAboveAux_sound (k : Nat) (d : BivPoly)
    (h : bivLinY1SatAboveAux k d = true) (m : Nat) (hm : k < m) :
    ∃ y : Nat, BivPoly.eval d (m : Int) (y : Int) = 0 := by
  match d with
  | p0 :: p1 :: rest =>
    simp only [bivLinY1SatAboveAux, Bool.and_eq_true, beq_iff_eq] at h
    let x' : Nat := m - (k + 1)
    have hmx : (x' : Int) + ((k + 1 : Nat) : Int) = (m : Int) := by omega
    have hnn := Poly.eval_nonneg_of_allNonNegNat _ h.2 x'
    rw [Poly.eval_shiftBy, hmx] at hnn
    let y : Nat := (Poly.eval p0 (m : Int)).toNat
    have hy : (y : Int) = Poly.eval p0 (m : Int) := Int.toNat_of_nonneg hnn
    refine ⟨y, ?_⟩
    have hp1 : Poly.eval p1 (m : Int) = -1 := by
      rw [← Poly.eval_trim, h.1.1]; simp [Poly.eval]
    have hrest : BivPoly.eval rest (m : Int) (y : Int) = 0 :=
      BivPoly.eval_allZero rest h.1.2 (m : Int) (y : Int)
    simp only [BivPoly.eval, hp1, hrest]; rw [hy]; omega
  | [] | [_] => simp [bivLinY1SatAboveAux] at h

/-- True if `∃y. a(x, y) = b(x, y)` holds for all `x ≥ k + 1` via a linear-in-`y` witness. -/
def bivLinY1SatAbove (k : Nat) (a b : Term 1) : Bool :=
  bivLinY1SatAboveAux k (BivPoly.sub a.toBivPoly b.toBivPoly) ||
  bivLinY1SatAboveAux k (BivPoly.sub b.toBivPoly a.toBivPoly)

theorem bivLinY1SatAbove_sound (k : Nat) (a b : Term 1) (h : bivLinY1SatAbove k a b = true)
    (m : Nat) (hm : k < m) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => m)) = b.eval (extendEnv y (fun _ => m)) := by
  simp only [bivLinY1SatAbove, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · obtain ⟨y, hy⟩ := bivLinY1SatAboveAux_sound k _ h1 m hm
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    exact ⟨y, by omega⟩
  · obtain ⟨y, hy⟩ := bivLinY1SatAboveAux_sound k _ h2 m hm
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    exact ⟨y, by omega⟩

/-- Decider for `¬(∃y1. a = b)` when `a = b` has an additive or linear-in-`y1` witness for all `x > k`. -/
def decideNotExAddBound (k : Nat) : Formula 0 → Bool
  | .not (.ex (.eq a b)) =>
    addEqSatAbove k a b || addEqSatAbove k b a || bivLinY1SatAbove k a b
  | .not (.ex (.ex (.eq a b))) =>
    bivLinY1SatAbove k (a.substY1 0) (b.substY1 0) ||
    bivLinY1SatAbove k (a.substY1 1) (b.substY1 1) ||
    bivLinY1SatAbove k (a.substY2 .zero) (b.substY2 .zero) ||
    bivLinY1SatAbove k (a.substY2 (.succ .zero)) (b.substY2 (.succ .zero))
  | _ => false

theorem decideNotExAddBound_sound (k : Nat) (φ : Formula 0) (h : decideNotExAddBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hsat, _⟩
  by_cases hle : m ≤ k
  · exact hle
  · exfalso
    have hgt : k < m := by omega
    match φ with
    | .not (.ex (.eq a b)) =>
      simp only [decideNotExAddBound, Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · obtain ⟨y, hy⟩ := addEqSatAbove_sound k a b h1 m hgt
        exact hsat ⟨y, hy⟩
      · obtain ⟨y, hy⟩ := addEqSatAbove_sound k b a h2 m hgt
        exact hsat ⟨y, hy.symm⟩
      · obtain ⟨y, hy⟩ := bivLinY1SatAbove_sound k a b h3 m hgt
        exact hsat ⟨y, hy⟩
    | .not (.ex (.ex (.eq a b))) =>
      simp only [decideNotExAddBound, Bool.or_eq_true] at h
      rcases h with ((h1 | h2) | h3) | h4
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h1 m hgt
        rw [Term.eval_substY1, Term.eval_substY1] at hy2
        exact hsat ⟨0, y2, hy2⟩
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h2 m hgt
        rw [Term.eval_substY1, Term.eval_substY1] at hy2
        exact hsat ⟨1, y2, hy2⟩
      · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h3 m hgt
        rw [Term.eval_substY2, Term.eval_substY2] at hy1
        exact hsat ⟨y1, 0, hy1⟩
      · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h4 m hgt
        rw [Term.eval_substY2, Term.eval_substY2] at hy1
        exact hsat ⟨y1, 1, hy1⟩
    | .eq _ _ | .and _ _ | .ex _
    | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
    | .not (.ex (.not _)) | .not (.ex (.and _ _))
    | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
      simp [decideNotExAddBound] at h

/-- Verdict decider: `decidePolyPos` (`notUnique none`). -/
def verdictPolyPos (φ : Formula 0) : Verdict :=
  if decidePolyPos φ then .notUnique none else .unknown

theorem verdictPolyPos_sound (φ : Formula 0) : (verdictPolyPos φ).Holds φ := by
  unfold verdictPolyPos
  split
  · rename_i h
    refine ⟨?_, fun _ h' => by simp at h'⟩
    rintro ⟨m, hm, huniq⟩
    exact decidePolyPos_sound φ h m ⟨hm, huniq⟩
  · trivial

def polyPosDecider : Decider := ⟨verdictPolyPos, verdictPolyPos_sound⟩


/-! ## 1. Upgraded `geTerm2` / `gtTerm2` (adds `u ≥ b ∧ v ≥ b → u * v ≥ b`) -/

def Term.geTerm2 {d : Nat} (a b : Term d) : Bool :=
  if a == b || b == .zero then true
  else match a, b with
  | .succ a', .succ b' => a'.geTerm2 b'
  | .succ a', _ => a'.geTerm2 b
  | .add u v, _ => u.geTerm2 b || v.geTerm2 b
  | .mul u v, _ =>
    (u.geTerm2 b && v.isAlwaysPos) ||
    (v.geTerm2 b && u.isAlwaysPos) ||
    (u.geTerm2 b && v.geTerm2 b)
  | _, _ => false

theorem Term.eval_geTerm2 {d : Nat} (a b : Term d) (h : a.geTerm2 b = true)
    (env : Fin (d + 1) → Nat) : b.eval env ≤ a.eval env := by
  induction a generalizing b with
  | zero | var _ =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp at h
  | succ a' ih =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · cases b with
      | succ b' => have := ih b' h; simp only [Term.eval]; omega
      | zero | var _ | add _ _ | mul _ _ => have := ih _ h; simp only [Term.eval] at this ⊢; omega
  | add u v ihu ihv =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp only [Bool.or_eq_true] at h
      simp only [Term.eval]
      rcases h with hu | hv
      · have := ihu b hu; omega
      · have := ihv b hv; omega
  | mul u v ihu ihv =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with (⟨hu, hv⟩ | ⟨hv, hu⟩) | ⟨hu, hv⟩
      · have h1 := ihu b hu
        have h2 := Term.eval_pos_of_isAlwaysPos v hv env
        have := Nat.mul_le_mul_left (u.eval env) h2
        omega
      · have h1 := ihv b hv
        have h2 := Term.eval_pos_of_isAlwaysPos u hu env
        have := Nat.mul_le_mul_right (v.eval env) h2
        omega
      · have h1 := ihu b hu
        have h2 := ihv b hv
        have h3 := Nat.mul_le_mul h1 h2
        have h4 := Nat.le_mul_self (b.eval env)
        omega

def Term.gtTerm2 {d : Nat} (a b : Term d) : Bool :=
  if b == .zero && a.isAlwaysPos then true
  else match a with
  | .succ a' => a'.geTerm2 b
  | .add u v => (u.geTerm2 b && v.isAlwaysPos) || (v.geTerm2 b && u.isAlwaysPos) ||
                u.gtTerm2 b || v.gtTerm2 b
  | .mul u v => (u.gtTerm2 b && v.isAlwaysPos) || (v.gtTerm2 b && u.isAlwaysPos)
  | _ => false

theorem Term.eval_gtTerm2 {d : Nat} (a b : Term d) (h : a.gtTerm2 b = true)
    (env : Fin (d + 1) → Nat) : b.eval env < a.eval env := by
  induction a with
  | zero | var _ =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hc.2 env
    · simp at h
  | succ a' =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp [Term.eval]
    · have := Term.eval_geTerm2 a' b h env; simp [Term.eval]; omega
  | add u v ihu ihv =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hc.2 env
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ((⟨hu, hv⟩ | ⟨hv, hu⟩) | hu) | hv
      · have := Term.eval_geTerm2 u b hu env; have := Term.eval_pos_of_isAlwaysPos v hv env; omega
      · have := Term.eval_geTerm2 v b hv env; have := Term.eval_pos_of_isAlwaysPos u hu env; omega
      · have := ihu hu; omega
      · have := ihv hv; omega
  | mul u v ihu ihv =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hc.2 env
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have h1 := ihu hu; have h2 := Term.eval_pos_of_isAlwaysPos v hv env
        have := Nat.mul_le_mul_left (u.eval env) h2; omega
      · have h1 := ihv hv; have h2 := Term.eval_pos_of_isAlwaysPos u hu env
        have := Nat.mul_le_mul_right (v.eval env) h2; omega

def decideGt2 : Formula 0 → Bool
  | .ex (.ex (.eq a b)) => a.gtTerm2 b || b.gtTerm2 a
  | .ex (.ex (.ex (.eq a b))) => a.gtTerm2 b || b.gtTerm2 a
  | .ex (.eq a b) => a.gtTerm2 b || b.gtTerm2 a
  | _ => false

theorem decideGt2_sound (φ : Formula 0) (h : decideGt2 φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [decideGt2, Bool.or_eq_true] at h
    intro m ⟨v1, v2, heq⟩
    simp only [Formula.eval] at heq
    rcases h with h1 | h2
    · have := Term.eval_gtTerm2 a b h1 (extendEnv v2 (extendEnv v1 (fun _ => m))); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv v2 (extendEnv v1 (fun _ => m))); omega
  | .ex (.ex (.ex (.eq a b))) =>
    simp only [decideGt2, Bool.or_eq_true] at h
    intro m ⟨v1, v2, v3, heq⟩
    simp only [Formula.eval] at heq
    rcases h with h1 | h2
    · have := Term.eval_gtTerm2 a b h1 (extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))); omega
  | .ex (.eq a b) =>
    simp only [decideGt2, Bool.or_eq_true] at h
    intro m ⟨v1, heq⟩
    simp only [Formula.eval] at heq
    rcases h with h1 | h2
    · have := Term.eval_gtTerm2 a b h1 (extendEnv v1 (fun _ => m)); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv v1 (fun _ => m)); omega
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _))
  | .ex (.ex (.ex (.not _))) | .ex (.ex (.ex (.and _ _))) | .ex (.ex (.ex (.ex _))) =>
    simp [decideGt2] at h


end RayoFOA
