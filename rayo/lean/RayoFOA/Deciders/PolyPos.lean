import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF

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

/-- Non-negativity over `Nat`, allowing `c1 < 0` when `c1 + c2 ≥ 0` (using `x² ≥ x`). -/
def Poly.allNonNegNat : Poly → Bool
  | [] => true
  | [c0] => decide (0 ≤ c0)
  | [c0, c1] => decide (0 ≤ c0) && decide (0 ≤ c1)
  | c0 :: c1 :: c2 :: cs =>
    decide (0 ≤ c0) && (decide (0 ≤ c1) || decide (0 ≤ c1 + c2)) &&
    decide (0 ≤ c2) && Poly.allNonNeg cs

theorem Poly.eval_nonneg_of_allNonNegNat (p : Poly) (h : p.allNonNegNat = true) (x : Nat) :
    0 ≤ Poly.eval p (x : Int) := by
  match p with
  | [] => simp [Poly.eval]
  | [c0] =>
    simp only [Poly.allNonNegNat, decide_eq_true_eq] at h
    simp [Poly.eval]; omega
  | [c0, c1] =>
    simp only [Poly.allNonNegNat, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Poly.eval]
    have hm : 0 ≤ (x : Int) * c1 := Int.mul_nonneg (Int.natCast_nonneg x) h.2
    omega
  | c0 :: c1 :: c2 :: cs =>
    simp only [Poly.allNonNegNat, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hcs⟩
    simp only [Poly.eval]
    have hrest : 0 ≤ Poly.eval cs (x : Int) := Poly.eval_nonneg_of_allNonNeg cs hcs x
    have hmul3 : 0 ≤ (x : Int) * Poly.eval cs (x : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg x) hrest
    have hmul2 : 0 ≤ (x : Int) * ((x : Int) * Poly.eval cs (x : Int)) :=
      Int.mul_nonneg (Int.natCast_nonneg x) hmul3
    have hquad : 0 ≤ (x : Int) * (c1 + (x : Int) * c2) := by
      rcases hc1 with hc1_pos | hc12
      · exact Int.mul_nonneg (Int.natCast_nonneg x)
          (by have := Int.mul_nonneg (Int.natCast_nonneg x) hc2; omega)
      · exact int_linear_quad_nonneg c1 c2 x hc12 hc2
    have hrew : (x : Int) * (c1 + (x : Int) * (c2 + (x : Int) * Poly.eval cs (x : Int))) =
        (x : Int) * (c1 + (x : Int) * c2) + (x : Int) * ((x : Int) * ((x : Int) * Poly.eval cs (x : Int))) := by
      rw [Int.mul_add (x : Int) c2, Int.mul_add (x : Int) c1, Int.mul_add (x : Int) c1,
          Int.mul_add (x : Int) ((x : Int) * c2)]
      omega
    have hmul4 : 0 ≤ (x : Int) * ((x : Int) * ((x : Int) * Poly.eval cs (x : Int))) :=
      Int.mul_nonneg (Int.natCast_nonneg x) hmul2
    rw [hrew]; omega

/-- Strictly positive over `Nat` (constant term `> 0`, rest non-negative over `Nat`). -/
def Poly.isStrictlyPosNat : Poly → Bool
  | [] => false
  | [c0] => decide (0 < c0)
  | [c0, c1] => decide (0 < c0) && decide (0 ≤ c1)
  | c0 :: c1 :: c2 :: cs =>
    decide (0 < c0) && (decide (0 ≤ c1) || decide (0 ≤ c1 + c2)) &&
    decide (0 ≤ c2) && Poly.allNonNeg cs

theorem Poly.eval_pos_of_isStrictlyPosNat (p : Poly) (h : p.isStrictlyPosNat = true) (x : Nat) :
    0 < Poly.eval p (x : Int) := by
  match p with
  | [] => simp [Poly.isStrictlyPosNat] at h
  | [c0] =>
    simp only [Poly.isStrictlyPosNat, decide_eq_true_eq] at h
    simp [Poly.eval]; omega
  | [c0, c1] =>
    simp only [Poly.isStrictlyPosNat, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Poly.eval]
    have hm : 0 ≤ (x : Int) * c1 := Int.mul_nonneg (Int.natCast_nonneg x) h.2
    omega
  | c0 :: c1 :: c2 :: cs =>
    simp only [Poly.isStrictlyPosNat, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hcs⟩
    have hnn : Poly.allNonNegNat (0 :: c1 :: c2 :: cs) = true := by
      simp only [Poly.allNonNegNat, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by omega, hc1⟩, hc2⟩, hcs⟩
    have hge := Poly.eval_nonneg_of_allNonNegNat (0 :: c1 :: c2 :: cs) hnn x
    simp only [Poly.eval] at hge ⊢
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

private def mulNeOne {d : Nat} (u v : Term d) : Bool :=
  u.isGeTwo || v.isGeTwo || u.isAlwaysEven || v.isAlwaysEven

private theorem mulNeOne_sound {d : Nat} (u v : Term d) (h : mulNeOne u v = true)
    (env : Fin (d + 1) → Nat) : u.eval env * v.eval env ≠ 1 := by
  simp only [mulNeOne, Bool.or_eq_true] at h
  intro heq
  have hu1 : u.eval env = 1 := Nat.eq_one_of_mul_eq_one_right heq
  have hv1 : v.eval env = 1 := Nat.eq_one_of_mul_eq_one_left heq
  rcases h with ((h1 | h2) | h3) | h4
  · have := Term.eval_ge_two u h1 env; omega
  · have := Term.eval_ge_two v h2 env; omega
  · have := Term.eval_even u h3 env; omega
  · have := Term.eval_even v h4 env; omega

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

/-- Check if an equation `a = b` at depth 1 is unsatisfiable for all `x, y : Nat`. -/
def eqBivUnsat (a b : Term 1) : Bool :=
  eqProdOneUnsat a b ||
  let pa := a.toBivPoly
  let pb := b.toBivPoly
  let d1 := BivPoly.sub pa pb
  let d2 := BivPoly.sub pb pa
  bivDiffUnsat d1 d2 || (bivAtZeroUnsat d1 d2 && bivDiffUnsat d1.shiftY d2.shiftY)

theorem eqBivUnsat_sound (a b : Term 1) (h : eqBivUnsat a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [eqBivUnsat, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hprod | (hdiff | ⟨h0, hshift⟩)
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
  | _ => false

theorem Term.eval_geTerm {d : Nat} (a b : Term d) (h : a.geTerm b = true)
    (env : Fin (d + 1) → Nat) : b.eval env ≤ a.eval env := by
  induction a with
  | zero | var _ | mul _ _ =>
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

/-- True if `b.eval env < a.eval env` for all `env`. -/
def Term.gtTerm {d : Nat} (a b : Term d) : Bool :=
  if b == .zero && a.isAlwaysPos then true
  else match a with
  | .succ a' => a'.geTerm b
  | .add u v => (u.geTerm b && v.isAlwaysPos) || (v.geTerm b && u.isAlwaysPos) ||
                u.gtTerm b || v.gtTerm b
  | _ => false

theorem Term.eval_gtTerm {d : Nat} (a b : Term d) (h : a.gtTerm b = true)
    (env : Fin (d + 1) → Nat) : b.eval env < a.eval env := by
  induction a with
  | zero | var _ | mul _ _ =>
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

/-- Decider for `¬(∃y1. ∃y2. a = b)`: uses `eqBivUnsat` at `x = 0` (dominated)
    or at `x = 1` and `x = 2` (multiple solutions). -/
def decideNotExExDom : Formula 0 → Bool
  | .not (.ex (.ex (.eq a b))) =>
    eqBivUnsat (a.substX2 0) (b.substX2 0) ||
    (eqBivUnsat (a.substX2 1) (b.substX2 1) && eqBivUnsat (a.substX2 2) (b.substX2 2))
  | _ => false

theorem decideNotExExDom_sound (k : Nat) (φ : Formula 0) (h : decideNotExExDom φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [decideNotExExDom, Bool.or_eq_true, Bool.and_eq_true] at h
    intro m ⟨_, huniq⟩
    rcases h with h0 | ⟨h1, h2⟩
    · have hsat0 : Sat (.not (.ex (.ex (.eq a b)))) 0 := by
        rintro ⟨y1, y2, hy⟩
        have hne := eqBivUnsat_sound (a.substX2 0) (b.substX2 0) h0 y1 y2
        rw [Term.eval_substX2, Term.eval_substX2] at hne
        exact hne hy
      have := huniq 0 hsat0
      omega
    · have hsat1 : Sat (.not (.ex (.ex (.eq a b)))) 1 := by
        rintro ⟨y1, y2, hy⟩
        have hne := eqBivUnsat_sound (a.substX2 1) (b.substX2 1) h1 y1 y2
        rw [Term.eval_substX2, Term.eval_substX2] at hne
        exact hne hy
      have hsat2 : Sat (.not (.ex (.ex (.eq a b)))) 2 := by
        rintro ⟨y1, y2, hy⟩
        have hne := eqBivUnsat_sound (a.substX2 2) (b.substX2 2) h2 y1 y2
        rw [Term.eval_substX2, Term.eval_substX2] at hne
        exact hne hy
      have e1 := huniq 1 hsat1
      have e2 := huniq 2 hsat2
      omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    simp [decideNotExExDom] at h

end RayoFOA
