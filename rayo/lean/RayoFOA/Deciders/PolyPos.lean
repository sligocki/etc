import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF

/-!
# Decider 6: Bivariate Polynomial Positivity (`PolyPos`)

Represents a polynomial in `(x, y)` (at quantifier depth 1) as `BivPoly := List Poly`
(a polynomial in `y` whose coefficients are polynomials in `x`).

If `P(x, y) - Q(x, y)` (or `Q - P`) has all non-negative coefficients and a strictly
positive constant term, then `P(x, y) ≠ Q(x, y)` for all `x, y : Nat`.
Hence `∃y. P(x, y) = Q(x, y)` (and any conjunction containing it) is unsatisfiable!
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
  | .zero    => []
  | .var ⟨0, _⟩ => [[], [1]]       -- y
  | .var ⟨1, _⟩ => [[0, 1]]        -- x
  | .succ t  => BivPoly.add [[1]] t.toBivPoly
  | .add a b => BivPoly.add a.toBivPoly b.toBivPoly
  | .mul a b => BivPoly.mul a.toBivPoly b.toBivPoly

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

/-- True iff `p` has all non-negative coefficients and constant term `> 0`. -/
def Poly.isStrictlyPos : Poly → Bool
  | [] => false
  | c :: cs => decide (0 < c) && Poly.allNonNeg cs

theorem Poly.eval_pos_of_isStrictlyPos (p : Poly) (h : p.isStrictlyPos = true) (x : Nat) :
    0 < Poly.eval p (x : Int) := by
  cases p with
  | nil => simp [Poly.isStrictlyPos] at h
  | cons c cs =>
    simp only [Poly.isStrictlyPos, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Poly.eval]
    have hcs := Poly.eval_nonneg_of_allNonNeg cs h.2 x
    have hmul : 0 ≤ (x : Int) * Poly.eval cs (x : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg x) hcs
    omega

/-- True iff all `Poly` entries of `bp : BivPoly` have all non-negative coefficients. -/
def BivPoly.allNonNeg : BivPoly → Bool
  | [] => true
  | p :: ps => p.allNonNeg && BivPoly.allNonNeg ps

theorem BivPoly.eval_nonneg_of_allNonNeg (bp : BivPoly) (h : bp.allNonNeg = true) (x y : Nat) :
    0 ≤ BivPoly.eval bp (x : Int) (y : Int) := by
  induction bp with
  | nil => simp [BivPoly.eval]
  | cons p ps ih =>
    simp only [BivPoly.allNonNeg, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    have hp := Poly.eval_nonneg_of_allNonNeg p h.1 x
    have hps := ih h.2
    have hmul : 0 ≤ (y : Int) * BivPoly.eval ps (x : Int) (y : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y) hps
    omega

/-- True iff `bp(x, y) > 0` for all `x, y : Nat`. -/
def BivPoly.isStrictlyPos : BivPoly → Bool
  | [] => false
  | p :: ps => p.isStrictlyPos && BivPoly.allNonNeg ps

theorem BivPoly.eval_pos_of_isStrictlyPos (bp : BivPoly) (h : bp.isStrictlyPos = true) (x y : Nat) :
    0 < BivPoly.eval bp (x : Int) (y : Int) := by
  cases bp with
  | nil => simp [BivPoly.isStrictlyPos] at h
  | cons p ps =>
    simp only [BivPoly.isStrictlyPos, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    have hp := Poly.eval_pos_of_isStrictlyPos p h.1 x
    have hps := BivPoly.eval_nonneg_of_allNonNeg ps h.2 x y
    have hmul : 0 ≤ (y : Int) * BivPoly.eval ps (x : Int) (y : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y) hps
    omega

/-- Check if an equation `a = b` at depth 1 is unsatisfiable for all `x, y : Nat`
    because `a - b > 0` or `b - a > 0`. -/
def eqBivUnsat (a b : Term 1) : Bool :=
  let pa := a.toBivPoly
  let pb := b.toBivPoly
  (BivPoly.sub pa pb).isStrictlyPos || (BivPoly.sub pb pa).isStrictlyPos

theorem eqBivUnsat_sound (a b : Term 1) (h : eqBivUnsat a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [eqBivUnsat, Bool.or_eq_true] at h
  intro heq
  rcases h with h1 | h2
  · have hpos := BivPoly.eval_pos_of_isStrictlyPos _ h1 x y
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hpos
    omega
  · have hpos := BivPoly.eval_pos_of_isStrictlyPos _ h2 x y
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hpos
    omega

/-- Decider 6: proves `∀ m, ¬ Sat φ m` when `φ = ∃y. a = b` (or a conjunction
    with such an equation) and `eqBivUnsat a b = true`. Non-recursive on `Formula`
    so it reduces directly in Lean's kernel. -/
def decidePolyPos : Formula 0 → Bool
  | .ex (.eq a b) => eqBivUnsat a b
  | .ex (.and (.eq a b) (.eq c d)) => eqBivUnsat a b || eqBivUnsat c d
  | .ex (.and (.eq a b) _) => eqBivUnsat a b
  | .ex (.and _ (.eq c d)) => eqBivUnsat c d
  | _ => false

theorem decidePolyPos_sound (φ : Formula 0) (h : decidePolyPos φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  match φ with
  | .ex (.eq a b) =>
    intro m ⟨⟨y, hy⟩, _⟩
    exact eqBivUnsat_sound a b h m y hy
  | .ex (.and (.eq a b) (.eq c d)) =>
    simp only [decidePolyPos, Bool.or_eq_true] at h
    intro m ⟨⟨y, hy1, hy2⟩, _⟩
    rcases h with h1 | h2
    · exact eqBivUnsat_sound a b h1 m y hy1
    · exact eqBivUnsat_sound c d h2 m y hy2
  | .ex (.and (.eq a b) (.not _)) | .ex (.and (.eq a b) (.and _ _)) | .ex (.and (.eq a b) (.ex _)) =>
    intro m ⟨⟨y, hy1, _⟩, _⟩
    exact eqBivUnsat_sound a b h m y hy1
  | .ex (.and (.not _) (.eq c d)) | .ex (.and (.and _ _) (.eq c d)) | .ex (.and (.ex _) (.eq c d)) =>
    intro m ⟨⟨y, _, hy2⟩, _⟩
    exact eqBivUnsat_sound c d h m y hy2
  | .ex (.not _) | .ex (.ex _)
  | .ex (.and (.not _) (.not _)) | .ex (.and (.not _) (.and _ _)) | .ex (.and (.not _) (.ex _))
  | .ex (.and (.and _ _) (.not _)) | .ex (.and (.and _ _) (.and _ _)) | .ex (.and (.and _ _) (.ex _))
  | .ex (.and (.ex _) (.not _)) | .ex (.and (.ex _) (.and _ _)) | .ex (.and (.ex _) (.ex _))
  | .eq _ _ | .not _ | .and _ _ =>
    simp [decidePolyPos] at h

end RayoFOA
