/-!
# Generalized Diophantine Premises for Size 14 (`Rayo_FOA(14)` and `Mayo_FOA(14)`)

After general deciders (`Size14Extra.lean`), per-chunk pipelines, and 634 individual
kernel-verified holdout proofs (`Chunk1`–`Chunk8`, `Chunk5CurvesA`, `Chunk5CurvesQR`),
every single AST size-14 formula is unconditionally settled **except** for 36 holdouts
in `Chunk5` (`ex(eq)`), which reduce (up to `x ↔ y` swap and linear shifts) to **15**
distinct, non-singular, genus-1 elliptic curves (all verified by SageMath's
`EllipticCurve.integral_points` to have no natural-number solutions).

This file packages those 15 curves purely over `Nat` (with no subtraction or `Int` casts)
as a `sorry`-free structure `Size14DiophantineHypotheses`.
-/

namespace RayoFOA

/-- The 15 irreducible genus-1 Diophantine non-existence premises remaining for Size 14.
    Together they cover the final 36 holdouts in `Chunk5Proofs.lean`. -/
structure Size14DiophantineHypotheses : Prop where
  -- Group 1: Pure Mordell Curves (`j = 0`, 3 curves / 6 holdouts)
  /-- `x^2 + x + 3 ≠ y^3` (rank 0, 2 holdouts). -/
  h_mordell_8 : ∀ x y : Nat, x^2 + x + 3 ≠ y^3
  /-- `(x + 1)^2 + 1 ≠ y^3` (Euler 1738, rank 0, 2 holdouts). -/
  h_mordell_9 : ∀ x y : Nat, (x + 1)^2 + 1 ≠ y^3
  /-- `2*x^2 + 2*x ≠ y^3 + 1` (rank 1, 2 holdouts). -/
  h_mordell_17 : ∀ x y : Nat, 2*x^2 + 2*x ≠ y^3 + 1

  -- Group 2: Factored & `j = 1728` / `j = 128` Elliptic Curves (4 curves / 10 holdouts)
  /-- `(x + 1)^2 ≠ y^3 + 2*y` (`j = 1728`, rank 0, 2 holdouts). -/
  h_ell_10 : ∀ x y : Nat, (x + 1)^2 ≠ y^3 + 2*y
  /-- `x^2 ≠ y^3 + 2*y^2 + y + 2` (`(y + 2)(y^2 + 1)`, rank 0, 4 holdouts). -/
  h_ell_1 : ∀ x y : Nat, x^2 ≠ y^3 + 2*y^2 + y + 2
  /-- `x^2 ≠ y^3 + 2*y^2 + 3*y + 2` (`(y + 1)(y^2 + y + 2)`, rank 0, 2 holdouts). -/
  h_ell_4 : ∀ x y : Nat, x^2 ≠ y^3 + 2*y^2 + 3*y + 2
  /-- `2*x^2 ≠ y^3 + y^2 + y + 1` (`j = 128`, rank 0, 2 holdouts). -/
  h_ell_16 : ∀ x y : Nat, 2*x^2 ≠ y^3 + y^2 + y + 1

  -- Group 3: General Weierstrass Elliptic Curves (8 curves / 20 holdouts)
  /-- `x^2 + x ≠ y^3 + 2*y^2 + 1` (rank 1, 4 holdouts). -/
  h_ell_2 : ∀ x y : Nat, x^2 + x ≠ y^3 + 2*y^2 + 1
  /-- `x^2 ≠ y^3 + 2*y^2 + 2*y + 2` (rank 1, 2 holdouts). -/
  h_ell_5 : ∀ x y : Nat, x^2 ≠ y^3 + 2*y^2 + 2*y + 2
  /-- `x^2 ≠ y^3 + 2*y^2 + y + 3` (rank 1, 2 holdouts). -/
  h_ell_6 : ∀ x y : Nat, x^2 ≠ y^3 + 2*y^2 + y + 3
  /-- `x^2 ≠ y^3 + y^2 + 2*y + 3` (rank 1, 2 holdouts). -/
  h_ell_7 : ∀ x y : Nat, x^2 ≠ y^3 + y^2 + 2*y + 3
  /-- `x^2 ≠ x*y + x + y^3 + y^2 + y + 1` (rank 0, 2 holdouts). -/
  h_ell_11 : ∀ x y : Nat, x^2 ≠ x*y + x + y^3 + y^2 + y + 1
  /-- `u^2 + 2*y ≠ 4*y^3 + y^2 + 5` (unifies `x^2 - xy + x = y^3 + 1` and `x^2 + xy + x = y^3 - y + 1`, rank 1, 4 holdouts). -/
  h_ell_12_14 : ∀ u y : Nat, u^2 + 2*y ≠ 4*y^3 + y^2 + 5
  /-- `x^2 + x*y + x ≠ y^3 + 1` (rank 0, 2 holdouts). -/
  h_ell_13 : ∀ x y : Nat, x^2 + x*y + x ≠ y^3 + 1
  /-- `x^2 + x*y + x + y + 1 ≠ y^3` (rank 0, 2 holdouts). -/
  h_ell_15 : ∀ x y : Nat, x^2 + x*y + x + y + 1 ≠ y^3

end RayoFOA
