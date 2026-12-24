/-!
# Generalized Diophantine Premises for Size 14 (`Rayo_FOA(14)` and `Mayo_FOA(14)`)

After general deciders (`Size14Extra.lean`), per-chunk pipelines, and 640 individual
kernel-verified holdout proofs (`Chunk1`–`Chunk8`, `Chunk5CurvesA`, `Chunk5CurvesQR`, `Chunk5Rank0`),
every single AST size-14 formula is unconditionally settled **except** for 30 holdouts
in `Chunk5` (`ex(eq)`), which reduce (up to `x ↔ y` swap and linear shifts) to **12**
distinct, non-singular, genus-1 elliptic curves (all verified by SageMath's
`EllipticCurve.integral_points` to have no natural-number solutions).

This file packages those 12 curves purely over `Nat` (with no subtraction or `Int` casts)
as a `sorry`-free structure `Size14DiophantineHypotheses`.
-/

namespace RayoFOA

/-- The 12 irreducible genus-1 Diophantine non-existence premises remaining for Size 14.
    Together they cover the final 30 holdouts in `Chunk5Proofs.lean`. -/
structure Size14DiophantineHypotheses : Prop where
  -- Group 1: Pure Mordell Curve (`j = 0`, 1 curve / 2 holdouts)
  /-- `2*x^2 + 2*x ≠ y^3 + 1` (rank 1, 2 holdouts). -/
  h_mordell_17 : ∀ x y : Nat, 2*x^2 + 2*x ≠ y^3 + 1

  -- Group 2: Factored & `j = 128` Elliptic Curves (3 curves / 8 holdouts)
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
