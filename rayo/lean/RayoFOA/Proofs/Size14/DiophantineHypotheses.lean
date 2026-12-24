import Mathlib.Data.Int.Basic

/-!
# Generalized Diophantine Premises for Size 14 (`Rayo_FOA(14)` and `Mayo_FOA(14)`)

After general deciders (`Size14Extra.lean`), per-chunk pipelines, and 634 individual
kernel-verified holdout proofs (`Chunk1`–`Chunk8`, `Chunk5CurvesA`, `Chunk5CurvesQR`),
every single AST size-14 formula is unconditionally settled **except** for 36 holdouts
in `Chunk5` (`ex(eq)`), which reduce (up to `x ↔ y` swap and linear shifts) to **15**
distinct, non-singular, genus-1 elliptic curves with no natural-number solutions found
up to `y = 20,000`.

This file packages those 15 curves as a clean, `sorry`-free structure
`Size14DiophantineHypotheses` so that `Chunk5Proofs.lean` and `Size14.lean` have
**zero `sorry`** and depend explicitly only on these 15 elliptic-curve statements.
-/

namespace RayoFOA

/-- The 15 irreducible genus-1 Diophantine non-existence premises remaining for Size 14.
    Together they cover the final 36 holdouts in `Chunk5Proofs.lean`. -/
structure Size14DiophantineHypotheses : Prop where
  -- ### Group 1: Pure Mordell Curves (`j = 0`, 3 curves / 6 holdouts)
  /-- `(2x + 1)^2 = 4y^3 - 11` (`x^2 + x = y^3 - 3`, 2 holdouts). -/
  h_mordell_8 : ∀ x y : ℕ, (x : ℤ)^2 + x ≠ y^3 - 3
  /-- `(x + 1)^2 = y^3 - 1` (Euler 1738: only integer solution is `y = 1, x = -1`; 2 holdouts). -/
  h_mordell_9 : ∀ x y : ℕ, ((x : ℤ) + 1)^2 ≠ y^3 - 1
  /-- `(2x + 1)^2 = 2y^3 + 3` (`2x^2 + 2x = y^3 + 1`, 2 holdouts). -/
  h_mordell_17 : ∀ x y : ℕ, 2*(x : ℤ)^2 + 2*x ≠ y^3 + 1

  -- ### Group 2: Factored & `j = 1728` / `j = 128` Elliptic Curves (4 curves / 10 holdouts)
  /-- `(x + 1)^2 = y(y^2 + 2)` (`j = 1728`, 2 holdouts). -/
  h_ell_10 : ∀ x y : ℕ, ((x : ℤ) + 1)^2 ≠ y^3 + 2*y
  /-- `x^2 = (y + 2)(y^2 + 1)` (`x^2 = y^3 + 2y^2 + y + 2`, 4 holdouts). -/
  h_ell_1 : ∀ x y : ℕ, (x : ℤ)^2 ≠ y^3 + 2*y^2 + y + 2
  /-- `x^2 = (y + 1)(y^2 + y + 2)` (`x^2 = y^3 + 2y^2 + 3y + 2`, 2 holdouts). -/
  h_ell_4 : ∀ x y : ℕ, (x : ℤ)^2 ≠ y^3 + 2*y^2 + 3*y + 2
  /-- `2x^2 = (y + 1)(y^2 + 1)` (`j = 128`, 2 holdouts). -/
  h_ell_16 : ∀ x y : ℕ, 2*(x : ℤ)^2 ≠ y^3 + y^2 + y + 1

  -- ### Group 3: General Weierstrass Elliptic Curves (8 curves / 20 holdouts)
  /-- `x^2 + x = y^3 + 2y^2 + 1` (`(2x + 1)^2 = 4y^3 + 8y^2 + 5`, 4 holdouts). -/
  h_ell_2 : ∀ x y : ℕ, (x : ℤ)^2 + x ≠ y^3 + 2*y^2 + 1
  /-- `x^2 = y^3 + 2y^2 + 2y + 2` (2 holdouts). -/
  h_ell_5 : ∀ x y : ℕ, (x : ℤ)^2 ≠ y^3 + 2*y^2 + 2*y + 2
  /-- `x^2 = y^3 + 2y^2 + y + 3` (2 holdouts). -/
  h_ell_6 : ∀ x y : ℕ, (x : ℤ)^2 ≠ y^3 + 2*y^2 + y + 3
  /-- `x^2 = y^3 + y^2 + 2y + 3` (2 holdouts). -/
  h_ell_7 : ∀ x y : ℕ, (x : ℤ)^2 ≠ y^3 + y^2 + 2*y + 3
  /-- `x^2 - xy - x = y^3 + y^2 + y + 1` (`(2x - y - 1)^2 = 4y^3 + 5y^2 + 6y + 5`, 2 holdouts). -/
  h_ell_11 : ∀ x y : ℕ, (x : ℤ)^2 - x*y - x ≠ y^3 + y^2 + y + 1
  /-- `u^2 = 4y^3 + y^2 - 2y + 5` (unifies both `x^2 - xy + x = y^3 + 1` and `x^2 + xy + x = y^3 - y + 1`; 4 holdouts). -/
  h_ell_12_14 : ∀ (u : ℤ) (y : ℕ), u^2 ≠ 4*(y : ℤ)^3 + y^2 - 2*y + 5
  /-- `x^2 + xy + x = y^3 + 1` (`(2x + y + 1)^2 = 4y^3 + y^2 + 2y + 5`, 2 holdouts). -/
  h_ell_13 : ∀ x y : ℕ, (x : ℤ)^2 + x*y + x ≠ y^3 + 1
  /-- `x^2 + xy + x = y^3 - y - 1` (`(2x + y + 1)^2 = (y - 1)(4y^2 + 5y + 3)`, 2 holdouts). -/
  h_ell_15 : ∀ x y : ℕ, (x : ℤ)^2 + x*y + x ≠ y^3 - y - 1

end RayoFOA
