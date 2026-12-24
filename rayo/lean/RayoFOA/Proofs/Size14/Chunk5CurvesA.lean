import RayoFOA.Proofs.Size14.Chunk5Helpers

/-!
# Size 14 Chunk 5 Provable Curve Lemmas (Groups A, B, C, E — 0 `sorry`)

Proves 41 unique Diophantine equations (covering 107 holdouts in `Chunk5Proofs.lean`,
plus `champ14Mayo` = 108 holdouts total):
- **Group A** (11 unique, 25 holdouts): square-discriminant conics via `no_sq_between_int`
- **Group B** (20 unique, 58 holdouts): quadratic/cubic sandwiches and elementary factorizations
- **Group C** (7 unique, 18 holdouts): Mordell & coprime-factor squares/cubes
- **Group E** (3 unique, 6 holdouts): Pell `u^2 - 3v^2 = c` infinite descent `(7u - 12v, 7v - 4u)`
-/

namespace RayoFOA

/-! ## Group A: Square-Discriminant Conics (11 unique, 25 holdouts) -/

theorem curve_A11 (x y : ℕ) (h : (x : ℤ)^2 - x*y + x - 2*y^2 - 1 = 0) : False := by
  have hsq : (2*(x:ℤ) - y + 1) * (2*x - y + 1) = 9*(y:ℤ)^2 - 2*y + 5 := by linear_combination 4 * h
  match y with
  | 0 => norm_num at hsq; exact no_sq_between_int 2 5 (2*x + 1) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 1 => norm_num at hsq; exact no_sq_between_int 3 12 (2*x) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 2 => norm_num at hsq; exact no_sq_between_int 6 37 (2*x - 1) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | k + 3 =>
    exact no_sq_between_int (3*(k + 3) - 1) (9*((k:ℤ) + 3)^2 - 2*(k + 3) + 5) (2*x - (k + 3) + 1)
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A12 (x y : ℕ) (h : (x : ℤ)^2 - x*y + 2*x - 2*y^2 + 1 = 0) : False := by
  have hsq : (2*(x:ℤ) - y + 2) * (2*x - y + 2) = 9*(y:ℤ)^2 - 4*y := by linear_combination 4 * h
  match y with
  | 0 => norm_num at h; nlinarith
  | k + 1 =>
    exact no_sq_between_int (3*(k + 1) - 1) (9*((k:ℤ)+1)^2 - 4*(k+1)) (2*x - (k+1) + 2)
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A23 (x y : ℕ) (h : (x : ℤ)^2 - 4*y^2 - 2*y + 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | k + 1 =>
    exact no_sq_between_int (2*(k + 1)) (4*((k:ℤ)+1)^2 + 2*(k+1) - 1) x
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at h; linear_combination h)

theorem curve_A46 (x y : ℕ) (h : (x : ℤ)^2 - x*y - x - 2*y^2 - 3*y - 1 = 0) : False := by
  have hsq : (2*(x:ℤ) - y - 1) * (2*x - y - 1) = 9*(y:ℤ)^2 + 14*y + 5 := by linear_combination 4 * h
  exact no_sq_between_int (3*y + 2) (9*(y:ℤ)^2 + 14*y + 5) (2*x - y - 1)
    (by omega) (by nlinarith) (by nlinarith) hsq

theorem curve_A47 (x y : ℕ) (h : (x : ℤ)^2 - x*y - x - 2*y^2 - 2*y - 1 = 0) : False := by
  have hsq : (2*(x:ℤ) - y - 1) * (2*x - y - 1) = 9*(y:ℤ)^2 + 10*y + 5 := by linear_combination 4 * h
  match y with
  | 0 => norm_num at hsq; exact no_sq_between_int 2 5 (2*x - 1) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 1 => norm_num at hsq; exact no_sq_between_int 4 24 (2*x - 2) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | k + 2 =>
    exact no_sq_between_int (3*(k + 2) + 1) (9*((k:ℤ)+2)^2 + 10*(k+2) + 5) (2*x - (k+2) - 1)
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A50 (x y : ℕ) (h : (x : ℤ)^2 + x*y - 2*y^2 - 2*y + 1 = 0) : False := by
  have hsq : (2*(x:ℤ) + y) * (2*x + y) = 9*(y:ℤ)^2 + 8*y - 4 := by linear_combination 4 * h
  match y with
  | 0 => norm_num at h; nlinarith
  | 1 => norm_num at hsq; exact no_sq_between_int 3 13 (2*x + 1) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 2 => norm_num at hsq; exact no_sq_between_int 6 48 (2*x + 2) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | k + 3 =>
    exact no_sq_between_int (3*(k + 3) + 1) (9*((k:ℤ)+3)^2 + 8*(k+3) - 4) (2*x + (k+3))
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A51 (x y : ℕ) (h : (x : ℤ)^2 + x*y + x - 2*y^2 + 1 = 0) : False := by
  have hsq : (2*(x:ℤ) + y + 1) * (2*x + y + 1) = 9*(y:ℤ)^2 + 2*y - 3 := by linear_combination 4 * h
  match y with
  | 0 => norm_num at h; nlinarith
  | 1 => norm_num at hsq; exact no_sq_between_int 2 8 (2*x + 2) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 2 => norm_num at hsq; exact no_sq_between_int 6 37 (2*x + 3) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | k + 3 =>
    exact no_sq_between_int (3*(k + 3)) (9*((k:ℤ)+3)^2 + 2*(k+3) - 3) (2*x + (k+3) + 1)
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A52 (x y : ℕ) (h : (x : ℤ)^2 + x*y + x - 2*y^2 + y - 1 = 0) : False := by
  have hsq : (2*(x:ℤ) + y + 1) * (2*x + y + 1) = 9*(y:ℤ)^2 - 2*y + 5 := by linear_combination 4 * h
  match y with
  | 0 => norm_num at hsq; exact no_sq_between_int 2 5 (2*x + 1) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 1 => norm_num at hsq; exact no_sq_between_int 3 12 (2*x + 2) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | 2 => norm_num at hsq; exact no_sq_between_int 6 37 (2*x + 3) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | k + 3 =>
    exact no_sq_between_int (3*(k + 3) - 1) (9*((k:ℤ)+3)^2 - 2*(k+3) + 5) (2*x + (k+3) + 1)
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A62 (x y : ℕ) (h : 2*(x : ℤ)^2 - 2*y^2 - 3*y - 1 = 0) : False := by
  have hsq : (4*(x:ℤ)) * (4*x) = 16*(y:ℤ)^2 + 24*y + 8 := by linear_combination 8 * h
  exact no_sq_between_int (4*y + 2) (16*(y:ℤ)^2 + 24*y + 8) (4*x)
    (by omega) (by nlinarith) (by nlinarith) hsq

theorem curve_A63 (x y : ℕ) (h : 2*(x : ℤ)^2 - 2*y^2 - y - 1 = 0) : False := by
  have hsq : (4*(x:ℤ)) * (4*x) = 16*(y:ℤ)^2 + 8*y + 8 := by linear_combination 8 * h
  match y with
  | 0 => norm_num at hsq; exact no_sq_between_int 2 8 (4*x) (by omega) (by omega) (by omega) (by linear_combination hsq)
  | k + 1 =>
    exact no_sq_between_int (4*(k + 1) + 1) (16*((k:ℤ)+1)^2 + 8*(k+1) + 8) (4*x)
      (by omega) (by nlinarith) (by nlinarith) (by push_cast at hsq; linear_combination hsq)

theorem curve_A70 (x y : ℕ) (h : (x : ℤ)^2 - x - y^2 - 2*y - 1 = 0) : False := by
  have hsq : (2*(x:ℤ) - 1) * (2*x - 1) = 4*(y:ℤ)^2 + 8*y + 5 := by linear_combination 4 * h
  exact no_sq_between_int (2*y + 2) (4*(y:ℤ)^2 + 8*y + 5) (2*x - 1)
    (by omega) (by nlinarith) (by nlinarith) hsq

/-! ## Group B: Quadratic/Cubic Sandwiches & Factorizations (20 unique, 58 holdouts) -/

theorem curve_B2 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + x - y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 - 1 ∨ (k + 2)^2 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B14 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 - y^2 + y + 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 ∨ (x : ℤ) = (k + 2)^2 + 1 ∨ (k + 2)^2 + 2 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B15 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + x + y + 1 = 0) : False := by
  match y with
  | 0 | 1 => norm_num at h; nlinarith
  | 2 => norm_num at h; have : x ≤ 1 ∨ x = 2 ∨ 3 ≤ x := by omega
         rcases this with hx | rfl | hx <;> norm_num at h <;> nlinarith
  | k + 3 =>
    have hsp : (x : ℤ) = 0 ∨ (1 ≤ (x : ℤ) ∧ (x : ℤ) ≤ (k + 3)^2 - 2) ∨ (k + 3)^2 - 1 ≤ (x : ℤ) := by omega
    rcases hsp with hx | ⟨h1, h2⟩ | hx <;> push_cast at h <;> nlinarith

theorem curve_B16 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + x - y^3 - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 + (k + 2) - 2 ∨ (k + 2)^2 + (k + 2) - 1 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B17 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + 2*x + y + 1 = 0) : False := by
  match y with
  | 0 | 1 | 2 => norm_num at h; nlinarith
  | k + 3 =>
    have hsp : (x : ℤ) = 0 ∨ (1 ≤ (x : ℤ) ∧ (x : ℤ) ≤ (k + 3)^2 - 3) ∨ (k + 3)^2 - 2 ≤ (x : ℤ) := by omega
    rcases hsp with hx | ⟨h1, h2⟩ | hx <;> push_cast at h <;> nlinarith

theorem curve_B18 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + 2*x - 2*y^2 + 1 = 0) : False := by
  have hfac : ((x : ℤ) + 2) * (x - y^2) = -1 := by linear_combination h
  have : (x : ℤ) - y^2 ≤ -1 ∨ 0 ≤ (x : ℤ) - y^2 := by omega
  rcases this with h1 | h2 <;> nlinarith

theorem curve_B19 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + 4*x + 3 = 0) : False := by
  match y with
  | 0 | 1 | 2 => norm_num at h; nlinarith
  | 3 => norm_num at h; have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ 5 ≤ x := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | hx
         · norm_num at h
         · norm_num at h
         · norm_num at h
         · norm_num at h
         · norm_num at h
         · nlinarith
  | k + 4 =>
    have hsp : (x : ℤ) = 0 ∨ (1 ≤ (x : ℤ) ∧ (x : ℤ) ≤ (k + 4)^2 - 5) ∨ (k + 4)^2 - 4 ≤ (x : ℤ) := by omega
    rcases hsp with hx | ⟨h1, h2⟩ | hx <;> push_cast at h
    · nlinarith
    · have hk : (16 : ℤ) ≤ ((k : ℤ) + 4)^2 := by have : (0 : ℤ) ≤ k := Nat.cast_nonneg k; nlinarith
      have hmul : ((x : ℤ) - 1) * (((k : ℤ) + 4)^2 - 5 - x) ≥ 0 := mul_nonneg (by omega) (by omega)
      nlinarith
    · nlinarith

theorem curve_B20 (x y : ℕ) (h : (x : ℤ)^2*y - x*y^2 - x - y^2 - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | k + 1 =>
    have hsp : (x : ℤ) ≤ (k + 1) ∨ (x : ℤ) = (k + 1) + 1 ∨ (k + 1) + 2 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx | hx <;> push_cast at h
    · have : (x : ℤ) * ((k : ℤ) + 1) * (x - (k + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by omega) (by omega)) (by omega)
      nlinarith
    · rw [hx] at h; nlinarith
    · have h1 : ((x : ℤ) - ((k : ℤ) + 1 + 2)) * ((k : ℤ) + 1) ≥ 0 := mul_nonneg (by omega) (by omega)
      have h2 : ((x : ℤ) - ((k : ℤ) + 1 + 2)) * (x - (k + 1)) ≥ 0 := mul_nonneg (by omega) (by omega)
      have h3 : (x : ℤ) * ((x : ℤ) * (k + 1) - (k + 1)^2 - 1) ≥ ((k : ℤ) + 3) * (2*(k + 1) - 1) := by
        have ha : (x : ℤ) * (k + 1) - (k + 1)^2 - 1 ≥ 2*(k + 1) - 1 := by nlinarith
        nlinarith
      nlinarith

theorem curve_B21 (x y : ℕ) (h : 2*(x : ℤ)*y + 2*x - y^3 - 1 = 0) : False := by
  have hfac : ((y : ℤ) + 1) * (2*x - (y^2 - y + 1)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · omega
  · have hy2 : (y : ℤ) % 2 = 0 ∨ (y : ℤ) % 2 = 1 := by omega
    rcases hy2 with hy | hy
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (y : ℤ) = 2 * k := ⟨(y : ℤ) / 2, by omega⟩
      rw [hk] at h2; ring_nf at h2; omega
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (y : ℤ) = 2 * k + 1 := ⟨(y : ℤ) / 2, by omega⟩
      rw [hk] at h2; ring_nf at h2; omega

theorem curve_B22 (x y : ℕ) (h : (x : ℤ)*y^2 + x - y^3 + y^2 + 1 = 0) : False := by
  match y with
  | 0 | 1 => norm_num at h; nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2) - 2 ∨ (k + 2) - 1 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B56 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 - y^3 - y + 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 + (k + 2) - 1 ∨ (k + 2)^2 + (k + 2) ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B57 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 - x - y^2 + y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 2 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 + 1 ∨ (x : ℤ) = (k + 2)^2 + 2 ∨ (k + 2)^2 + 3 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B58 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + x - y^2 - y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 ∨ (x : ℤ) = (k + 2)^2 + 1 ∨ (k + 2)^2 + 2 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B59 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 + 2*x - y^2 - y + 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 - 1 ∨ (x : ℤ) = (k + 2)^2 ∨ (k + 2)^2 + 1 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B60 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 - x*y - 2*y + 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 2 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 + (k + 2) ∨ (k + 2)^2 + (k + 2) + 1 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B61 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 - x*y + 2*x - y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : (x : ℤ) ≤ (k + 2)^2 + (k + 2) - 2 ∨ (k + 2)^2 + (k + 2) - 1 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B66 (x y : ℕ) (h : 2*(x : ℤ)^2 - x*y^2 - y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | 2 => norm_num at h; rcases le_or_gt x 2 with hx | hx <;> nlinarith
  | k + 3 =>
    have hsp : 2*(x : ℤ) ≤ (k + 3)^2 ∨ 2*(x : ℤ) ≥ (k + 3)^2 + 1 := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B67 (x y : ℕ) (h : 2*(x : ℤ)^2 - x*y^2 - x*y - y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 0 with hx | hx <;> nlinarith
  | 1 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 2 =>
    have hsp : 2*(x : ℤ) ≤ (k + 2)^2 + (k + 2) ∨ 2*(x : ℤ) ≥ (k + 2)^2 + (k + 2) + 1 := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

theorem curve_B68 (x y : ℕ) (h : (x : ℤ)^3 - y^3 - 2 = 0) : False := by
  have hfac : ((x : ℤ) - y) * ((x : ℤ)^2 + x*y + y^2) = 2 := by linear_combination h
  have hsp : (x : ℤ) ≤ y ∨ (x : ℤ) = y + 1 ∨ y + 2 ≤ (x : ℤ) := by omega
  rcases hsp with hx | hx | hx
  · have : ((x : ℤ) - y) * ((x : ℤ)^2 + x*y + y^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by nlinarith)
    omega
  · rw [hx] at hfac
    match y with
    | 0 => norm_num at hfac
    | k + 1 => push_cast at hfac; nlinarith
  · have h1 : (4 : ℤ) ≤ (x : ℤ)^2 + x * y + y^2 := by nlinarith
    nlinarith

theorem curve_B71 (x y : ℕ) (h : (x : ℤ)^2 - x*y^2 - x - y^3 - y^2 - y - 1 = 0) : False := by
  match y with
  | 0 => norm_num at h; rcases le_or_gt x 1 with hx | hx <;> nlinarith
  | k + 1 =>
    have hsp : (x : ℤ) ≤ (k + 1)^2 + (k + 1) + 1 ∨ (k + 1)^2 + (k + 1) + 2 ≤ (x : ℤ) := by omega
    rcases hsp with hx | hx <;> push_cast at h <;> nlinarith

/-! ## Group C: Mordell & Coprime-Factor Square/Cube Proofs (7 unique, 18 holdouts) -/

theorem curve_C9 (x y : ℕ) (h : (x : ℤ)^2 + 2*x - y^3 - 1 = 0) : False :=
  square_ne_cube_add_two ⟨x + 1, y, by zify; linear_combination h⟩

theorem curve_C25 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 2 = 0) : False :=
  square_ne_cube_add_two ⟨x, y, by zify; linear_combination h⟩

theorem curve_C10 (x y : ℕ) (h : (x : ℤ)^2 + 2*x - y^3 - y + 1 = 0) : False := by
  have hnat : y * (y * y + 1) = (x + 1) * (x + 1) := by zify; linear_combination -h
  have hcop : Nat.Coprime y (y * y + 1) :=
    Nat.coprime_of_dvd fun p hpp hp1 hp2 =>
      hpp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hp1 y)).mp hp2)
  obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hnat
  match y with
  | 0 => simp at hnat
  | k + 1 => exact no_sq_between_nat (k + 1) ((k + 1) * (k + 1) + 1) s (by nlinarith) (by nlinarith) hs.symm

/-- #3 (2x): `x^2 - y^3 - 3*y^2 - 4*y - 2 = 0` → `x^2 = (y + 1)^3 + (y + 1)`. -/
theorem curve_C3 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 3*y^2 - 4*y - 2 = 0) : False := by
  have hnat : (y + 1) * ((y + 1) * (y + 1) + 1) = x * x := by zify; linear_combination -h
  have hcop : Nat.Coprime (y + 1) ((y + 1) * (y + 1) + 1) :=
    Nat.coprime_of_dvd fun p hpp hp1 hp2 =>
      hpp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hp1 (y + 1))).mp hp2)
  obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hnat
  exact no_sq_between_nat (y + 1) ((y + 1) * (y + 1) + 1) s (by nlinarith) (by nlinarith) hs.symm

theorem curve_C38 (x y : ℕ) (h : (x : ℤ)^2 + x - y^3 - 3*y^2 - 3*y - 1 = 0) : False := by
  have hnat : x * (x + 1) = (y + 1) * (y + 1) * (y + 1) := by zify; linear_combination h
  have hcop : Nat.Coprime x (x + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_cube hcop hnat
  have hpos : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at hnat
    · exact hx
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h1
    · omega
    · exact h1
  have hs_gt : r + 1 ≤ s := by
    rcases le_or_gt s r with hle | hgt
    · have : s * s * s ≤ r * r * r := Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
      omega
    · omega
  have : (r + 1) * (r + 1) * (r + 1) ≤ s * s * s :=
    Nat.mul_le_mul (Nat.mul_le_mul hs_gt hs_gt) hs_gt
  nlinarith

theorem curve_C41 (x y : ℕ) (h : (x : ℤ)^2 + 2*x - y^3 + y + 1 = 0) : False := by
  match y with
  | 0 | 1 => norm_num at h; nlinarith
  | k + 2 =>
    have hge : 1 ≤ (k + 2) * (k + 2) := by nlinarith
    have hnat : (k + 2) * ((k + 2) * (k + 2) - 1) = (x + 1) * (x + 1) := by
      zify [hge]; push_cast at h; linear_combination -h
    have hcop : Nat.Coprime (k + 2) ((k + 2) * (k + 2) - 1) := by
      have h1 : (k + 2) * (k + 2) - 1 + 1 = (k + 2) * (k + 2) := Nat.sub_add_cancel hge
      exact Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
        have hp3 : p ∣ (k + 2) * (k + 2) := dvd_mul_of_dvd_left hp1 (k + 2)
        rw [← h1] at hp3
        exact hpp.not_dvd_one ((Nat.dvd_add_right hp2).mp hp3)
    obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hnat
    have h1 : (k + 1) * (k + 1) < (k + 2) * (k + 2) - 1 := by zify [hge]; nlinarith
    have h2 : (k + 2) * (k + 2) - 1 < (k + 1 + 1) * (k + 1 + 1) := by zify [hge]; nlinarith
    exact no_sq_between_nat (k + 1) ((k + 2) * (k + 2) - 1) s h1 h2 hs.symm

theorem curve_C42 (x y : ℕ) (h : (x : ℤ)^2 + 2*x - y^3 - y^2 - y + 1 = 0) : False := by
  have hnat : y * (y * y + y + 1) = (x + 1) * (x + 1) := by zify; linear_combination -h
  have hcop : Nat.Coprime y (y * y + y + 1) :=
    Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
      have : p ∣ y * y + y := dvd_add (dvd_mul_of_dvd_left hp1 y) hp1
      exact hpp.not_dvd_one ((Nat.dvd_add_right this).mp hp2)
  obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hnat
  match y with
  | 0 => simp at hnat
  | k + 1 =>
    exact no_sq_between_nat (k + 1) ((k + 1) * (k + 1) + (k + 1) + 1) s (by nlinarith) (by nlinarith) hs.symm

theorem curve_C33 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - y^2 - 3*y - 3 = 0) : False := by
  by_cases hpar : y % 2 = 0
  · have hnat : (y + 1) * (y * y + 3) = x * x := by zify; linear_combination -h
    have hcop : Nat.Coprime (y + 1) (y * y + 3) := by
      exact Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
        have h4 : p ∣ 4 := by
          have : (y + 1) * (y + 1) + 4 = (y * y + 3) + 2 * (y + 1) := by ring
          have hd1 : p ∣ (y + 1) * (y + 1) := dvd_mul_of_dvd_left hp1 (y + 1)
          have hd2 : p ∣ (y * y + 3) + 2 * (y + 1) := dvd_add hp2 (dvd_mul_of_dvd_right hp1 2)
          rw [← this] at hd2
          exact (Nat.dvd_add_right hd1).mp hd2
        have hp2' : p = 2 := by
          have hle := Nat.le_of_dvd (by decide) h4
          have := hpp.two_le
          rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
          · rfl
          · omega
          · exact absurd hpp (by decide)
        subst hp2'; omega
    obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hnat
    match y with
    | 0 => exact no_sq_between_nat 1 3 s (by omega) (by omega) hs.symm
    | 1 => omega
    | k + 2 =>
      exact no_sq_between_nat (k + 2) ((k + 2) * (k + 2) + 3) s (by nlinarith) (by nlinarith) hs.symm
  · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
    have hx_even : 2 ∣ x := by
      have hx2 : 2 ∣ x * x := by
        have : (x : ℤ) * x = 4 * ((2*(k:ℤ) + 2) * (k^2 + k + 1)) := by push_cast at h; linear_combination h
        have hnat' : x * x = 2 * (2 * ((2 * k + 2) * (k * k + k + 1))) := by zify; linear_combination this
        exact ⟨_, hnat'⟩
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp hx2 |>.elim id id
    obtain ⟨x', rfl⟩ := hx_even
    have hnat : (2 * k + 2) * (k * k + k + 1) = x' * x' := by
      have h4 : 4 * ((2 * k + 2) * (k * k + k + 1)) = 4 * (x' * x') := by
        zify; push_cast at h; linear_combination -h
      omega
    have hcop : Nat.Coprime (2 * k + 2) (k * k + k + 1) := by
      exact Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
        have h2 : p ∣ 2 := by
          have : 2 * (k * k + k + 1) = k * (2 * k + 2) + 2 := by ring
          have hd1 : p ∣ 2 * (k * k + k + 1) := dvd_mul_of_dvd_right hp2 2
          have hd2 : p ∣ k * (2 * k + 2) := dvd_mul_of_dvd_right hp1 k
          rw [this] at hd1
          exact (Nat.dvd_add_right hd2).mp hd1
        have hp2' : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2
        subst hp2'
        have : (k * k + k + 1) % 2 = 1 := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · ring_nf; omega
          · ring_nf; omega
        omega
    obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hnat
    match k with
    | 0 => simp at hnat; exact no_sq_between_nat 1 2 x' (by omega) (by omega) hnat.symm
    | m + 1 =>
      exact no_sq_between_nat (m + 1) ((m + 1) * (m + 1) + (m + 1) + 1) s (by nlinarith) (by nlinarith) hs.symm

/-! ## Group E: Pell `u^2 - 3v^2 = c` Infinite Descent (3 unique, 6 holdouts) -/

private theorem pell3_1_mod6_4 : ∀ v u : ℕ, (u : ℤ)^2 - 3*(v : ℤ)^2 = 1 → u % 6 = 4 → False := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro u h hu
    match v with
    | 0 => norm_num at h; have : u = 1 := by nlinarith
           omega
    | 1 => norm_num at h; have : u = 2 := by nlinarith
           omega
    | 2 => norm_num at h; exact no_sq_between_nat 3 13 u (by omega) (by omega) (by zify; linear_combination h)
    | 3 => norm_num at h; exact no_sq_between_nat 5 28 u (by omega) (by omega) (by zify; linear_combination h)
    | 4 => norm_num at h; have : u = 7 := by nlinarith
           omega
    | v' + 5 =>
      have hu_lt : 4 * (u : ℤ) < 7 * ((v' : ℤ) + 5) := by
        have hdiff : (7 * ((v' : ℤ) + 5))^2 - (4 * (u : ℤ))^2 = ((v' : ℤ) + 5)^2 - 16 := by
          push_cast at h; linear_combination -16 * h
        nlinarith
      have hv_lt : 7 * ((v' : ℤ) + 5) - 4 * u < (v' : ℤ) + 5 := by
        have hsq : (4 * (u : ℤ))^2 > (6 * ((v' : ℤ) + 5))^2 := by push_cast at h; nlinarith
        nlinarith
      have hu'_pos : 0 < 7 * (u : ℤ) - 12 * ((v' : ℤ) + 5) := by
        have hsq : (7 * (u : ℤ))^2 > (12 * ((v' : ℤ) + 5))^2 := by push_cast at h; nlinarith
        nlinarith
      set u1 : ℕ := (7 * (u : ℤ) - 12 * ((v' : ℤ) + 5)).toNat
      set v1 : ℕ := (7 * ((v' : ℤ) + 5) - 4 * u).toNat
      have hu1 : (u1 : ℤ) = 7 * u - 12 * ((v' : ℤ) + 5) := Int.toNat_of_nonneg (by omega)
      have hv1 : (v1 : ℤ) = 7 * ((v' : ℤ) + 5) - 4 * u := Int.toNat_of_nonneg (by omega)
      have h1 : (u1 : ℤ)^2 - 3*(v1 : ℤ)^2 = 1 := by
        rw [hu1, hv1]; push_cast at h; linear_combination h
      have hu1_mod : u1 % 6 = 4 := by omega
      exact ih v1 (by omega) u1 h1 hu1_mod

private theorem pell3_13_mod6 : ∀ v u : ℕ, (u : ℤ)^2 - 3*(v : ℤ)^2 = 13 →
    (u % 6 = 1 ∧ v % 2 = 0) ∨ (u % 6 = 2 ∧ v % 2 = 1) → False := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro u h hmod
    by_cases hv : v ≤ 14
    · interval_cases v <;> norm_num at h
      · exact no_sq_between_nat 3 13 u (by omega) (by omega) (by zify; linear_combination h)
      · have : u = 4 := by nlinarith
        omega
      · have : u = 5 := by nlinarith
        omega
      · exact no_sq_between_nat 6 40 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 7 61 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 9 88 u (by omega) (by omega) (by zify; linear_combination h)
      · have : u = 11 := by nlinarith
        omega
      · exact no_sq_between_nat 12 160 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 14 205 u (by omega) (by omega) (by zify; linear_combination h)
      · have : u = 16 := by nlinarith
        omega
      · exact no_sq_between_nat 17 313 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 19 376 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 21 445 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 22 520 u (by omega) (by omega) (by zify; linear_combination h)
      · exact no_sq_between_nat 24 601 u (by omega) (by omega) (by zify; linear_combination h)
    · have hv15 : 15 ≤ v := by omega
      have hu_lt : 4 * (u : ℤ) < 7 * v := by
        have hsq : (4 * (u : ℤ))^2 < (7 * (v : ℤ))^2 := by nlinarith
        nlinarith
      have hv_lt : 7 * (v : ℤ) - 4 * u < v := by
        have hsq : (4 * (u : ℤ))^2 > (6 * (v : ℤ))^2 := by nlinarith
        nlinarith
      have hu'_pos : 0 < 7 * (u : ℤ) - 12 * v := by
        have hsq : (7 * (u : ℤ))^2 > (12 * (v : ℤ))^2 := by nlinarith
        nlinarith
      set u1 : ℕ := (7 * (u : ℤ) - 12 * v).toNat
      set v1 : ℕ := (7 * (v : ℤ) - 4 * u).toNat
      have hu1 : (u1 : ℤ) = 7 * u - 12 * v := Int.toNat_of_nonneg (by omega)
      have hv1 : (v1 : ℤ) = 7 * v - 4 * u := Int.toNat_of_nonneg (by omega)
      have h1 : (u1 : ℤ)^2 - 3*(v1 : ℤ)^2 = 13 := by rw [hu1, hv1]; linear_combination h
      have hmod1 : (u1 % 6 = 1 ∧ v1 % 2 = 0) ∨ (u1 % 6 = 2 ∧ v1 % 2 = 1) := by
        rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; omega
        · right; omega
      exact ih v1 (by omega) u1 h1 hmod1

theorem curve_E24 (x y : ℕ) (h : (x : ℤ)^2 - 3*y^2 - y + 1 = 0) : False :=
  pell3_13_mod6 (2 * x) (6 * y + 1) (by push_cast; linear_combination -12 * h) (Or.inl ⟨by omega, by omega⟩)

theorem curve_E43 (x y : ℕ) (h : (x : ℤ)^2 - 2*x*y - x - 2*y^2 - 3*y - 1 = 0) : False := by
  have h1 : (6*(y:ℤ) + 4)^2 - 3*(2*(x:ℤ) - 2*y - 1)^2 = 1 := by linear_combination -12 * h
  set v : ℕ := (2*(x:ℤ) - 2*y - 1).natAbs
  have hv : (v : ℤ)^2 = (2*(x:ℤ) - 2*y - 1)^2 := by simp [v]
  exact pell3_1_mod6_4 v (6 * y + 4) (by push_cast; rw [hv]; exact h1) (by omega)

theorem curve_E44 (x y : ℕ) (h : (x : ℤ)^2 - 2*x*y - x - 2*y^2 - y + 1 = 0) : False := by
  have h1 : (6*(y:ℤ) + 2)^2 - 3*(2*(x:ℤ) - 2*y - 1)^2 = 13 := by linear_combination -12 * h
  set v : ℕ := (2*(x:ℤ) - 2*y - 1).natAbs
  have hv : (v : ℤ)^2 = (2*(x:ℤ) - 2*y - 1)^2 := by simp [v]
  have hv_odd : v % 2 = 1 := by
    have : ((2*(x:ℤ) - 2*y - 1).natAbs : ℤ) % 2 = 1 := by
      rcases le_or_gt 0 (2*(x:ℤ) - 2*y - 1) with hge | hlt
      · rw [Int.natAbs_of_nonneg hge]; omega
      · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; omega
    omega
  exact pell3_13_mod6 v (6 * y + 2) (by push_cast; rw [hv]; exact h1) (Or.inr ⟨by omega, hv_odd⟩)

end RayoFOA
