import RayoFOA.Proofs.Size14.Chunk5Helpers

/-!
# Size 14 Chunk 5 Quadratic-Reciprocity Elliptic Curve Proofs (12 unique, 40 holdouts, 0 `sorry`)

Each proof factors `U^2 + D` (with `D ∈ {1, 2, -2, 3}`) into `L(y) * Q(y)` and shows
that for every `y : ℕ`, either there is a mod-4 / mod-8 obstruction or one of `L(y), Q(y)`
lies in a forbidden residue class for `no_sq_*_dvd_mod*`.
-/

namespace RayoFOA

private theorem sq_mod4_ne (x : ℤ) (h : x ^ 2 % 4 = 2 ∨ x ^ 2 % 4 = 3) : False := by
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with hx | hx | hx | hx <;>
    rw [sq, Int.mul_emod, hx] at h <;> norm_num at h

private theorem sq_mod8_cases (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
         x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases this with hx | hx | hx | hx | hx | hx | hx | hx <;>
    rw [sq, Int.mul_emod, hx] <;> decide

/-! ## `D = +1` (mod 4, `no_sq_add_1_dvd_mod4`) -/

/-- #1 (8x): `x^2 - y^3 - y^2 - y + 1 = 0` → `x^2 + 1 = y * (y^2 + y + 1)`. -/
theorem curve_QR1 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - y^2 - y + 1 = 0) : False := by
  have hd1 : (y : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 + y + 1, by linear_combination h⟩
  have hd2 : ((y * y + y + 1 : ℕ) : ℤ) ∣ (x : ℤ) * x + 1 := ⟨y, by push_cast; linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · have hm : (x : ℤ) ^ 2 = 64*(q:ℤ)^3 + 16*q^2 + 4*q - 1 := by push_cast at h; linear_combination h
    exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x ((4*q+1)*(4*q+1) + (4*q+1) + 1) (by ring_nf; omega) hd2
  · exact no_sq_add_1_dvd_mod4 x ((4*q+2)*(4*q+2) + (4*q+2) + 1) (by ring_nf; omega) hd2
  · exact no_sq_add_1_dvd_mod4 x (4*q+3) (by omega) hd1

/-- #3 (4x): `x^2 - y^3 - 3*y^2 + 1 = 0` → `x^2 + 1 = y^2 * (y + 3)`. -/
theorem curve_QR3 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 3*y^2 + 1 = 0) : False := by
  have hd1 : ((y + 3 : ℕ) : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2, by push_cast; linear_combination h⟩
  have hd2 : (y : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 + 3*y, by linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · exact no_sq_add_1_dvd_mod4 x (4*q + 3) (by omega) hd1
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+1)^3 + 3*(4*q+1)^2 - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+2)^3 + 3*(4*q+2)^2 - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x (4*q + 3) (by omega) hd2

/-- #6 (4x): `x^2 - y^3 - 2*y^2 - y + 1 = 0` → `x^2 + 1 = (y + 1) * (y^2 + y)`. -/
theorem curve_QR6 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 2*y^2 - y + 1 = 0) : False := by
  have hd : ((y + 1 : ℕ) : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 + y, by push_cast; linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ))^3 + 2*(4*q)^2 + 4*q - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+1)^3 + 2*(4*q+1)^2 + (4*q+1) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x (4*q + 2 + 1) (by omega) hd
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+3)^3 + 2*(4*q+3)^2 + (4*q+3) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))

/-- #7 (4x): `x^2 - y^3 - y^2 - 3 = 0` → `x^2 + 1 = (y + 2) * (y^2 - y + 2)`. -/
theorem curve_QR7 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - y^2 - 3 = 0) : False := by
  have hd : ((y + 2 : ℕ) : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 - y + 2, by push_cast; linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ))^3 + (4*q)^2 + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x (4*q + 1 + 2) (by omega) hd
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+2)^3 + (4*q+2)^2 + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+3)^3 + (4*q+3)^2 + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))

/-- #26 (2x): `x^2 - y^3 - 3*y + 1 = 0` → `x^2 + 1 = y * (y^2 + 3)`. -/
theorem curve_QR26 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 3*y + 1 = 0) : False := by
  have hd1 : (y : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 + 3, by linear_combination h⟩
  have hd2 : ((y * y + 3 : ℕ) : ℤ) ∣ (x : ℤ) * x + 1 := ⟨y, by push_cast; linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ))^3 + 3*(4*q) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+1)^3 + 3*(4*q+1) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x ((4*q+2)*(4*q+2) + 3) (by ring_nf; omega) hd2
  · exact no_sq_add_1_dvd_mod4 x (4*q + 3) (by omega) hd1

/-- #27 (2x): `x^2 - y^3 - y + 3 = 0` → `x^2 + 1 = (y - 1) * (y^2 + y + 2)`. -/
theorem curve_QR27 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - y + 3 = 0) : False := by
  match y with
  | 0 => norm_num at h; nlinarith
  | k + 1 =>
    have hd : (k : ℤ) ∣ (x : ℤ) * x + 1 := ⟨((k : ℤ) + 1)^2 + (k + 1) + 2, by push_cast at h; linear_combination h⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod k 4).symm⟩
    interval_cases r
    · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+1)^3 + (4*q+1) - 3 := by push_cast at h; linear_combination h
      ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
    · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+2)^3 + (4*q+2) - 3 := by push_cast at h; linear_combination h
      ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
    · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+3)^3 + (4*q+3) - 3 := by push_cast at h; linear_combination h
      ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
    · exact no_sq_add_1_dvd_mod4 x (4*q + 3) (by omega) hd

/-- #29 (2x): `x^2 - y^3 - 2*y^2 + 1 = 0` → `x^2 + 1 = y * (y^2 + 2*y)`. -/
theorem curve_QR29 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 2*y^2 + 1 = 0) : False := by
  have hd : (y : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 + 2*y, by linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ))^3 + 2*(4*q)^2 - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+1)^3 + 2*(4*q+1)^2 - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inl (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+2)^3 + 2*(4*q+2)^2 - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x (4*q + 3) (by omega) hd

/-- #35 (2x): `x^2 - y^3 - y^2 - 2*y + 1 = 0` → `x^2 + 1 = y * (y^2 + y + 2)`. -/
theorem curve_QR35 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - y^2 - 2*y + 1 = 0) : False := by
  have hd : (y : ℤ) ∣ (x : ℤ) * x + 1 := ⟨(y : ℤ)^2 + y + 2, by linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ y = 4 * q + r := ⟨y / 4, y % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 4).symm⟩
  interval_cases r
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ))^3 + (4*q)^2 + 2*(4*q) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+1)^3 + (4*q+1)^2 + 2*(4*q+1) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · have hm : (x : ℤ) ^ 2 = (4*(q:ℤ)+2)^3 + (4*q+2)^2 + 2*(4*q+2) - 1 := by push_cast at h; linear_combination h
    ring_nf at hm; exact sq_mod4_ne x (Or.inr (by omega))
  · exact no_sq_add_1_dvd_mod4 x (4*q + 3) (by omega) hd

/-! ## `D = -2` (mod 8, `no_sq_sub_2_dvd_mod8`) -/

/-- #4 (4x): `x^2 - y^3 - 2*y^2 - 2 = 0` → `x^2 - 2 = y * (y^2 + 2*y)`. -/
theorem curve_QR4 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - 2*y^2 - 2 = 0) : False := by
  have hd : (y : ℤ) ∣ (x : ℤ) * x - 2 := ⟨(y : ℤ)^2 + 2*y, by linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ y = 8 * q + r := ⟨y / 8, y % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 8).symm⟩
  interval_cases r
  · have hm : (x:ℤ)^2 = (8*(q:ℤ))^3 + 2*(8*q)^2 + 2 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+1)^3 + 2*(8*q+1)^2 + 2 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+2)^3 + 2*(8*q+2)^2 + 2 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · exact no_sq_sub_2_dvd_mod8 x (8*q + 3) (Or.inl (by omega)) hd
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+4)^3 + 2*(8*q+4)^2 + 2 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · exact no_sq_sub_2_dvd_mod8 x (8*q + 5) (Or.inr (by omega)) hd
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+6)^3 + 2*(8*q+6)^2 + 2 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+7)^3 + 2*(8*q+7)^2 + 2 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega

/-- #36 (2x): `x^2 - y^3 - y^2 - y - 3 = 0` → `x^2 - 2 = (y + 1) * (y^2 + 1)`. -/
theorem curve_QR36 (x y : ℕ) (h : (x : ℤ)^2 - y^3 - y^2 - y - 3 = 0) : False := by
  have hd : ((y + 1 : ℕ) : ℤ) ∣ (x : ℤ) * x - 2 := ⟨(y : ℤ)^2 + 1, by push_cast; linear_combination h⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ y = 8 * q + r := ⟨y / 8, y % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 8).symm⟩
  interval_cases r
  · have hm : (x:ℤ)^2 = (8*(q:ℤ))^3 + (8*q)^2 + (8*q) + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+1)^3 + (8*q+1)^2 + (8*q+1) + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · exact no_sq_sub_2_dvd_mod8 x (8*q + 2 + 1) (Or.inl (by omega)) hd
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+3)^3 + (8*q+3)^2 + (8*q+3) + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · exact no_sq_sub_2_dvd_mod8 x (8*q + 4 + 1) (Or.inr (by omega)) hd
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+5)^3 + (8*q+5)^2 + (8*q+5) + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+6)^3 + (8*q+6)^2 + (8*q+6) + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega
  · have hm : (x:ℤ)^2 = (8*(q:ℤ)+7)^3 + (8*q+7)^2 + (8*q+7) + 3 := by push_cast at h; linear_combination h
    ring_nf at hm; have := sq_mod8_cases x; omega

/-! ## `D = +3` (mod 3, `no_sq_add_3_dvd_mod3`) -/

private theorem qr_D3_core (u : ℤ) (y : ℕ) (h : u * u = 4 * (y : ℤ)^3 + 5 * y^2 - 4) : False := by
  by_cases hy0 : y = 0
  · subst hy0; norm_num at h; nlinarith
  · have hge : 1 ≤ 4 * y * y + y := by nlinarith
    have hd1 : ((y + 1 : ℕ) : ℤ) ∣ u * u + 3 :=
      ⟨4 * (y : ℤ)^2 + y - 1, by push_cast; linear_combination h⟩
    have hd2 : ((4 * y * y + y - 1 : ℕ) : ℤ) ∣ u * u + 3 :=
      ⟨(y : ℤ) + 1, by zify [hge]; linear_combination h⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ y = 6 * q + r :=
      ⟨y / 6, y % 6, Nat.mod_lt _ (by decide), (Nat.div_add_mod y 6).symm⟩
    interval_cases r
    · have hsub : 4 * (6 * q) * (6 * q) + 6 * q = 6 * (24 * q * q + q) := by ring
      exact no_sq_add_3_dvd_mod3 u (4 * (6*q) * (6*q) + 6*q - 1)
        (by rw [hsub]; omega) (by rw [hsub]; omega) hd2
    · rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      · have hm : u ^ 2 = 4 * (6*((m:ℤ)+m)+1)^3 + 5 * (6*(m+m)+1)^2 - 4 ∨
                  u ^ 2 = 4 * (6*(2*(m:ℤ)+1)+1)^3 + 5 * (6*(2*m+1)+1)^2 - 4 := by
          first | (left; push_cast at h; linear_combination h) | (right; push_cast at h; linear_combination h)
        rcases hm with hm | hm <;> (ring_nf at hm; have := sq_mod8_cases u; omega)
    · have hsub : 4 * (6*q+2) * (6*q+2) + (6*q+2) = 6 * (24*q*q + 17*q + 3) := by ring
      exact no_sq_add_3_dvd_mod3 u (4 * (6*q+2) * (6*q+2) + (6*q+2) - 1)
        (by rw [hsub]; omega) (by rw [hsub]; omega) hd2
    · rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : u ^ 2 = 4 * (6*((m:ℤ)+m)+3)^3 + 5 * (6*(m+m)+3)^2 - 4 := by push_cast at h; linear_combination h
        ring_nf at hm; have := sq_mod8_cases u; omega
      · have hm : u ^ 2 = 4 * (6*(2*(m:ℤ)+1)+3)^3 + 5 * (6*(2*m+1)+3)^2 - 4 := by push_cast at h; linear_combination h
        ring_nf at hm; have := sq_mod8_cases u; omega
    · exact no_sq_add_3_dvd_mod3 u (6 * q + 4 + 1) (by omega) (by omega) hd1
    · rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : u ^ 2 = 4 * (6*((m:ℤ)+m)+5)^3 + 5 * (6*(m+m)+5)^2 - 4 := by push_cast at h; linear_combination h
        ring_nf at hm; have := sq_mod8_cases u; omega
      · have hm : u ^ 2 = 4 * (6*(2*(m:ℤ)+1)+5)^3 + 5 * (6*(2*m+1)+5)^2 - 4 := by push_cast at h; linear_combination h
        ring_nf at hm; have := sq_mod8_cases u; omega

/-- #13 (4x): `x^2 + x*y - y^3 - y^2 + 1 = 0`. -/
theorem curve_QR13 (x y : ℕ) (h : (x : ℤ)^2 + x*y - y^3 - y^2 + 1 = 0) : False :=
  qr_D3_core (2 * x + y) y (by linear_combination 4 * h)

/-- #45 (2x): `x^2 - x*y - y^3 - y^2 + 1 = 0`. -/
theorem curve_QR45 (x y : ℕ) (h : (x : ℤ)^2 - x*y - y^3 - y^2 + 1 = 0) : False :=
  qr_D3_core (2 * x - y) y (by linear_combination 4 * h)

end RayoFOA
