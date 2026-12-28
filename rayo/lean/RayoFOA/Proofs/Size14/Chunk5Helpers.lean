import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import RayoFOA.NumberTheory.Mordell

/-!
# Elementary Diophantine Helper Lemmas for Size 14 `Chunk5Proofs`

Provides reusable, 0-`sorry` lemmas for:
- Square sandwiching (`no_sq_between_nat`, `no_sq_between_int`)
- Coprime-factor perfect squares & cubes (`coprime_mul_eq_sq`, `coprime_mul_eq_cube`)
- Quadratic reciprocity obstructions for `u^2 + D` (`D ∈ {1, 2, -2, 3, -3, -5}`)
-/

namespace RayoFOA

/-- No integer square lies strictly between `a^2` and `(a + 1)^2` (for `a ≥ 0`). -/
theorem no_sq_between_int (a b c : ℤ) (ha : 0 ≤ a) (h1 : a * a < b) (h2 : b < (a + 1) * (a + 1))
    (heq : c * c = b) : False := by
  rcases le_or_gt 0 c with hc | hc
  · rcases le_or_gt c a with hca | hca <;> nlinarith
  · rcases le_or_gt (-c) a with hca | hca <;> nlinarith

theorem no_sq_between_nat (a b c : ℕ) (h1 : a * a < b) (h2 : b < (a + 1) * (a + 1))
    (heq : c * c = b) : False := by
  rcases le_or_gt c a with hca | hca <;> nlinarith

/-! ## Prime-factor existence lemmas for residue classes -/

private theorem exists_prime_dvd_of_not_closed (P : ℕ → Prop)
    (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b))
    (n : ℕ) (hpos : 0 < n) (hn : ¬ P n) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ ¬ P p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hne1 : n ≠ 1 := fun h => hn (h ▸ h1)
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hn⟩
    · obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      by_cases hPp : P p
      · obtain ⟨q, rfl⟩ := hpdvd
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | h; · simp at hpos
          · exact h
        have hqlt : q < p * q := by
          have := hpp.two_le; nlinarith
        have hPq : ¬ P q := fun hq => hn (hmul p q hPp hq)
        obtain ⟨r, hrp, hrdvd, hPr⟩ := ih q hqlt hqpos hPq
        exact ⟨r, hrp, dvd_mul_of_dvd_right hrdvd p, hPr⟩
      · exact ⟨p, hpp, hpdvd, hPp⟩

private theorem isSquare_of_dvd_sq_add {u : ℤ} {D : ℤ} {p : ℕ} [Fact (Nat.Prime p)]
    (h : (p : ℤ) ∣ u * u + D) : IsSquare ((-D : ℤ) : ZMod p) := by
  refine ⟨(u : ZMod p), ?_⟩
  have hcast : ((u * u + D : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hcast ⊢
  linear_combination -hcast

/-- If `n % 4 = 3`, then `n ∤ u^2 + 1`. -/
theorem no_sq_add_1_dvd_mod4 (u : ℤ) (n : ℕ) (hmod : n % 4 = 3) (hdvd : (n : ℤ) ∣ u * u + 1) :
    False := by
  obtain ⟨p, hpp, hpn, hpnot⟩ := exists_prime_dvd_of_not_closed (fun m => m % 4 = 1)
    (by decide) (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) n (by omega) (by omega)
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ p := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hpn
    omega
  have hp3 : p % 4 = 3 := by omega
  have : Fact (Nat.Prime p) := ⟨hpp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    simpa using isSquare_of_dvd_sq_add (p := p) (dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd)
  exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hp3

/-- If `n % 8 = 5 ∨ n % 8 = 7`, then `n ∤ u^2 + 2`. -/
theorem no_sq_add_2_dvd_mod8 (u : ℤ) (n : ℕ) (hmod : n % 8 = 5 ∨ n % 8 = 7)
    (hdvd : (n : ℤ) ∣ u * u + 2) : False := by
  obtain ⟨p, hpp, hpn, hpnot⟩ := exists_prime_dvd_of_not_closed
    (fun m => m % 8 = 1 ∨ m % 8 = 3)
    (Or.inl (by decide))
    (fun a b ha hb => by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [Nat.mul_mod, ha, hb] <;> decide)
    n (by omega) (by omega)
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ p := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hpn
    omega
  have hp57 : p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hp2 : p ≠ 2 := by omega
  have : Fact (Nat.Prime p) := ⟨hpp⟩
  have hsq : IsSquare ((-2 : ℤ) : ZMod p) :=
    isSquare_of_dvd_sq_add (p := p) (dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd)
  have hne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : (p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have : p ∣ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr h2dvd
      simpa using this
    have := Nat.le_of_dvd (by decide) this
    have := hpp.two_le; omega
  have hleg : legendreSym p (-2 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0).mpr hsq
  have hmul : legendreSym p (-2 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (2 : ℤ) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, legendreSym.mul]
  rw [hmul, legendreSym.at_neg_one hp2, legendreSym.at_two hp2] at hleg
  have hχ : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₈ (p : ZMod 8) = -1 := by
    rcases hp57 with h5 | h7
    · have hp4 : (p : ZMod 4) = (1 : ZMod 4) := by
        rw [← ZMod.natCast_mod p 4, show p % 4 = 1 by omega]; rfl
      have hp8 : (p : ZMod 8) = (5 : ZMod 8) := by
        rw [← ZMod.natCast_mod p 8, h5]; rfl
      rw [hp4, hp8]; decide
    · have hp4 : (p : ZMod 4) = (3 : ZMod 4) := by
        rw [← ZMod.natCast_mod p 4, show p % 4 = 3 by omega]; rfl
      have hp8 : (p : ZMod 8) = (7 : ZMod 8) := by
        rw [← ZMod.natCast_mod p 8, h7]; rfl
      rw [hp4, hp8]; decide
  rw [hχ] at hleg; norm_num at hleg

/-- If `n % 8 = 3 ∨ n % 8 = 5`, then `n ∤ u^2 - 2`. -/
theorem no_sq_sub_2_dvd_mod8 (u : ℤ) (n : ℕ) (hmod : n % 8 = 3 ∨ n % 8 = 5)
    (hdvd : (n : ℤ) ∣ u * u - 2) : False := by
  obtain ⟨p, hpp, hpn, hpnot⟩ := exists_prime_dvd_of_not_closed
    (fun m => m % 8 = 1 ∨ m % 8 = 7)
    (Or.inl (by decide))
    (fun a b ha hb => by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [Nat.mul_mod, ha, hb] <;> decide)
    n (by omega) (by omega)
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ p := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hpn
    omega
  have hp35 : p % 8 = 3 ∨ p % 8 = 5 := by omega
  have hp2 : p ≠ 2 := by omega
  have : Fact (Nat.Prime p) := ⟨hpp⟩
  have hsq : IsSquare (2 : ZMod p) := by
    have := isSquare_of_dvd_sq_add (D := -2) (p := p) (by simpa [sub_eq_add_neg] using dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd)
    simpa using this
  have := (ZMod.exists_sq_eq_two_iff (p := p) hp2).mp hsq
  omega

/-- If `n % 2 = 1` and `n % 3 = 2`, then `n ∤ u^2 + 3`. -/
theorem no_sq_add_3_dvd_mod3 (u : ℤ) (n : ℕ) (hodd_n : n % 2 = 1) (hmod : n % 3 = 2)
    (hdvd : (n : ℤ) ∣ u * u + 3) : False := by
  obtain ⟨p, hpp, hpn, hpnot⟩ := exists_prime_dvd_of_not_closed
    (fun m => m % 3 = 1)
    (by decide)
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb])
    n (by omega) (by omega)
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ p := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hpn
    omega
  have h3ndvd : ¬ (3 ∣ p) := fun h3 => by
    have h3n : 3 ∣ n := dvd_trans h3 hpn; omega
  have hp3 : p % 3 = 2 := by omega
  have hp2 : p ≠ 2 := by omega
  have hpne3 : p ≠ 3 := by omega
  have : Fact (Nat.Prime p) := ⟨hpp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq : IsSquare ((-3 : ℤ) : ZMod p) :=
    isSquare_of_dvd_sq_add (p := p) (dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd)
  have hne0 : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h3dvd : (p : ℤ) ∣ -3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have : p ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr h3dvd
    have := Nat.le_of_dvd (by decide) this
    have := hpp.two_le; omega
  have hleg : legendreSym p (-3 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0).mpr hsq
  have hqr := legendreSym.quadratic_reciprocity (p := 3) (q := p) (by decide) hp2 hpne3.symm
  norm_num at hqr
  have hmul : legendreSym p (-3 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (3 : ℤ) := by
    rw [show (-3 : ℤ) = (-1 : ℤ) * 3 by ring, legendreSym.mul]
  have hleg3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 p, show ((p : ℤ) % (3 : ℕ)) = 2 by omega]
    norm_num [legendreSym, quadraticCharFun]
  rw [hmul, legendreSym.at_neg_one hp2] at hleg
  have hpow : (-1 : ℤ) ^ (p / 2) = ZMod.χ₄ (p : ZMod 4) := by
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · have hp4 : (p : ZMod 4) = (1 : ZMod 4) := by
        rw [← ZMod.natCast_mod p 4, h1]; rfl
      rw [hp4]
      have hev : Even (p / 2) := ⟨p / 4, by omega⟩
      rw [hev.neg_one_pow]; decide
    · have hp4 : (p : ZMod 4) = (3 : ZMod 4) := by
        rw [← ZMod.natCast_mod p 4, h3]; rfl
      rw [hp4]
      have hodd' : Odd (p / 2) := ⟨p / 4, by omega⟩
      rw [hodd'.neg_one_pow]; decide
  rw [hpow, hleg3p] at hqr
  have hχsq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · have hp4 : (p : ZMod 4) = (1 : ZMod 4) := by rw [← ZMod.natCast_mod p 4, h1]; rfl
      rw [hp4]; decide
    · have hp4 : (p : ZMod 4) = (3 : ZMod 4) := by rw [← ZMod.natCast_mod p 4, h3]; rfl
      rw [hp4]; decide
  have hneg : legendreSym p 3 = -ZMod.χ₄ (p : ZMod 4) := by linarith
  rw [hneg] at hleg
  linarith

/-- If `n % 12 = 5 ∨ n % 12 = 7`, then `n ∤ u^2 - 3`. -/
theorem no_sq_sub_3_dvd_mod12 (u : ℤ) (n : ℕ) (hmod : n % 12 = 5 ∨ n % 12 = 7)
    (hdvd : (n : ℤ) ∣ u * u - 3) : False := by
  obtain ⟨p, hpp, hpn, hpnot⟩ := exists_prime_dvd_of_not_closed
    (fun m => m % 12 = 1 ∨ m % 12 = 11)
    (Or.inl (by decide))
    (fun a b ha hb => by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [Nat.mul_mod, ha, hb] <;> decide)
    n (by omega) (by omega)
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ p := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hpn
    omega
  have h3ndvd : ¬ (3 ∣ p) := fun h3 => by
    have h3n : 3 ∣ n := dvd_trans h3 hpn; omega
  have hp57 : p % 12 = 5 ∨ p % 12 = 7 := by omega
  have hp2 : p ≠ 2 := by omega
  have hpne3 : p ≠ 3 := by omega
  have : Fact (Nat.Prime p) := ⟨hpp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq : IsSquare ((3 : ℤ) : ZMod p) := by
    have := isSquare_of_dvd_sq_add (D := -3) (p := p)
      (by simpa [sub_eq_add_neg] using dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd)
    simpa using this
  have hne0 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h3dvd : (p : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have : p ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr h3dvd
    have := Nat.le_of_dvd (by decide) this
    have := hpp.two_le; omega
  have hleg : legendreSym p (3 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0).mpr hsq
  have hqr := legendreSym.quadratic_reciprocity (p := 3) (q := p) (by decide) hp2 hpne3.symm
  norm_num at hqr
  rw [hleg, one_mul] at hqr
  rcases hp57 with h5 | h7
  · have hleg3 : legendreSym 3 (p : ℤ) = -1 := by
      rw [legendreSym.mod 3 p, show ((p : ℤ) % (3 : ℕ)) = 2 by omega]
      norm_num [legendreSym, quadraticCharFun]
    have hev : Even (p / 2) := ⟨p / 4, by omega⟩
    rw [hleg3, hev.neg_one_pow] at hqr; norm_num at hqr
  · have hleg3 : legendreSym 3 (p : ℤ) = 1 := by
      rw [legendreSym.mod 3 p, show ((p : ℤ) % (3 : ℕ)) = 1 by omega]
      norm_num [legendreSym, quadraticCharFun]
    have hodd' : Odd (p / 2) := ⟨p / 4, by omega⟩
    rw [hleg3, hodd'.neg_one_pow] at hqr; norm_num at hqr

/-- If `n % 2 = 1` and `(n % 5 = 2 ∨ n % 5 = 3)`, then `n ∤ u^2 - 5`. -/
theorem no_sq_sub_5_dvd_mod5 (u : ℤ) (n : ℕ) (hodd_n : n % 2 = 1) (hmod : n % 5 = 2 ∨ n % 5 = 3)
    (hdvd : (n : ℤ) ∣ u * u - 5) : False := by
  obtain ⟨p, hpp, hpn, hpnot⟩ := exists_prime_dvd_of_not_closed
    (fun m => m % 5 = 1 ∨ m % 5 = 4)
    (Or.inl (by decide))
    (fun a b ha hb => by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [Nat.mul_mod, ha, hb] <;> decide)
    n (by omega) (by omega)
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ p := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hpn
    omega
  have h5ndvd : ¬ (5 ∣ p) := fun h5 => by
    have h5n : 5 ∣ n := dvd_trans h5 hpn; omega
  have hp23 : p % 5 = 2 ∨ p % 5 = 3 := by omega
  have hp2 : p ≠ 2 := by omega
  have hpne5 : p ≠ 5 := by omega
  have : Fact (Nat.Prime p) := ⟨hpp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsq : IsSquare ((5 : ℤ) : ZMod p) := by
    have := isSquare_of_dvd_sq_add (D := -5) (p := p)
      (by simpa [sub_eq_add_neg] using dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd)
    simpa using this
  have hne0 : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h5dvd : (p : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have : p = 5 := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (by simpa using Int.natAbs_dvd_natAbs.mpr h5dvd)
    exact hpne5 this
  have hleg : legendreSym p (5 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0).mpr hsq
  have hqr := legendreSym.quadratic_reciprocity (p := 5) (q := p) (by decide) hp2 hpne5.symm
  norm_num at hqr
  rw [hleg, one_mul] at hqr
  rcases hp23 with h2 | h3
  · have hleg5 : legendreSym 5 (p : ℤ) = -1 := by
      rw [legendreSym.mod 5 p, show ((p : ℤ) % (5 : ℕ)) = 2 by omega]
      norm_num [legendreSym, quadraticCharFun]
    rw [hleg5] at hqr; norm_num at hqr
  · have hleg5 : legendreSym 5 (p : ℤ) = -1 := by
      rw [legendreSym.mod 5 p, show ((p : ℤ) % (5 : ℕ)) = 3 by omega]
      norm_num [legendreSym, quadraticCharFun]
    rw [hleg5] at hqr; norm_num at hqr

/-! ## Coprime-factor perfect square & cube lemmas -/

private theorem coprime_mul_eq_pow_left (k : ℕ) (hk : 0 < k) :
    ∀ x y z : ℕ, Nat.Coprime x y → x * y = z ^ k → ∃ r, x = r ^ k := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y z hxy hxyz
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact ⟨0, by rw [Nat.zero_pow hk]⟩
    · by_cases hx1 : x = 1
      · exact ⟨1, by simp [hx1]⟩
      · obtain ⟨p, hpp, hpx⟩ := Nat.exists_prime_and_dvd hx1
        have hpzk : p ∣ z ^ k := by rw [← hxyz]; exact dvd_mul_of_dvd_left hpx y
        have hpz : p ∣ z := hpp.dvd_of_dvd_pow hpzk
        obtain ⟨z', rfl⟩ := hpz
        have hpkz : p ^ k ∣ x * y := by
          rw [hxyz, mul_pow]; exact dvd_mul_right (p ^ k) (z' ^ k)
        have hp_not_y : ¬ p ∣ y := fun hpy => by
          have := Nat.dvd_gcd hpx hpy
          rw [hxy.gcd_eq_one] at this
          have := Nat.le_of_dvd (by decide) this
          have := hpp.two_le; omega
        have hcop_pky : Nat.Coprime (p ^ k) y :=
          (hpp.coprime_iff_not_dvd.mpr hp_not_y).pow_left k
        have hpkx : p ^ k ∣ x := hcop_pky.dvd_of_dvd_mul_right hpkz
        obtain ⟨x', rfl⟩ := hpkx
        have hx'lt : x' < p ^ k * x' := by
          have hpk2 : 2 ≤ p ^ k := Nat.le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
          have hx'pos : 0 < x' := by
            rcases Nat.eq_zero_or_pos x' with rfl | h; · simp at hxpos
            · exact h
          nlinarith
        have hcop' : Nat.Coprime x' y :=
          Nat.Coprime.coprime_dvd_left (dvd_mul_left x' (p ^ k)) hxy
        have hmul' : x' * y = z' ^ k := by
          have hpkpos : 0 < p ^ k := Nat.pow_pos hpp.pos
          have : p ^ k * (x' * y) = p ^ k * z' ^ k := by
            calc p ^ k * (x' * y) = p ^ k * x' * y := by ring
              _ = (p * z') ^ k := hxyz
              _ = p ^ k * z' ^ k := by rw [mul_pow]
          exact Nat.eq_of_mul_eq_mul_left hpkpos this
        obtain ⟨r, hr⟩ := ih x' hx'lt y z' hcop' hmul'
        exact ⟨p * r, by rw [hr, mul_pow]⟩

theorem coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c * c) :
    (∃ r, a = r * r) ∧ (∃ s, b = s * s) := by
  have hpow : a * b = c ^ 2 := by simpa [sq] using h
  obtain ⟨r, hr⟩ := coprime_mul_eq_pow_left 2 (by decide) a b c hcop hpow
  obtain ⟨s, hs⟩ := coprime_mul_eq_pow_left 2 (by decide) b a c hcop.symm (by rw [Nat.mul_comm]; exact hpow)
  exact ⟨⟨r, by rw [hr]; ring⟩, ⟨s, by rw [hs]; ring⟩⟩

theorem coprime_mul_eq_cube {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c * c * c) :
    (∃ r, a = r * r * r) ∧ (∃ s, b = s * s * s) := by
  have hpow : a * b = c ^ 3 := by ring_nf at h ⊢; exact h
  obtain ⟨r, hr⟩ := coprime_mul_eq_pow_left 3 (by decide) a b c hcop hpow
  obtain ⟨s, hs⟩ := coprime_mul_eq_pow_left 3 (by decide) b a c hcop.symm (by rw [Nat.mul_comm]; exact hpow)
  exact ⟨⟨r, by rw [hr]; ring⟩, ⟨s, by rw [hs]; ring⟩⟩

end RayoFOA
