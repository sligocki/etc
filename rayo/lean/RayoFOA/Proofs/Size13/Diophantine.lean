import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Elementary Diophantine Lemmas for Size 13 (`Chunk4a`)

Proves two Mathlib-backed lemmas used to discharge 10 of the 14 remaining
Size 13 `Chunk4a` holdouts (curves #3, #4, #5, #6):
1. `no_dvd_sq_add_one_of_mod4_eq3`: no integer `n ≡ 3 (mod 4)` divides `a² + 1`.
   Discharges:
   - #3: `y² + 1 = x(x² + x + 1)` (2 holdouts)
   - #4: `y² + 1 = x(x + 1)²` (4 holdouts)
   - #5: `y³ = x² + 3` (2 holdouts)
2. `no_cube_eq_succ_sq_add_one`: `y³ = (x + 1)² + 1` has no solutions in `ℕ`
   (classic UFD proof in `ℤ[i]`). Discharges:
   - #6: `y³ = (x + 1)² + 1` (2 holdouts)
-/

namespace RayoFOA

/-- No natural number `n ≡ 3 (mod 4)` can divide `a² + 1`. -/
theorem no_dvd_sq_add_one_of_mod4_eq3 :
    ∀ n a : Nat, n % 4 = 3 → ¬ (n ∣ a * a + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn hdvd
    have hn1 : 1 < n := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpn
      omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · exact hodd
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with hp1 | hp3
    · obtain ⟨m, hm⟩ := hpn
      have hm_lt : m < n := by
        have hp_gt1 : 1 < p := hp.one_lt
        nlinarith
      have hm4 : m % 4 = 3 := by
        have h1 : (p * m) % 4 = 3 := by rw [← hm]; exact hn
        rw [Nat.mul_mod, hp1] at h1
        omega
      exact ih m hm_lt a hm4 (dvd_trans ⟨p, by rw [hm, mul_comm]⟩ hdvd)
    · have hpa : p ∣ a * a + 1 := dvd_trans hpn hdvd
      have : Fact p.Prime := ⟨hp⟩
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(a : ZMod p), ?_⟩
        have h0 : ((a * a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpa
        push_cast at h0
        linear_combination -h0
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3

private lemma gaussianInt_unit_is_cube {u : GaussianInt} (hu : IsUnit u) :
    ∃ v : GaussianInt, u = v ^ 3 := by
  have hnorm : u.norm = 1 := by
    have h := Zsqrtd.norm_eq_one_iff.mpr hu
    have hnonneg : 0 ≤ u.norm := Zsqrtd.norm_nonneg (by norm_num) u
    omega
  have hre_im : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm_def] using hnorm
  have hre_bnd : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have him_bnd : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
  · nlinarith
  · exact ⟨⟨-1, 0⟩, by ext <;> simp [h1, h2, pow_three]⟩
  · nlinarith
  · exact ⟨⟨0, 1⟩, by ext <;> simp [h1, h2, pow_three]⟩
  · nlinarith
  · exact ⟨⟨0, -1⟩, by ext <;> simp [h1, h2, pow_three]⟩
  · nlinarith
  · exact ⟨⟨1, 0⟩, by ext <;> simp [h1, h2, pow_three]⟩
  · nlinarith

/-- The Mordell/Catalan curve `y³ = (x + 1)² + 1` has no solutions in `ℕ`. -/
theorem no_cube_eq_succ_sq_add_one :
    ¬ ∃ x y : Nat, y * (y * y) = (x + 1) * (x + 1) + 1 := by
  rintro ⟨x, y, h⟩
  set z : Nat := x + 1
  have hz_pos : 1 ≤ z := by omega
  have hz_even : z % 2 = 0 := by
    by_contra hodd
    have hz1 : z % 2 = 1 := by omega
    have hrhs : (z * z + 1) % 4 = 2 := by
      have : z % 4 = 1 ∨ z % 4 = 3 := by omega
      rcases this with h4 | h4 <;> rw [Nat.add_mod, Nat.mul_mod, h4]
    have hlhs : (y * (y * y)) % 4 ≠ 2 := by
      have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      rcases this with h4 | h4 | h4 | h4 <;>
        (rw [Nat.mul_mod, Nat.mul_mod y y, h4]; decide)
    omega
  have hy_odd : y % 2 = 1 := by
    have h1 := congrArg (· % 2) h
    rw [Nat.mul_mod, Nat.mul_mod y y, Nat.add_mod, Nat.mul_mod z z, hz_even] at h1
    have : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases this with h0 | h0 <;> simp [h0] at h1 ⊢
  let α : GaussianInt := ⟨(z : ℤ), 1⟩
  let β : GaussianInt := ⟨(z : ℤ), -1⟩
  have hmul : α * β = (⟨(y : ℤ), 0⟩ : GaussianInt) ^ 3 := by
    have hZ : ((y : ℤ) * ((y : ℤ) * (y : ℤ))) = (z : ℤ) * (z : ℤ) + 1 := by exact_mod_cast h
    ext
    · simp [α, β, pow_three]; linarith
    · simp [α, β, pow_three]
  have hcop : IsRelPrime α β := by
    intro d hdα hdβ
    have hd2 : d ∣ (⟨0, 2⟩ : GaussianInt) := by
      have hsub : α - β = ⟨0, 2⟩ := by ext <;> simp [α, β]
      rw [← hsub]
      exact dvd_sub hdα hdβ
    have hdn4 : d.norm ∣ 4 := by
      obtain ⟨q, hq⟩ := hd2
      have hn := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_mul] at hn
      refine ⟨q.norm, ?_⟩
      simpa [Zsqrtd.norm_def] using hn
    have hd_y3 : d ∣ (⟨(y : ℤ), 0⟩ : GaussianInt) ^ 3 := by
      rw [← hmul]; exact dvd_mul_of_dvd_left hdα β
    have hdn_y6 : d.norm ∣ ((y : ℤ) ^ 2) ^ 3 := by
      obtain ⟨q, hq⟩ := hd_y3
      have hn := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_mul] at hn
      refine ⟨q.norm, ?_⟩
      have hy3n : ((⟨(y : ℤ), 0⟩ : GaussianInt) ^ 3).norm = ((y : ℤ) ^ 2) ^ 3 := by
        simp [Zsqrtd.norm_def, pow_three]; ring
      linarith
    have hd_nonneg : 0 ≤ d.norm := Zsqrtd.norm_nonneg (by norm_num) d
    have hdn_odd : d.norm % 2 ≠ 0 := by
      intro heven
      have h2d : (2 : ℤ) ∣ d.norm := Int.dvd_of_emod_eq_zero heven
      have h2y6 : (2 : ℤ) ∣ ((y : ℤ) ^ 2) ^ 3 := dvd_trans h2d hdn_y6
      have h2y : (2 : ℤ) ∣ (y : ℤ) := by
        have := Prime.dvd_of_dvd_pow Int.prime_two (by simpa [← pow_mul] using h2y6)
        exact this
      omega
    have hdn_eq1 : d.norm = 1 := by
      have hle : d.norm ≤ 4 := Int.le_of_dvd (by norm_num) hdn4
      interval_cases hval : d.norm
      · omega
      · rfl
      · omega
      · exact absurd hdn4 (by norm_num)
      · omega
    exact Zsqrtd.norm_eq_one_iff.mp (by omega)
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow
    (hcop (gcd_dvd_left α β) (gcd_dvd_right α β)) hmul
  obtain ⟨u, hu⟩ := hw
  obtain ⟨v, hv⟩ := gaussianInt_unit_is_cube u.isUnit
  have hcube : α = (w * v) ^ 3 := by
    calc α = w ^ 3 * (u : GaussianInt) := hu.symm
      _ = w ^ 3 * v ^ 3 := by rw [hv]
      _ = (w * v) ^ 3 := (mul_pow w v 3).symm
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, w * v = ⟨a, b⟩ := ⟨(w * v).re, (w * v).im, rfl⟩
  rw [hab] at hcube
  have hre : (z : ℤ) = a * (a ^ 2 - 3 * b ^ 2) := by
    have := congrArg Zsqrtd.re hcube
    simp [α, pow_three] at this
    linarith
  have him : (1 : ℤ) = b * (3 * a ^ 2 - b ^ 2) := by
    have := congrArg Zsqrtd.im hcube
    simp [α, pow_three] at this
    linarith
  have hb : b = 1 ∨ b = -1 := by
    have hd : b ∣ 1 := ⟨3 * a ^ 2 - b ^ 2, him⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hb with rfl | rfl
  · have h3 : 3 * a ^ 2 = 2 := by linarith
    have hmod : (3 * a ^ 2) % 3 = 2 % 3 := congrArg (· % 3) h3
    omega
  · have ha0 : a = 0 := by nlinarith
    rw [ha0] at hre
    omega

/-- Curve #3 (`704c1`): `y² + 1 = x(x(x+1) + 1)` has no solutions in `ℕ`. -/
theorem no_sq_add_one_eq_x_mul_x2pxp1 :
    ¬ ∃ x y : Nat, y * y + 1 = x * (x * (x + 1) + 1) := by
  rintro ⟨x, y, h⟩
  have hy4 : (y * y + 1) % 4 = 1 ∨ (y * y + 1) % 4 = 2 := by
    have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases this with hr | hr | hr | hr <;>
      (rw [Nat.add_mod, Nat.mul_mod, hr]; decide)
  have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hx4 with hr | hr | hr | hr
  · have h0 : (x * (x * (x + 1) + 1)) % 4 = 0 := by simp [Nat.mul_mod, hr]
    omega
  · have h3 : (x * (x * (x + 1) + 1)) % 4 = 3 := by simp [Nat.add_mod, Nat.mul_mod, hr]
    omega
  · have hmod : (x * (x + 1) + 1) % 4 = 3 := by simp [Nat.add_mod, Nat.mul_mod, hr]
    exact no_dvd_sq_add_one_of_mod4_eq3 (x * (x + 1) + 1) y hmod ⟨x, by rw [h, mul_comm]⟩
  · exact no_dvd_sq_add_one_of_mod4_eq3 x y hr ⟨x * (x + 1) + 1, h⟩

/-- Curve #4 (`496b1`): `y² + 1 = x(x+1)²` has no solutions in `ℕ`. -/
theorem no_sq_add_one_eq_x_mul_succ_sq :
    ¬ ∃ x y : Nat, y * y + 1 = x * ((x + 1) * (x + 1)) := by
  rintro ⟨x, y, h⟩
  have hy4 : (y * y + 1) % 4 = 1 ∨ (y * y + 1) % 4 = 2 := by
    have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases this with hr | hr | hr | hr <;>
      (rw [Nat.add_mod, Nat.mul_mod, hr]; decide)
  have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hx4 with hr | hr | hr | hr
  · have h0 : (x * ((x + 1) * (x + 1))) % 4 = 0 := by simp [Nat.mul_mod, hr]
    omega
  · have h0 : (x * ((x + 1) * (x + 1))) % 4 = 0 := by simp [Nat.add_mod, Nat.mul_mod, hr]
    omega
  · have hmod : (x + 1) % 4 = 3 := by omega
    exact no_dvd_sq_add_one_of_mod4_eq3 (x + 1) y hmod
      ⟨x * (x + 1), by rw [h]; ring⟩
  · have h0 : (x * ((x + 1) * (x + 1))) % 4 = 0 := by simp [Nat.add_mod, Nat.mul_mod, hr]
    omega

/-- Curve #5 (`972b1`): `y³ = x² + 3` has no solutions in `ℕ`. -/
theorem no_cube_eq_sq_add_three :
    ¬ ∃ x y : Nat, y * (y * y) = x * x + 3 := by
  rintro ⟨x, y, h⟩
  have hy_odd : y % 2 = 1 := by
    by_contra heven
    have hy2 : y % 2 = 0 := by omega
    have hlhs : (y * (y * y)) % 8 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
      have : 2 * k * (2 * k * (2 * k)) = 8 * (k * k * k) := by ring
      rw [this]; omega
    have hrhs : (x * x + 3) % 8 ≠ 0 := by
      have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
             x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
      rcases this with hr | hr | hr | hr | hr | hr | hr | hr <;>
        (rw [Nat.add_mod, Nat.mul_mod, hr]; decide)
    omega
  have hx_even : x % 2 = 0 := by
    have h2 := congrArg (· % 2) h
    rw [Nat.mul_mod, Nat.mul_mod y y, Nat.add_mod, Nat.mul_mod x x, hy_odd] at h2
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with hr | hr <;> simp [hr] at h2 ⊢
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
  have hy4 : y % 4 = 3 := by
    have h4 := congrArg (· % 4) h
    have hrhs : (2 * k * (2 * k) + 3) % 4 = 3 := by
      have : 2 * k * (2 * k) + 3 = 4 * (k * k) + 3 := by ring
      rw [this]; omega
    rw [hrhs] at h4
    have : y % 4 = 1 ∨ y % 4 = 3 := by omega
    rcases this with hr | hr
    · rw [Nat.mul_mod, Nat.mul_mod y y, hr] at h4; norm_num at h4
    · exact hr
  -- Rewrite `y³ + 1 = (2k)² + 4` as `(y + 1) * (y² - y + 1) = 4 * (k² + 1)`.
  have hy1 : 1 ≤ y := by omega
  have hfac : (y + 1) * (y * y - y + 1) = 4 * (k * k + 1) := by
    have hge : y ≤ y * y := Nat.le_mul_self y
    zify [hge]
    have hZ : (y : ℤ) * ((y : ℤ) * (y : ℤ)) = (2 * (k : ℤ)) * (2 * (k : ℤ)) + 3 := by exact_mod_cast h
    linarith
  have hmod : (y * y - y + 1) % 4 = 3 := by
    obtain ⟨q, rfl⟩ : ∃ q, y = 4 * q + 3 := ⟨y / 4, by omega⟩
    have hge : 4 * q + 3 ≤ (4 * q + 3) * (4 * q + 3) := Nat.le_mul_self _
    have heq : (4 * q + 3) * (4 * q + 3) - (4 * q + 3) + 1 = 4 * (4 * q * q + 5 * q + 1) + 3 := by
      zify [hge]; ring
    rw [heq]; omega
  have hdvd4 : (y * y - y + 1) ∣ 4 * (k * k + 1) := ⟨y + 1, by rw [← hfac, mul_comm]⟩
  have hcop4 : Nat.Coprime (y * y - y + 1) 4 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]
    decide
  have hdvd : (y * y - y + 1) ∣ k * k + 1 := hcop4.dvd_of_dvd_mul_left hdvd4
  exact no_dvd_sq_add_one_of_mod4_eq3 (y * y - y + 1) k hmod hdvd

end RayoFOA
