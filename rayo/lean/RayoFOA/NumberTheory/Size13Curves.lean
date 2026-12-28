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

/-! ## Elementary Fermat 2-isogeny descent for curves #1 (`384c1`) and #2 (`320d1`) -/

private lemma nat_coprime_mul_eq_pow {n A B z : Nat} (hcop : Nat.Coprime A B)
    (h : A * B = z ^ n) : ∃ a : Nat, a ^ n = A := by
  have h1 : IsUnit (gcd A B) := by
    rw [Nat.isUnit_iff]
    exact hcop
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow h1 h
  exact ⟨a, by simpa [associated_iff_eq] using ha⟩

private lemma nat_coprime_mul_eq_pow4 {A B z : Nat} (hcop : Nat.Coprime A B)
    (h : A * B = z ^ 4) : ∃ a b : Nat, A = a ^ 4 ∧ B = b ^ 4 ∧ a * b = z ∧ Nat.Coprime a b := by
  obtain ⟨a, rfl⟩ := nat_coprime_mul_eq_pow hcop h
  obtain ⟨b, rfl⟩ := nat_coprime_mul_eq_pow hcop.symm (by rw [mul_comm]; exact h)
  have hab : a * b = z := by
    have h4 : (a * b) ^ 4 = z ^ 4 := by rw [mul_pow, h]
    exact (Nat.pow_left_injective (by norm_num : 4 ≠ 0)) h4
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.Coprime]
    have hd : Nat.gcd a b ∣ Nat.gcd (a ^ 4) (b ^ 4) :=
      Nat.dvd_gcd (dvd_pow (Nat.gcd_dvd_left a b) (by norm_num))
                  (dvd_pow (Nat.gcd_dvd_right a b) (by norm_num))
    rw [hcop] at hd
    exact Nat.eq_one_of_dvd_one hd
  exact ⟨a, b, rfl, rfl, hab, hcop_ab⟩

private lemma nat_coprime_mul_eq_prime_mul_pow4 {p A B z : Nat} (hp : p.Prime)
    (hcop : Nat.Coprime A B) (h : A * B = p * z ^ 4) :
    (∃ c d : Nat, A = p * c ^ 4 ∧ B = d ^ 4 ∧ c * d = z ∧ Nat.Coprime c d) ∨
    (∃ c d : Nat, A = d ^ 4 ∧ B = p * c ^ 4 ∧ c * d = z ∧ Nat.Coprime c d) := by
  have hpdvd : p ∣ A * B := ⟨z ^ 4, h⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨A', rfl⟩ | ⟨B', rfl⟩
  · left
    have h1 : A' * B = z ^ 4 := by
      have : p * (A' * B) = p * z ^ 4 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hcop' : Nat.Coprime A' B := hcop.coprime_dvd_left (dvd_mul_left A' p)
    obtain ⟨c, d, rfl, rfl, hcd, hcop_cd⟩ := nat_coprime_mul_eq_pow4 hcop' h1
    exact ⟨c, d, rfl, rfl, hcd, hcop_cd⟩
  · right
    have h1 : A * B' = z ^ 4 := by
      have : p * (A * B') = p * z ^ 4 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hcop' : Nat.Coprime A B' := hcop.coprime_dvd_right (dvd_mul_left B' p)
    obtain ⟨d, c, rfl, rfl, hdc, hcop_dc⟩ := nat_coprime_mul_eq_pow4 hcop' h1
    exact ⟨c, d, rfl, rfl, by rw [mul_comm]; exact hdc, hcop_dc.symm⟩

private lemma nat_coprime_mul_eq_pow2_mul_pow4 {e A B z : Nat}
    (hcop : Nat.Coprime A B) (h : A * B = 2 ^ e * z ^ 4) :
    (∃ a b : Nat, A = 2 ^ e * a ^ 4 ∧ B = b ^ 4 ∧ a * b = z ∧ Nat.Coprime a b ∧ b % 2 = 1) ∨
    (∃ a b : Nat, A = b ^ 4 ∧ B = 2 ^ e * a ^ 4 ∧ a * b = z ∧ Nat.Coprime a b ∧ b % 2 = 1) := by
  by_cases hA2 : 2 ∣ A
  · left
    have hB_odd : B % 2 = 1 := by
      by_contra hBeven
      have hB2 : 2 ∣ B := by omega
      have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd hA2 hB2
      rw [hcop] at h2g; omega
    have hcop_2B : Nat.Coprime (2 ^ e) B := by
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h2e_A : 2 ^ e ∣ A := hcop_2B.dvd_of_dvd_mul_right ⟨z ^ 4, h⟩
    obtain ⟨A', rfl⟩ := h2e_A
    have h1 : A' * B = z ^ 4 := by
      have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
      have : 2 ^ e * (A' * B) = 2 ^ e * z ^ 4 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hcop' : Nat.Coprime A' B := hcop.coprime_dvd_left (dvd_mul_left A' (2 ^ e))
    obtain ⟨a, b, rfl, rfl, hab, hcop_ab⟩ := nat_coprime_mul_eq_pow4 hcop' h1
    have hb_odd : b % 2 = 1 := by
      by_contra hb
      have : b ^ 4 % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
        have : (2 * k) ^ 4 = 2 * (8 * k ^ 4) := by ring
        rw [this]; omega
      omega
    exact ⟨a, b, rfl, rfl, hab, hcop_ab, hb_odd⟩
  · right
    have hA_odd : A % 2 = 1 := by omega
    have hcop_2A : Nat.Coprime (2 ^ e) A := by
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h2e_B : 2 ^ e ∣ B := hcop_2A.dvd_of_dvd_mul_left ⟨z ^ 4, h⟩
    obtain ⟨B', rfl⟩ := h2e_B
    have h1 : A * B' = z ^ 4 := by
      have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
      have : 2 ^ e * (A * B') = 2 ^ e * z ^ 4 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hcop' : Nat.Coprime A B' := hcop.coprime_dvd_right (dvd_mul_left B' (2 ^ e))
    obtain ⟨b, a, rfl, rfl, hba, hcop_ba⟩ := nat_coprime_mul_eq_pow4 hcop' h1
    have hb_odd : b % 2 = 1 := by
      by_contra hb
      have : b ^ 4 % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
        have : (2 * k) ^ 4 = 2 * (8 * k ^ 4) := by ring
        rw [this]; omega
      omega
    exact ⟨a, b, rfl, rfl, by rw [mul_comm]; exact hba, hcop_ba.symm, hb_odd⟩

private theorem no_quartic_384c1 :
    ∀ u v w : Nat, 0 < u → 0 < v → Nat.Coprime u v →
      w * w + 2 * u * u * v * v = 3 * u ^ 4 + v ^ 4 → False := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro v w hu hv hcop h
    -- Parity: `u` must be even, `v` and `w` odd.
    have hu_even : u % 2 = 0 := by
      by_contra hodd
      have hu1 : u % 2 = 1 := by omega
      have h4 := congrArg (· % 4) h
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      have hw4 : (w * w) % 4 = 0 ∨ (w * w) % 4 = 1 := by
        have : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
        rcases this with hr | hr | hr | hr <;> (rw [Nat.mul_mod, hr]; decide)
      rcases hv2 with hv0 | hv1
      · obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
        have hL : (w * w + 2 * (2 * m + 1) * (2 * m + 1) * (2 * k) * (2 * k)) % 4 = (w * w) % 4 := by
          have : 2 * (2 * m + 1) * (2 * m + 1) * (2 * k) * (2 * k) =
              4 * (2 * (2 * m + 1) * (2 * m + 1) * k * k) := by ring
          rw [this]; omega
        have hR : (3 * (2 * m + 1) ^ 4 + (2 * k) ^ 4) % 4 = 3 := by
          have : 3 * (2 * m + 1) ^ 4 + (2 * k) ^ 4 =
              4 * (12 * m ^ 4 + 24 * m ^ 3 + 18 * m ^ 2 + 6 * m + 4 * k ^ 4) + 3 := by ring
          rw [this]; omega
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
        have hL : (w * w + 2 * (2 * m + 1) * (2 * m + 1) * (2 * k + 1) * (2 * k + 1)) % 4 =
            (w * w + 2) % 4 := by
          have : 2 * (2 * m + 1) * (2 * m + 1) * (2 * k + 1) * (2 * k + 1) =
              4 * (2 * (2 * m + 1) ^ 2 * (k ^ 2 + k) + 2 * (m ^ 2 + m)) + 2 := by ring
          rw [this]; omega
        have hR : (3 * (2 * m + 1) ^ 4 + (2 * k + 1) ^ 4) % 4 = 0 := by
          have : 3 * (2 * m + 1) ^ 4 + (2 * k + 1) ^ 4 =
              4 * (12 * m ^ 4 + 24 * m ^ 3 + 18 * m ^ 2 + 6 * m +
                   4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k + 1) := by ring
          rw [this]; omega
        omega
    obtain ⟨u1, rfl⟩ : ∃ u1, u = 2 * u1 := ⟨u / 2, by omega⟩
    have hu1 : 0 < u1 := by omega
    have hv_odd : v % 2 = 1 := by
      by_contra hv0
      have h2 : 2 ∣ Nat.gcd (2 * u1) v := Nat.dvd_gcd (dvd_mul_right 2 u1) (by omega)
      rw [hcop] at h2; omega
    have hw_odd : w % 2 = 1 := by
      have h2 := congrArg (· % 2) h
      have hL : (w * w + 2 * (2 * u1) * (2 * u1) * v * v) % 2 = (w * w) % 2 := by
        have : 2 * (2 * u1) * (2 * u1) * v * v = 2 * (4 * u1 * u1 * v * v) := by ring
        rw [this]; omega
      have hR : (3 * (2 * u1) ^ 4 + v ^ 4) % 2 = 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
        have : 3 * (2 * u1) ^ 4 + (2 * k + 1) ^ 4 =
            2 * (24 * u1 ^ 4 + 8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
        rw [this]; omega
      have : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases this with hw0 | hw1
      · rw [Nat.mul_mod, hw0] at hL; omega
      · exact hw1
    -- Factor `w² - (v² - u²)² = 32 u1⁴` in `ℤ`.
    have hZ : (w : ℤ) ^ 2 - ((v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2) ^ 2 = 32 * (u1 : ℤ) ^ 4 := by
      have h0 : (w : ℤ) * (w : ℤ) + 2 * (2 * (u1 : ℤ)) * (2 * (u1 : ℤ)) * (v : ℤ) * (v : ℤ) =
          3 * (2 * (u1 : ℤ)) ^ 4 + (v : ℤ) ^ 4 := by exact_mod_cast h
      linarith
    have hdiff_odd : ((v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2) % 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (v : ℤ) = 2 * k + 1 := ⟨(v / 2 : Nat), by omega⟩
      rw [hk]; ring_nf; omega
    have hu1_4_pos : (0 : ℤ) < (u1 : ℤ) ^ 4 := by positivity
    have hpos1 : 0 < (w : ℤ) + ((v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2) := by nlinarith
    have hpos2 : 0 < (w : ℤ) - ((v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2) := by nlinarith
    have heven1 : 2 ∣ ((w : ℤ) + ((v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2)) := by omega
    have heven2 : 2 ∣ ((w : ℤ) - ((v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2)) := by omega
    obtain ⟨AZ, hAZ⟩ := heven1
    obtain ⟨BZ, hBZ⟩ := heven2
    have hAZ_pos : 0 < AZ := by omega
    have hBZ_pos : 0 < BZ := by omega
    obtain ⟨A, hAeq⟩ : ∃ A : Nat, (A : ℤ) = AZ := ⟨AZ.toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨B, hBeq⟩ : ∃ B : Nat, (B : ℤ) = BZ := ⟨BZ.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hAB_mul : A * B = 2 ^ 3 * u1 ^ 4 := by
      have h1 : (A : ℤ) * (B : ℤ) = (2 ^ 3 * u1 ^ 4 : Nat) := by
        push_cast; nlinarith
      exact_mod_cast h1
    have hAB_sum : A + B = w := by
      have : (A : ℤ) + (B : ℤ) = (w : ℤ) := by omega
      exact_mod_cast this
    have hAB_diff : (A : ℤ) - (B : ℤ) = (v : ℤ) ^ 2 - (2 * (u1 : ℤ)) ^ 2 := by omega
    have hcop_AB : Nat.Coprime A B := by
      by_contra hnc
      set p := (Nat.gcd A B).minFac
      have hp : p.Prime := Nat.minFac_prime hnc
      have hpA : p ∣ A := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left A B)
      have hpB : p ∣ B := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right A B)
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hpA hpB
        have : 2 ∣ w := by rw [← hAB_sum]; exact dvd_add hpA hpB
        omega
      have hp_u1 : p ∣ u1 := by
        have h1 : p ∣ 2 ^ 3 * u1 ^ 4 := by rw [← hAB_mul]; exact dvd_mul_of_dvd_left hpA B
        have h2 : p ∣ u1 ^ 4 := (hp.dvd_mul.mp h1).resolve_left fun h23 => by
          have : p ∣ 2 := hp.dvd_of_dvd_pow h23
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        exact hp.dvd_of_dvd_pow h2
      have hp_u : p ∣ 2 * u1 := dvd_mul_of_dvd_right hp_u1 2
      have hp_v2 : (p : ℤ) ∣ (v : ℤ) ^ 2 := by
        have h1 : (p : ℤ) ∣ (A : ℤ) - (B : ℤ) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr hpA) (Int.natCast_dvd_natCast.mpr hpB)
        rw [hAB_diff] at h1
        have h2 : (p : ℤ) ∣ (2 * (u1 : ℤ)) ^ 2 :=
          dvd_pow (Int.natCast_dvd_natCast.mpr hp_u) (by norm_num)
        have h3 := dvd_add h1 h2
        simpa using h3
      have hp_v : p ∣ v := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hp_v2)
      have hpg : p ∣ Nat.gcd (2 * u1) v := Nat.dvd_gcd hp_u hp_v
      rw [hcop] at hpg
      exact hp.not_dvd_one hpg
    -- Factor `A * B = 8 * u1⁴`
    rcases nat_coprime_mul_eq_pow2_mul_pow4 hcop_AB hAB_mul with
      ⟨a, b, rfl, rfl, hab, hcop_ab, hb_odd⟩ | ⟨a, b, rfl, rfl, hab, hcop_ab, hb_odd⟩
    · -- Case `A = 8 a⁴, B = b⁴`: `v² = 8 a⁴ + 4 a² b² - b⁴ ≡ 3 (mod 4)`, impossible!
      have hv2_eq : (v : ℤ) ^ 2 = 8 * (a : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (b : ℤ) ^ 4 := by
        have hu1Z : (u1 : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
        rw [hu1Z] at hAB_diff
        push_cast at hAB_diff
        linarith
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) = 2 * k + 1 := ⟨(b / 2 : Nat), by omega⟩
      have hmod4 : ((v : ℤ) ^ 2) % 4 = 3 := by
        rw [hv2_eq, hk]; ring_nf; omega
      have : ((v : ℤ) ^ 2) % 4 = 1 := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, (v : ℤ) = 2 * m + 1 := ⟨(v / 2 : Nat), by omega⟩
        rw [hm]; ring_nf; omega
      omega
    · -- Case `A = b⁴, B = 8 a⁴`: `v² = b⁴ + 4 a² b² - 8 a⁴`, so `(b² + 2 a²)² - v² = 12 a⁴`.
      have ha_pos : 0 < a := by
        by_contra ha0; have : a = 0 := by omega
        rw [this, zero_mul] at hab; omega
      have hb_pos : 0 < b := by
        by_contra hb0; have : b = 0 := by omega
        rw [this, mul_zero] at hab; omega
      have hC : (b * b + 2 * a * a) ^ 2 = v * v + 12 * a ^ 4 := by
        have hu1Z : (u1 : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
        rw [hu1Z] at hAB_diff
        have hC_Z : ((b : ℤ) * (b : ℤ) + 2 * (a : ℤ) * (a : ℤ)) ^ 2 =
            (v : ℤ) * (v : ℤ) + 12 * (a : ℤ) ^ 4 := by
          push_cast at hAB_diff
          linear_combination hAB_diff
        exact_mod_cast hC_Z
      have hv_lt : v < b * b + 2 * a * a := by
        have ha4 : 0 < a ^ 4 := Nat.pow_pos ha_pos
        by_contra hle
        have hsq : (b * b + 2 * a * a) ^ 2 ≤ v * v := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have hsum_even : (b * b + 2 * a * a + v) % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, v = 2 * m + 1 := ⟨v / 2, by omega⟩
        have : (2 * k + 1) * (2 * k + 1) + 2 * a * a + (2 * m + 1) =
            2 * (2 * k * k + 2 * k + a * a + m + 1) := by ring
        rw [this]; exact Nat.mul_mod_right 2 _
      have hdiff_even : (b * b + 2 * a * a - v) % 2 = 0 := by omega
      set P := (b * b + 2 * a * a + v) / 2
      set Q := (b * b + 2 * a * a - v) / 2
      have hP2 : 2 * P = b * b + 2 * a * a + v := by omega
      have hQ2 : 2 * Q = b * b + 2 * a * a - v := by omega
      have hPQ_sum : P + Q = b * b + 2 * a * a := by omega
      have hPQ_mul : P * Q = 3 * a ^ 4 := by
        have h1 : (2 * P) * (2 * Q) = 12 * a ^ 4 := by
          rw [hP2, hQ2]
          zify [le_of_lt hv_lt]
          have hCZ : ((b : ℤ) * (b : ℤ) + 2 * (a : ℤ) * (a : ℤ)) ^ 2 =
              (v : ℤ) * (v : ℤ) + 12 * (a : ℤ) ^ 4 := by exact_mod_cast hC
          linarith
        linarith
      have hcop_PQ : Nat.Coprime P Q := by
        by_contra hnc
        set p := (Nat.gcd P Q).minFac
        have hp : p.Prime := Nat.minFac_prime hnc
        have hpP : p ∣ P := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left P Q)
        have hpQ : p ∣ Q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right P Q)
        have hp_a : p ∣ a := by
          have hp2 : p * p ∣ 3 * a ^ 4 := by rw [← hPQ_mul]; exact mul_dvd_mul hpP hpQ
          by_cases hp3 : p = 3
          · rw [hp3] at hp2 ⊢
            have : 3 ∣ a ^ 4 := by
              obtain ⟨k, hk⟩ := hp2
              exact ⟨k, by linarith⟩
            exact Nat.prime_three.dvd_of_dvd_pow this
          · have h1 : p ∣ 3 * a ^ 4 := dvd_trans (dvd_mul_right p p) hp2
            have h2 : p ∣ a ^ 4 := (hp.dvd_mul.mp h1).resolve_left fun h3 =>
              hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
            exact hp.dvd_of_dvd_pow h2
        have hp_b2 : p ∣ b * b := by
          have h1 : p ∣ b * b + 2 * a * a := by rw [← hPQ_sum]; exact dvd_add hpP hpQ
          have h2 : p ∣ 2 * a * a := dvd_mul_of_dvd_right hp_a (2 * a)
          exact (Nat.dvd_add_left h2).mp h1
        have hp_b : p ∣ b := (hp.dvd_mul.mp hp_b2).elim id id
        have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hp_a hp_b
        rw [hcop_ab] at hpg
        exact hp.not_dvd_one hpg
      rcases nat_coprime_mul_eq_prime_mul_pow4 Nat.prime_three hcop_PQ hPQ_mul with
        ⟨c, d, hPeq, hQeq, hcd, hcop_cd⟩ | ⟨c, d, hPeq, hQeq, hcd, hcop_cd⟩
      · have hc_pos : 0 < c := by
          by_contra hc0; have : c = 0 := by omega
          rw [this, zero_mul] at hcd; omega
        have hd_pos : 0 < d := by
          by_contra hd0; have : d = 0 := by omega
          rw [this, mul_zero] at hcd; omega
        have hc_lt : c < 2 * u1 := by
          have h1 : c ≤ a := by rw [← hcd]; exact Nat.le_mul_of_pos_right c hd_pos
          have h2 : a ≤ u1 := by rw [← hab]; exact Nat.le_mul_of_pos_right a hb_pos
          omega
        have hnext : b * b + 2 * c * c * d * d = 3 * c ^ 4 + d ^ 4 := by
          rw [hPeq, hQeq, ← hcd] at hPQ_sum; linarith
        exact ih c hc_lt d b hc_pos hd_pos hcop_cd hnext
      · have hc_pos : 0 < c := by
          by_contra hc0; have : c = 0 := by omega
          rw [this, zero_mul] at hcd; omega
        have hd_pos : 0 < d := by
          by_contra hd0; have : d = 0 := by omega
          rw [this, mul_zero] at hcd; omega
        have hc_lt : c < 2 * u1 := by
          have h1 : c ≤ a := by rw [← hcd]; exact Nat.le_mul_of_pos_right c hd_pos
          have h2 : a ≤ u1 := by rw [← hab]; exact Nat.le_mul_of_pos_right a hb_pos
          omega
        have hnext : b * b + 2 * c * c * d * d = 3 * c ^ 4 + d ^ 4 := by
          rw [hPeq, hQeq, ← hcd] at hPQ_sum; linarith
        exact ih c hc_lt d b hc_pos hd_pos hcop_cd hnext

/-- Curve #1 (`384c1`): `y² = (x + 1)(x² + 2)` has no solutions in `ℕ`. -/
theorem no_384c1 : ¬ ∃ x y : Nat, y * y = (x + 1) * (x * x + 2) := by
  rintro ⟨x, y, h⟩
  set g := Nat.gcd (x + 1) (x * x + 2)
  have hg_dvd3 : g ∣ 3 := by
    have hd1 : g ∣ x + 1 := Nat.gcd_dvd_left _ _
    have hd2 : g ∣ x * x + 2 := Nat.gcd_dvd_right _ _
    have hmul : g ∣ (x + 1) * (x + 1) := dvd_mul_of_dvd_left hd1 _
    -- `(x + 1)(x + 1) + 2 = (x^2 + 2) + 2(x + 1) - ...` better: `(x+1) * x + ...`:
    -- In ℤ: `(x^2 + 2) - (x + 1)(x - 1) = 3`.
    have hZ : (g : ℤ) ∣ 3 := by
      have h1 : (g : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast hd1
      have h2 : (g : ℤ) ∣ (x : ℤ) * (x : ℤ) + 2 := by exact_mod_cast hd2
      have h3 : (g : ℤ) ∣ ((x : ℤ) * (x : ℤ) + 2) - ((x : ℤ) + 1) * ((x : ℤ) - 1) :=
        dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
      convert h3 using 1; ring
    exact Int.natCast_dvd_natCast.mp hZ
  have hg13 : g = 1 ∨ g = 3 := (Nat.dvd_prime Nat.prime_three).mp hg_dvd3
  rcases hg13 with hg1 | hg3
  · have hcop : Nat.Coprime (x + 1) (x * x + 2) := hg1
    obtain ⟨v, hv⟩ := nat_coprime_mul_eq_pow hcop.symm
      (show (x * x + 2) * (x + 1) = y ^ 2 by rw [mul_comm, sq]; exact h.symm)
    rw [sq] at hv
    rcases (by omega : x = 0 ∨ 1 ≤ x) with rfl | hx1
    · have : v ≤ 1 ∨ 2 ≤ v := by omega
      rcases this with hle | hge <;> nlinarith
    · have hv_gt : x < v := by nlinarith
      have : (x + 1) * (x + 1) ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  · obtain ⟨A, hA⟩ : ∃ A, x + 1 = 3 * A := by
      have : 3 ∣ x + 1 := by rw [← hg3]; exact Nat.gcd_dvd_left _ _
      exact this
    obtain ⟨B, hB⟩ : ∃ B, x * x + 2 = 3 * B := by
      have : 3 ∣ x * x + 2 := by rw [← hg3]; exact Nat.gcd_dvd_right _ _
      exact this
    have hcop_AB : Nat.Coprime A B := by
      have h1 := Nat.gcd_mul_left 3 A B
      rw [← hA, ← hB] at h1
      have : 3 * 1 = 3 * Nat.gcd A B := by omega
      exact (Nat.mul_left_cancel (by omega : 0 < 3) this).symm
    have h3y : 3 ∣ y := by
      have h9 : 3 ∣ y ^ 2 := by
        rw [sq, h, hA, hB]; exact ⟨3 * A * B, by ring⟩
      exact Nat.prime_three.dvd_of_dvd_pow h9
    obtain ⟨y1, rfl⟩ := h3y
    have hAB_sq : A * B = y1 ^ 2 := by
      rw [hA, hB] at h
      have : 9 * (A * B) = 9 * y1 ^ 2 := by rw [sq]; linarith
      omega
    obtain ⟨u, hu⟩ := nat_coprime_mul_eq_pow hcop_AB hAB_sq
    obtain ⟨v, hv⟩ := nat_coprime_mul_eq_pow hcop_AB.symm (by rw [mul_comm]; exact hAB_sq)
    rw [sq] at hu hv
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this] at hu; omega
    have hq : v * v + 2 * u * u * 1 * 1 = 3 * u ^ 4 + 1 ^ 4 := by
      have hZ : (v : ℤ) * (v : ℤ) + 2 * (u : ℤ) * (u : ℤ) = 3 * (u : ℤ) ^ 4 + 1 := by
        have h1 : (x : ℤ) + 1 = 3 * ((u : ℤ) * (u : ℤ)) := by exact_mod_cast (hu ▸ hA)
        have h2 : (x : ℤ) * (x : ℤ) + 2 = 3 * ((v : ℤ) * (v : ℤ)) := by exact_mod_cast (hv ▸ hB)
        nlinarith
      have hN : v * v + 2 * u * u = 3 * u ^ 4 + 1 := by exact_mod_cast hZ
      simpa using hN
    exact no_quartic_384c1 u 1 v hu_pos (by omega) (Nat.coprime_one_right u) hq

private theorem no_quartic_320d1 :
    ∀ u v w : Nat, 0 < u → 0 < v → Nat.Coprime u v →
      w * w + 4 * u * u * v * v = 5 * u ^ 4 + v ^ 4 → False := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro v w hu hv hcop h
    -- Parity: `u` must be even, `v` and `w` odd.
    have hu_even : u % 2 = 0 := by
      by_contra hodd
      have hu1 : u % 2 = 1 := by omega
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hv2 with hv0 | hv1
      · -- `u` odd, `v` even: `w² ≡ 5 (mod 8)`, impossible!
        obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
        have h8 := congrArg (· % 8) h
        have hL : (w * w + 4 * (2 * m + 1) * (2 * m + 1) * (2 * k) * (2 * k)) % 8 = (w * w) % 8 := by
          have : 4 * (2 * m + 1) * (2 * m + 1) * (2 * k) * (2 * k) =
              8 * (2 * (2 * m + 1) * (2 * m + 1) * k * k) := by ring
          rw [this]; omega
        have hR : (5 * (2 * m + 1) ^ 4 + (2 * k) ^ 4) % 8 = 5 := by
          have : 5 * (2 * m + 1) ^ 4 + (2 * k) ^ 4 =
              8 * (10 * m ^ 4 + 20 * m ^ 3 + 15 * m ^ 2 + 5 * m + 2 * k ^ 4) + 5 := by ring
          rw [this]; omega
        have hw8 : (w * w) % 8 ≠ 5 := by
          have : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨
                 w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7 := by omega
          rcases this with hr | hr | hr | hr | hr | hr | hr | hr <;>
            (rw [Nat.mul_mod, hr]; decide)
        omega
      · -- `u` odd, `v` odd: `w² ≡ 2 (mod 4)`, impossible!
        obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, u = 2 * m + 1 := ⟨u / 2, by omega⟩
        have h4 := congrArg (· % 4) h
        have hL : (w * w + 4 * (2 * m + 1) * (2 * m + 1) * (2 * k + 1) * (2 * k + 1)) % 4 = (w * w) % 4 := by
          have : 4 * (2 * m + 1) * (2 * m + 1) * (2 * k + 1) * (2 * k + 1) =
              4 * ((2 * m + 1) ^ 2 * (2 * k + 1) ^ 2) := by ring
          rw [this]; omega
        have hR : (5 * (2 * m + 1) ^ 4 + (2 * k + 1) ^ 4) % 4 = 2 := by
          have : 5 * (2 * m + 1) ^ 4 + (2 * k + 1) ^ 4 =
              4 * (20 * m ^ 4 + 40 * m ^ 3 + 30 * m ^ 2 + 10 * m +
                   4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k + 1) + 2 := by ring
          rw [this]; omega
        have hw4 : (w * w) % 4 ≠ 2 := by
          have : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
          rcases this with hr | hr | hr | hr <;> (rw [Nat.mul_mod, hr]; decide)
        omega
    obtain ⟨u1, rfl⟩ : ∃ u1, u = 2 * u1 := ⟨u / 2, by omega⟩
    have hu1 : 0 < u1 := by omega
    have hv_odd : v % 2 = 1 := by
      by_contra hv0
      have h2 : 2 ∣ Nat.gcd (2 * u1) v := Nat.dvd_gcd (dvd_mul_right 2 u1) (by omega)
      rw [hcop] at h2; omega
    have hw_odd : w % 2 = 1 := by
      have h2 := congrArg (· % 2) h
      have hL : (w * w + 4 * (2 * u1) * (2 * u1) * v * v) % 2 = (w * w) % 2 := by
        have : 4 * (2 * u1) * (2 * u1) * v * v = 2 * (8 * u1 * u1 * v * v) := by ring
        rw [this]; omega
      have hR : (5 * (2 * u1) ^ 4 + v ^ 4) % 2 = 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
        have : 5 * (2 * u1) ^ 4 + (2 * k + 1) ^ 4 =
            2 * (40 * u1 ^ 4 + 8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring
        rw [this]; omega
      have : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases this with hw0 | hw1
      · rw [Nat.mul_mod, hw0] at hL; omega
      · exact hw1
    -- Factor `w² - (v² - 2 u²)² = 16 u1⁴` in `ℤ`.
    have hZ : (w : ℤ) ^ 2 - ((v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2) ^ 2 = 16 * (u1 : ℤ) ^ 4 := by
      have h0 : (w : ℤ) * (w : ℤ) + 4 * (2 * (u1 : ℤ)) * (2 * (u1 : ℤ)) * (v : ℤ) * (v : ℤ) =
          5 * (2 * (u1 : ℤ)) ^ 4 + (v : ℤ) ^ 4 := by exact_mod_cast h
      linarith
    have hdiff_odd : ((v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2) % 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (v : ℤ) = 2 * k + 1 := ⟨(v / 2 : Nat), by omega⟩
      rw [hk]; ring_nf; omega
    have hu1_4_pos : (0 : ℤ) < (u1 : ℤ) ^ 4 := by positivity
    have hpos1 : 0 < (w : ℤ) + ((v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2) := by nlinarith
    have hpos2 : 0 < (w : ℤ) - ((v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2) := by nlinarith
    have heven1 : 2 ∣ ((w : ℤ) + ((v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2)) := by omega
    have heven2 : 2 ∣ ((w : ℤ) - ((v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2)) := by omega
    obtain ⟨AZ, hAZ⟩ := heven1
    obtain ⟨BZ, hBZ⟩ := heven2
    have hAZ_pos : 0 < AZ := by omega
    have hBZ_pos : 0 < BZ := by omega
    obtain ⟨A, hAeq⟩ : ∃ A : Nat, (A : ℤ) = AZ := ⟨AZ.toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨B, hBeq⟩ : ∃ B : Nat, (B : ℤ) = BZ := ⟨BZ.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hAB_mul : A * B = 2 ^ 2 * u1 ^ 4 := by
      have h1 : (A : ℤ) * (B : ℤ) = (2 ^ 2 * u1 ^ 4 : Nat) := by
        push_cast; nlinarith
      exact_mod_cast h1
    have hAB_sum : A + B = w := by
      have : (A : ℤ) + (B : ℤ) = (w : ℤ) := by omega
      exact_mod_cast this
    have hAB_diff : (A : ℤ) - (B : ℤ) = (v : ℤ) ^ 2 - 2 * (2 * (u1 : ℤ)) ^ 2 := by omega
    have hcop_AB : Nat.Coprime A B := by
      by_contra hnc
      set p := (Nat.gcd A B).minFac
      have hp : p.Prime := Nat.minFac_prime hnc
      have hpA : p ∣ A := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left A B)
      have hpB : p ∣ B := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right A B)
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hpA hpB
        have : 2 ∣ w := by rw [← hAB_sum]; exact dvd_add hpA hpB
        omega
      have hp_u1 : p ∣ u1 := by
        have h1 : p ∣ 2 ^ 2 * u1 ^ 4 := by rw [← hAB_mul]; exact dvd_mul_of_dvd_left hpA B
        have h2 : p ∣ u1 ^ 4 := (hp.dvd_mul.mp h1).resolve_left fun h22 => by
          have : p ∣ 2 := hp.dvd_of_dvd_pow h22
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        exact hp.dvd_of_dvd_pow h2
      have hp_u : p ∣ 2 * u1 := dvd_mul_of_dvd_right hp_u1 2
      have hp_v2 : (p : ℤ) ∣ (v : ℤ) ^ 2 := by
        have h1 : (p : ℤ) ∣ (A : ℤ) - (B : ℤ) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr hpA) (Int.natCast_dvd_natCast.mpr hpB)
        rw [hAB_diff] at h1
        have h2 : (p : ℤ) ∣ 2 * (2 * (u1 : ℤ)) ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hp_u) (by norm_num)) 2
        have h3 := dvd_add h1 h2
        simpa using h3
      have hp_v : p ∣ v := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hp_v2)
      have hpg : p ∣ Nat.gcd (2 * u1) v := Nat.dvd_gcd hp_u hp_v
      rw [hcop] at hpg
      exact hp.not_dvd_one hpg
    -- Factor `A * B = 4 * u1⁴`
    rcases nat_coprime_mul_eq_pow2_mul_pow4 hcop_AB hAB_mul with
      ⟨a, b, rfl, rfl, hab, hcop_ab, hb_odd⟩ | ⟨a, b, rfl, rfl, hab, hcop_ab, hb_odd⟩
    · -- Case `A = 4 a⁴, B = b⁴`: `v² = 4 a⁴ + 8 a² b² - b⁴ ≡ 3 (mod 4)`, impossible!
      have hv2_eq : (v : ℤ) ^ 2 = 4 * (a : ℤ) ^ 4 + 8 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (b : ℤ) ^ 4 := by
        have hu1Z : (u1 : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
        rw [hu1Z] at hAB_diff
        push_cast at hAB_diff
        linarith
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) = 2 * k + 1 := ⟨(b / 2 : Nat), by omega⟩
      have hmod4 : ((v : ℤ) ^ 2) % 4 = 3 := by
        rw [hv2_eq, hk]; ring_nf; omega
      have : ((v : ℤ) ^ 2) % 4 = 1 := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, (v : ℤ) = 2 * m + 1 := ⟨(v / 2 : Nat), by omega⟩
        rw [hm]; ring_nf; omega
      omega
    · -- Case `A = b⁴, B = 4 a⁴`: `v² = b⁴ + 8 a² b² - 4 a⁴`, so `(b² + 4 a²)² - v² = 20 a⁴`.
      have ha_pos : 0 < a := by
        by_contra ha0; have : a = 0 := by omega
        rw [this, zero_mul] at hab; omega
      have hb_pos : 0 < b := by
        by_contra hb0; have : b = 0 := by omega
        rw [this, mul_zero] at hab; omega
      have hC : (b * b + 4 * a * a) ^ 2 = v * v + 20 * a ^ 4 := by
        have hu1Z : (u1 : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
        rw [hu1Z] at hAB_diff
        have hC_Z : ((b : ℤ) * (b : ℤ) + 4 * (a : ℤ) * (a : ℤ)) ^ 2 =
            (v : ℤ) * (v : ℤ) + 20 * (a : ℤ) ^ 4 := by
          push_cast at hAB_diff
          linear_combination hAB_diff
        exact_mod_cast hC_Z
      have hv_lt : v < b * b + 4 * a * a := by
        have ha4 : 0 < a ^ 4 := Nat.pow_pos ha_pos
        by_contra hle
        have hsq : (b * b + 4 * a * a) ^ 2 ≤ v * v := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have hsum_even : (b * b + 4 * a * a + v) % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, v = 2 * m + 1 := ⟨v / 2, by omega⟩
        have : (2 * k + 1) * (2 * k + 1) + 4 * a * a + (2 * m + 1) =
            2 * (2 * k * k + 2 * k + 2 * a * a + m + 1) := by ring
        rw [this]; exact Nat.mul_mod_right 2 _
      have hdiff_even : (b * b + 4 * a * a - v) % 2 = 0 := by omega
      set P := (b * b + 4 * a * a + v) / 2
      set Q := (b * b + 4 * a * a - v) / 2
      have hP2 : 2 * P = b * b + 4 * a * a + v := by omega
      have hQ2 : 2 * Q = b * b + 4 * a * a - v := by omega
      have hPQ_sum : P + Q = b * b + 4 * a * a := by omega
      have hPQ_mul : P * Q = 5 * a ^ 4 := by
        have h1 : (2 * P) * (2 * Q) = 20 * a ^ 4 := by
          rw [hP2, hQ2]
          zify [le_of_lt hv_lt]
          have hCZ : ((b : ℤ) * (b : ℤ) + 4 * (a : ℤ) * (a : ℤ)) ^ 2 =
              (v : ℤ) * (v : ℤ) + 20 * (a : ℤ) ^ 4 := by exact_mod_cast hC
          linarith
        linarith
      have hcop_PQ : Nat.Coprime P Q := by
        by_contra hnc
        set p := (Nat.gcd P Q).minFac
        have hp : p.Prime := Nat.minFac_prime hnc
        have hpP : p ∣ P := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left P Q)
        have hpQ : p ∣ Q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right P Q)
        have hp_a : p ∣ a := by
          have hp2 : p * p ∣ 5 * a ^ 4 := by rw [← hPQ_mul]; exact mul_dvd_mul hpP hpQ
          by_cases hp5 : p = 5
          · rw [hp5] at hp2 ⊢
            have : 5 ∣ a ^ 4 := by
              obtain ⟨k, hk⟩ := hp2
              exact ⟨k, by linarith⟩
            exact (by norm_num : Nat.Prime 5).dvd_of_dvd_pow this
          · have h1 : p ∣ 5 * a ^ 4 := dvd_trans (dvd_mul_right p p) hp2
            have h2 : p ∣ a ^ 4 := (hp.dvd_mul.mp h1).resolve_left fun h5 =>
              hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5)
            exact hp.dvd_of_dvd_pow h2
        have hp_b2 : p ∣ b * b := by
          have h1 : p ∣ b * b + 4 * a * a := by rw [← hPQ_sum]; exact dvd_add hpP hpQ
          have h2 : p ∣ 4 * a * a := dvd_mul_of_dvd_right hp_a (4 * a)
          exact (Nat.dvd_add_left h2).mp h1
        have hp_b : p ∣ b := (hp.dvd_mul.mp hp_b2).elim id id
        have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hp_a hp_b
        rw [hcop_ab] at hpg
        exact hp.not_dvd_one hpg
      rcases nat_coprime_mul_eq_prime_mul_pow4 (by norm_num : Nat.Prime 5) hcop_PQ hPQ_mul with
        ⟨c, d, hPeq, hQeq, hcd, hcop_cd⟩ | ⟨c, d, hPeq, hQeq, hcd, hcop_cd⟩
      · have hc_pos : 0 < c := by
          by_contra hc0; have : c = 0 := by omega
          rw [this, zero_mul] at hcd; omega
        have hd_pos : 0 < d := by
          by_contra hd0; have : d = 0 := by omega
          rw [this, mul_zero] at hcd; omega
        have hc_lt : c < 2 * u1 := by
          have h1 : c ≤ a := by rw [← hcd]; exact Nat.le_mul_of_pos_right c hd_pos
          have h2 : a ≤ u1 := by rw [← hab]; exact Nat.le_mul_of_pos_right a hb_pos
          omega
        have hnext : b * b + 4 * c * c * d * d = 5 * c ^ 4 + d ^ 4 := by
          rw [hPeq, hQeq, ← hcd] at hPQ_sum; linarith
        exact ih c hc_lt d b hc_pos hd_pos hcop_cd hnext
      · have hc_pos : 0 < c := by
          by_contra hc0; have : c = 0 := by omega
          rw [this, zero_mul] at hcd; omega
        have hd_pos : 0 < d := by
          by_contra hd0; have : d = 0 := by omega
          rw [this, mul_zero] at hcd; omega
        have hc_lt : c < 2 * u1 := by
          have h1 : c ≤ a := by rw [← hcd]; exact Nat.le_mul_of_pos_right c hd_pos
          have h2 : a ≤ u1 := by rw [← hab]; exact Nat.le_mul_of_pos_right a hb_pos
          omega
        have hnext : b * b + 4 * c * c * d * d = 5 * c ^ 4 + d ^ 4 := by
          rw [hPeq, hQeq, ← hcd] at hPQ_sum; linarith
        exact ih c hc_lt d b hc_pos hd_pos hcop_cd hnext

/-- Curve #2 (`320d1`): `y² = (x + 2)(x² + 1)` has no solutions in `ℕ`. -/
theorem no_320d1 : ¬ ∃ x y : Nat, y * y = (x + 2) * (x * x + 1) := by
  rintro ⟨x, y, h⟩
  set g := Nat.gcd (x + 2) (x * x + 1)
  have hg_dvd5 : g ∣ 5 := by
    have hd1 : g ∣ x + 2 := Nat.gcd_dvd_left _ _
    have hd2 : g ∣ x * x + 1 := Nat.gcd_dvd_right _ _
    have hZ : (g : ℤ) ∣ 5 := by
      have h1 : (g : ℤ) ∣ (x : ℤ) + 2 := by exact_mod_cast hd1
      have h2 : (g : ℤ) ∣ (x : ℤ) * (x : ℤ) + 1 := by exact_mod_cast hd2
      have h3 : (g : ℤ) ∣ ((x : ℤ) * (x : ℤ) + 1) - ((x : ℤ) + 2) * ((x : ℤ) - 2) :=
        dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
      convert h3 using 1; ring
    exact Int.natCast_dvd_natCast.mp hZ
  have hg15 : g = 1 ∨ g = 5 := (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hg_dvd5
  rcases hg15 with hg1 | hg5
  · have hcop : Nat.Coprime (x + 2) (x * x + 1) := hg1
    obtain ⟨v, hv⟩ := nat_coprime_mul_eq_pow hcop.symm
      (show (x * x + 1) * (x + 2) = y ^ 2 by rw [mul_comm, sq]; exact h.symm)
    rw [sq] at hv
    rcases (by omega : x = 0 ∨ 1 ≤ x) with rfl | hx1
    · simp at h
      have : y ≤ 1 ∨ 2 ≤ y := by omega
      rcases this with hle | hge <;> nlinarith
    · have hv_gt : x < v := by nlinarith
      have : (x + 1) * (x + 1) ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  · obtain ⟨A, hA⟩ : ∃ A, x + 2 = 5 * A := by
      have : 5 ∣ x + 2 := by rw [← hg5]; exact Nat.gcd_dvd_left _ _
      exact this
    obtain ⟨B, hB⟩ : ∃ B, x * x + 1 = 5 * B := by
      have : 5 ∣ x * x + 1 := by rw [← hg5]; exact Nat.gcd_dvd_right _ _
      exact this
    have hcop_AB : Nat.Coprime A B := by
      have h1 := Nat.gcd_mul_left 5 A B
      rw [← hA, ← hB] at h1
      have : 5 * 1 = 5 * Nat.gcd A B := by omega
      exact (Nat.mul_left_cancel (by omega : 0 < 5) this).symm
    have h5y : 5 ∣ y := by
      have h25 : 5 ∣ y ^ 2 := by
        rw [sq, h, hA, hB]; exact ⟨5 * A * B, by ring⟩
      exact (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h25
    obtain ⟨y1, rfl⟩ := h5y
    have hAB_sq : A * B = y1 ^ 2 := by
      rw [hA, hB] at h
      have : 25 * (A * B) = 25 * y1 ^ 2 := by rw [sq]; linarith
      omega
    obtain ⟨u, hu⟩ := nat_coprime_mul_eq_pow hcop_AB hAB_sq
    obtain ⟨v, hv⟩ := nat_coprime_mul_eq_pow hcop_AB.symm (by rw [mul_comm]; exact hAB_sq)
    rw [sq] at hu hv
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this] at hu; omega
    have hq : v * v + 4 * u * u * 1 * 1 = 5 * u ^ 4 + 1 ^ 4 := by
      have hZ : (v : ℤ) * (v : ℤ) + 4 * (u : ℤ) * (u : ℤ) = 5 * (u : ℤ) ^ 4 + 1 := by
        have h1 : (x : ℤ) + 2 = 5 * ((u : ℤ) * (u : ℤ)) := by exact_mod_cast (hu ▸ hA)
        have h2 : (x : ℤ) * (x : ℤ) + 1 = 5 * ((v : ℤ) * (v : ℤ)) := by exact_mod_cast (hv ▸ hB)
        nlinarith
      have hN : v * v + 4 * u * u = 5 * u ^ 4 + 1 := by exact_mod_cast hZ
      simpa using hN
    exact no_quartic_320d1 u 1 v hu_pos (by omega) (Nat.coprime_one_right u) hq

end RayoFOA
