import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.GCDMonoid.Basic
import RayoFOA.Proofs.Size14.Chunk5Helpers

/-!
# Size 14 Chunk 5 Rank-0 Elliptic Curve Proofs (0 `sorry`)

Unconditionally eliminates rank-0 elliptic curve premises from `Size14DiophantineHypotheses`:
1. `curve_rank0_ell10`: `∀ x y : Nat, (x + 1)^2 ≠ y^3 + 2*y` (Fermat infinite descent on `2a^4 + 1 = b^2`)
2. `curve_rank0_mordell9`: `∀ x y : Nat, (x + 1)^2 + 1 ≠ y^3` (`GaussianInt` UFD factorization)
-/

namespace RayoFOA

/-! ## 1. `h_ell_10`: `(x + 1)^2 ≠ y^3 + 2*y` (Fermat infinite descent) -/

private theorem coprime_mul_eq_pow4 {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 4) :
    (∃ r, a = r ^ 4) ∧ (∃ s, b = s ^ 4) := by
  have hsq : a * b = (c * c) * (c * c) := by ring_nf at h ⊢; exact h
  obtain ⟨⟨r1, hr1⟩, ⟨s1, hs1⟩⟩ := coprime_mul_eq_sq hcop hsq
  have hcop1 : Nat.Coprime r1 s1 :=
    Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
      have ha : p ∣ a := hr1 ▸ dvd_mul_of_dvd_left hp1 r1
      have hb : p ∣ b := hs1 ▸ dvd_mul_of_dvd_left hp2 s1
      have := Nat.dvd_gcd ha hb
      rw [hcop.gcd_eq_one] at this
      exact hpp.not_dvd_one this
  have hmul1 : r1 * s1 = c * c := by
    have hsq' : (r1 * s1) * (r1 * s1) = (c * c) * (c * c) := by
      calc (r1 * s1) * (r1 * s1) = (r1 * r1) * (s1 * s1) := by ring
        _ = a * b := by rw [← hr1, ← hs1]
        _ = (c * c) * (c * c) := hsq
    rcases lt_trichotomy (r1 * s1) (c * c) with hlt | heq | hgt
    · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
    · exact heq
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop1 hmul1
  exact ⟨⟨r, by rw [hr1, hr]; ring⟩, ⟨s, by rw [hs1, hs]; ring⟩⟩

/-- No `a ≥ 1, b : ℕ` satisfy `2 * a^4 + 1 = b^2` (Fermat infinite descent). -/
private theorem no_two_pow4_add_one_eq_sq : ∀ a : ℕ, 0 < a → ∀ b : ℕ, 2 * a ^ 4 + 1 ≠ b ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha b h
    have hb_odd : b % 2 = 1 := by
      rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · ring_nf at h; omega
      · omega
    obtain ⟨m, hm⟩ : ∃ m, b = 2 * m + 1 := ⟨b / 2, by omega⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; subst hm; have : 1 ≤ a ^ 4 := Nat.one_le_pow 4 a ha; omega
      · exact hpos
    have ha_even : 2 ∣ a := by
      have h2a4 : 2 ∣ a ^ 4 := by
        have : a ^ 4 = 2 * (m * (m + 1)) := by subst hm; ring_nf at h ⊢; omega
        exact ⟨_, this⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2a4
    obtain ⟨a', rfl⟩ := ha_even
    have ha'_pos : 0 < a' := by omega
    have hmul : m * (m + 1) = 8 * a' ^ 4 := by
      subst hm; ring_nf at h ⊢; omega
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h8m : 8 ∣ k + k := by
        have hcop2 : Nat.Coprime 8 (k + k + 1) := by
          exact Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
            have hp2' : p = 2 := by
              have hle := Nat.le_of_dvd (by decide) hp1
              have := hpp.two_le
              rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rfl
              · omega
              · exact absurd hpp (by decide)
              · omega
              · exact absurd hpp (by decide)
              · omega
              · exact absurd hpp (by decide)
            subst hp2'; omega
        exact hcop2.dvd_of_dvd_mul_right ⟨a' ^ 4, hmul⟩
      obtain ⟨c, hc⟩ := h8m
      have hmul' : c * (8 * c + 1) = a' ^ 4 := by
        have : 8 * (c * (8 * c + 1)) = 8 * (a' ^ 4) := by
          rw [← hmul, hc]; ring
        omega
      have hcop_c : Nat.Coprime c (8 * c + 1) :=
        Nat.coprime_of_dvd fun p hpp hp1 hp2 =>
          hpp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp1 8)).mp hp2)
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_pow4 hcop_c hmul'
      have hu_pos : 0 < u := by
        rcases Nat.eq_zero_or_pos u with rfl | hpos
        · simp at hu; subst hu; omega
        · exact hpos
      have hv_odd : v % 2 = 1 := by
        rcases Nat.even_or_odd v with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · ring_nf at hv; omega
        · omega
      have hv1 : 1 ≤ v ^ 2 := by
        have : 1 ≤ v := by omega
        nlinarith
      have h4_dvd : 4 ∣ v ^ 2 - 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, v = 2 * t + 1 := ⟨v / 2, by omega⟩
        have : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by zify [hv1]; ring
        exact ⟨_, this⟩
      have h2_dvd : 2 ∣ v ^ 2 + 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, v = 2 * t + 1 := ⟨v / 2, by omega⟩
        exact ⟨2 * t * t + 2 * t + 1, by ring⟩
      obtain ⟨p, hp⟩ := h4_dvd
      obtain ⟨q, hq⟩ := h2_dvd
      have hq_eq : q = 2 * p + 1 := by omega
      have hpq : p * q = u ^ 4 := by
        have hv4 : (v ^ 2 - 1) * (v ^ 2 + 1) = 8 * u ^ 4 := by
          have hv4z : ((v : ℤ) ^ 2 - 1) * ((v : ℤ) ^ 2 + 1) = 8 * (u : ℤ) ^ 4 := by
            have hcz : (c : ℤ) = (u : ℤ) ^ 4 := by exact_mod_cast hu
            have hvz : 8 * (c : ℤ) + 1 = (v : ℤ) ^ 4 := by exact_mod_cast hv
            linear_combination -hvz + 8 * hcz
          zify [hv1]; exact hv4z
        have h8 : 8 * (p * q) = 8 * (u ^ 4) := by
          calc 8 * (p * q) = (4 * p) * (2 * q) := by ring
            _ = (v ^ 2 - 1) * (v ^ 2 + 1) := by rw [← hp, ← hq]
            _ = 8 * u ^ 4 := hv4
        omega
      have hcop_pq : Nat.Coprime p q := by
        rw [hq_eq]
        exact Nat.coprime_of_dvd fun pr hpr h1 h2 =>
          hpr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h1 2)).mp h2)
      obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := coprime_mul_eq_pow4 hcop_pq hpq
      have hs_pos : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · simp at hs; subst hs; simp at hpq
          have : 0 < u ^ 4 := Nat.pow_pos hu_pos; omega
        · exact hpos
      have hs_lt : s < 2 * a' := by
        have h1 : s ^ 4 ≤ u ^ 4 := by
          rw [← hs, ← hpq]; exact Nat.le_mul_of_pos_right p (by omega)
        have h2 : u ^ 4 ≤ a' ^ 4 := by
          rw [← hu, ← hmul']; exact Nat.le_mul_of_pos_right c (by omega)
        have h3 : s ≤ a' := by
          by_contra hgt
          have : a' + 1 ≤ s := by omega
          have : (a' + 1) ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left this 4
          have : a' ^ 4 < (a' + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by decide)
          omega
        omega
      exact ih s hs_lt hs_pos (r ^ 2) (by rw [← hs, ← hq_eq, hr]; ring)
    · have h8m : 8 ∣ 2 * k + 2 := by
        have hcop2 : Nat.Coprime 8 (2 * k + 1) := by
          exact Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
            have hp2' : p = 2 := by
              have hle := Nat.le_of_dvd (by decide) hp1
              have := hpp.two_le
              rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rfl
              · omega
              · exact absurd hpp (by decide)
              · omega
              · exact absurd hpp (by decide)
              · omega
              · exact absurd hpp (by decide)
            subst hp2'; omega
        exact hcop2.dvd_of_dvd_mul_right ⟨a' ^ 4, by rw [Nat.mul_comm, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at hmul; exact hmul⟩
      obtain ⟨c, hc⟩ := h8m
      have hmul' : (2 * k + 1) * c = a' ^ 4 := by
        have : 8 * ((2 * k + 1) * c) = 8 * (a' ^ 4) := by
          calc 8 * ((2 * k + 1) * c) = (2 * k + 1) * (8 * c) := by ring
            _ = (2 * k + 1) * (2 * k + 1 + 1) := by rw [← hc]
            _ = 8 * a' ^ 4 := hmul
        omega
      have hcop_c : Nat.Coprime (2 * k + 1) c :=
        Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
          have : p ∣ 8 * c := dvd_mul_of_dvd_right hp2 8
          rw [← hc] at this
          have hsub : 2 * k + 2 = (2 * k + 1) + 1 := by omega
          rw [hsub] at this
          exact hpp.not_dvd_one ((Nat.dvd_add_right hp1).mp this)
      obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := coprime_mul_eq_pow4 hcop_c hmul'
      have hv4 : v ^ 4 + 1 = 8 * u ^ 4 := by rw [← hv, ← hu]; omega
      rcases Nat.even_or_odd v with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · ring_nf at hv4; omega
      · ring_nf at hv4; omega

theorem curve_rank0_ell10 (x y : ℕ) : (x + 1) ^ 2 ≠ y ^ 3 + 2 * y := by
  intro h
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hx_even : 2 ∣ x + 1 := by
      have : 2 ∣ (x + 1) * (x + 1) := ⟨2 * k * (2 * k * k + 1), by ring_nf at h ⊢; omega⟩
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp this |>.elim id id
    obtain ⟨w, hw⟩ := hx_even
    have hmul : k * (2 * k * k + 1) = w * w := by
      have : 4 * (w * w) = 4 * (k * (2 * k * k + 1)) := by
        calc 4 * (w * w) = (2 * w) ^ 2 := by ring
          _ = (x + 1) ^ 2 := by rw [← hw]
          _ = (k + k) ^ 3 + 2 * (k + k) := h
          _ = 4 * (k * (2 * k * k + 1)) := by ring
      omega
    have hcop : Nat.Coprime k (2 * k * k + 1) :=
      Nat.coprime_of_dvd fun p hpp hp1 hp2 =>
        hpp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1 2) k)).mp hp2)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := coprime_mul_eq_sq hcop hmul
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp at ha; subst ha; simp at h
      · exact hpos
    exact no_two_pow4_add_one_eq_sq a ha_pos b (by
      have hb' : 2 * k * k + 1 = b ^ 2 := by simpa [sq] using hb
      rw [← hb', ha]; ring)
  · have hmul : (2 * k + 1) * ((2 * k + 1) * (2 * k + 1) + 2) = (x + 1) * (x + 1) := by
      ring_nf at h ⊢; omega
    have hcop : Nat.Coprime (2 * k + 1) ((2 * k + 1) * (2 * k + 1) + 2) :=
      Nat.coprime_of_dvd fun p hpp hp1 hp2 => by
        have h2 : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hp1 (2 * k + 1))).mp hp2
        have hp2' : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2
        subst hp2'; omega
    obtain ⟨_, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hmul
    match k with
    | 0 => exact no_sq_between_nat 1 3 s (by omega) (by omega) hs.symm
    | m + 1 =>
      exact no_sq_between_nat (2 * (m + 1) + 1) ((2 * (m + 1) + 1) * (2 * (m + 1) + 1) + 2) s
        (by nlinarith) (by nlinarith) hs.symm

/-! ## 2. `h_mordell_9`: `(x + 1)^2 + 1 ≠ y^3` (Euler 1738 via `GaussianInt`) -/

private theorem gaussian_unit_is_cube (u : GaussianIntˣ) : ∃ v : GaussianInt, (u : GaussianInt) = v ^ 3 := by
  have hnorm : (u : GaussianInt).norm = 1 := by
    have h1 : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv]; rfl
    have hnn1 : 0 ≤ (u : GaussianInt).norm := Zsqrtd.norm_nonneg (by decide) _
    have hnn2 : 0 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := Zsqrtd.norm_nonneg (by decide) _
    have hpos2 : 1 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
      rcases lt_or_ge ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm 1 with hlt | hge
      · have h0 : ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 0 := by omega
        rw [h0] at h1; norm_num at h1
      · exact hge
    nlinarith
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simpa [Zsqrtd.norm, sq] using hnorm
  have hre : (u : GaussianInt).re = 1 ∨ (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 := by
    have h1 : (u : GaussianInt).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u : GaussianInt).im]
    have hlt2 : (u : GaussianInt).re < 2 := by by_contra h; push Not at h; nlinarith
    have hgt2 : -2 < (u : GaussianInt).re := by by_contra h; push Not at h; nlinarith
    omega
  rcases hre with h1 | h1 | h1
  · have him : (u : GaussianInt).im = 0 := by nlinarith
    exact ⟨1, by ext <;> simp [h1, him]⟩
  · have him : (u : GaussianInt).im = 0 := by nlinarith
    exact ⟨-1, by ext <;> simp [h1, him, pow_succ]⟩
  · have him : (u : GaussianInt).im = 1 ∨ (u : GaussianInt).im = -1 := by
      rw [h1] at hsq
      have hlt2 : (u : GaussianInt).im < 2 := by by_contra h; push Not at h; nlinarith
      have hgt2 : -2 < (u : GaussianInt).im := by by_contra h; push Not at h; nlinarith
      have hne0 : (u : GaussianInt).im ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
      omega
    rcases him with h2 | h2
    · exact ⟨⟨0, -1⟩, by ext <;> simp [h1, h2, pow_succ]⟩
    · exact ⟨⟨0, 1⟩, by ext <;> simp [h1, h2, pow_succ]⟩

theorem curve_rank0_mordell9 (x y : ℕ) : (x + 1) ^ 2 + 1 ≠ y ^ 3 := by
  intro h
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  have hy_odd : y % 2 = 1 := by
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : ((x + 1) ^ 2 + 1) % 4 = 0 := by rw [h]; ring_nf; omega
      rcases Nat.even_or_odd (x + 1) with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        (rw [hm] at this; ring_nf at this; omega)
    · omega
  set α : GaussianInt := ⟨(x : ℤ) + 1, 1⟩
  set β : GaussianInt := ⟨(x : ℤ) + 1, -1⟩
  have hmul : α * β = ((y : ℤ) : GaussianInt) ^ 3 := by
    ext
    · simp only [α, β, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
        Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      zify at h; norm_num; linear_combination h
    · simp only [α, β, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
        Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      ring
  have hgcd_unit : IsUnit (gcd α β) := by
    set g := gcd α β
    have hgα : g ∣ α := gcd_dvd_left α β
    have hgβ : g ∣ β := gcd_dvd_right α β
    have hg2i : g ∣ (⟨0, 2⟩ : GaussianInt) := by
      have : (⟨0, 2⟩ : GaussianInt) = α - β := by ext <;> simp [α, β]
      rw [this]; exact dvd_sub hgα hgβ
    have hnorm4 : g.norm ∣ 4 := by
      obtain ⟨q, hq⟩ := hg2i
      exact ⟨q.norm, by rw [← Zsqrtd.norm_mul, ← hq]; rfl⟩
    have hg_y3 : g ∣ ((y : ℤ) : GaussianInt) ^ 3 := by
      rw [← hmul]; exact dvd_mul_of_dvd_left hgα β
    have hnorm_y : g.norm ∣ (y : ℤ) ^ 6 := by
      obtain ⟨q, hq⟩ := hg_y3
      have hny : (((y : ℤ) : GaussianInt) ^ 3).norm = (y : ℤ) ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul, Zsqrtd.norm_intCast]; ring
      exact ⟨q.norm, by rw [← Zsqrtd.norm_mul, ← hq, hny]⟩
    have hgnn : 0 ≤ g.norm := Zsqrtd.norm_nonneg (by decide) g
    have hgn1 : g.norm = 1 := by
      obtain ⟨k4, hk4⟩ := hnorm4
      have hk4_pos : 0 < k4 := by nlinarith
      have hle4 : g.norm ≤ 4 := by nlinarith
      obtain ⟨ky, hky⟩ := hnorm_y
      have hy6_odd : (y : ℤ) ^ 6 % 2 = 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t + 1 := ⟨y / 2, by omega⟩
        push_cast; ring_nf; omega
      have hodd_gn : g.norm % 2 = 1 := by
        by_contra hev
        have h2g : 2 ∣ g.norm := by omega
        obtain ⟨m, hm⟩ := h2g
        rw [hm, mul_assoc] at hky; omega
      have : g.norm = 1 ∨ g.norm = 3 := by omega
      rcases this with h1 | h3
      · exact h1
      · rw [h3] at hk4; omega
    exact Zsqrtd.norm_eq_one_iff.mp (by rw [hgn1]; rfl)
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hmul
  rcases hw with ⟨u, hu⟩
  obtain ⟨v, hv⟩ := gaussian_unit_is_cube u
  set z : GaussianInt := w * v
  have hz : α = z ^ 3 := by
    calc α = w ^ 3 * (u : GaussianInt) := hu.symm
      _ = w ^ 3 * v ^ 3 := by rw [hv]
      _ = (w * v) ^ 3 := (mul_pow w v 3).symm
  have him : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 1 := by
    have h1 := congrArg Zsqrtd.im hz
    simp only [α, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1
    linear_combination -h1
  have hre : z.re * (z.re ^ 2 - 3 * z.im ^ 2) = (x : ℤ) + 1 := by
    have h1 := congrArg Zsqrtd.re hz
    simp only [α, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1
    linear_combination -h1
  have hzim : z.im = 1 ∨ z.im = -1 := by
    have hd : z.im ∣ 1 := ⟨3 * z.re ^ 2 - z.im ^ 2, him.symm⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hzim with h1 | h1
  · rw [h1] at him; omega
  · rw [h1] at him
    have hzre : z.re = 0 := by nlinarith
    rw [hzre] at hre; omega

/-! ## 3. `h_mordell_8`: `x^2 + x + 3 ≠ y^3` via `ℤ[(1 + √(-11))/2]` -/

/-- Ring of integers `ℤ[ω]` of `ℚ(√(-11))`, where `ω = (1 + √(-11))/2` satisfies `ω^2 = ω - 3`. -/
@[ext]
private structure O11 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace O11

private def norm (x : O11) : ℤ := x.re ^ 2 + x.re * x.im + 3 * x.im ^ 2
private def conj (x : O11) : O11 := ⟨x.re + x.im, -x.im⟩

private instance : Zero O11 := ⟨⟨0, 0⟩⟩
private instance : One O11 := ⟨⟨1, 0⟩⟩
private instance : Add O11 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg O11 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub O11 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul O11 := ⟨fun x y => ⟨x.re * y.re - 3 * x.im * y.im,
  x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : O11).re = 0 := rfl
@[simp] private lemma zero_im : (0 : O11).im = 0 := rfl
@[simp] private lemma one_re : (1 : O11).re = 1 := rfl
@[simp] private lemma one_im : (1 : O11).im = 0 := rfl
@[simp] private lemma add_re (x y : O11) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : O11) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : O11) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : O11) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : O11) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : O11) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : O11) : (x * y).re = x.re * y.re - 3 * x.im * y.im := rfl
@[simp] private lemma mul_im (x y : O11) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

private instance : CommRing O11 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

private lemma norm_mul (x y : O11) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_re, mul_im]; ring

private lemma norm_nonneg (x : O11) : 0 ≤ x.norm := by
  have h : 4 * x.norm = (2 * x.re + x.im) ^ 2 + 11 * x.im ^ 2 := by simp only [norm]; ring
  nlinarith [sq_nonneg (2 * x.re + x.im), sq_nonneg x.im]

private lemma norm_eq_zero (x : O11) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : (2 * x.re + x.im) ^ 2 + 11 * x.im ^ 2 = 0 := by
      have : 4 * x.norm = (2 * x.re + x.im) ^ 2 + 11 * x.im ^ 2 := by simp only [norm]; ring
      linarith
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re + x.im), sq_nonneg x.im]
    have hre : x.re = 0 := by rw [him] at h4; nlinarith
    ext <;> simp [hre, him]
  · rintro rfl; rfl

private lemma mul_conj (x : O11) : x * x.conj = ⟨x.norm, 0⟩ := by
  ext <;> simp [conj, norm] <;> ring

private instance : Nontrivial O11 := ⟨⟨0, 1, by decide⟩⟩

private instance : NoZeroDivisors O11 where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn : a.norm * b.norm = 0 := by rw [← norm_mul, h]; rfl
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((norm_eq_zero a).mp ha)
    · exact Or.inr ((norm_eq_zero b).mp hb)

private def ediv (a b : O11) : O11 :=
  let d := b.norm
  if d = 0 then 0
  else
    let p := a * b.conj
    let q2 := (2 * p.im + d) / (2 * d)
    let r2 := p.im - d * q2
    let q1 := (2 * p.re + r2 + d) / (2 * d)
    ⟨q1, q2⟩

private lemma norm_rem_lt (a b : O11) (hb : b ≠ 0) : (a - b * ediv a b).norm < b.norm := by
  set d := b.norm
  have hd_pos : 0 < d := by
    have hnn := norm_nonneg b
    have hne : d ≠ 0 := fun h => hb ((norm_eq_zero b).mp h)
    omega
  set p := a * b.conj
  set q2 := (2 * p.im + d) / (2 * d)
  set r2 := p.im - d * q2
  set q1 := (2 * p.re + r2 + d) / (2 * d)
  set r1 := p.re - d * q1
  have hdiv : ediv a b = ⟨q1, q2⟩ := by
    unfold ediv
    have hne : d ≠ 0 := by omega
    simp [d, hne, p, q2, r2, q1]
  have hrem_conj : (a - b * ediv a b) * b.conj = ⟨r1, r2⟩ := by
    have h1 : (a - b * ediv a b) * b.conj = p - ediv a b * (b * b.conj) := by
      simp only [p]; ring
    rw [h1, mul_conj, hdiv]
    ext <;> simp [r1, r2, d] <;> ring
  have hrem2_bounds : -d ≤ 2 * r2 ∧ 2 * r2 ≤ d := by
    have hmod : (2 * p.im + d) % (2 * d) = (2 * p.im + d) - (2 * d) * q2 := Int.emod_def _ _
    have hlo : 0 ≤ (2 * p.im + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * p.im + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    constructor <;> linarith
  have hrem1_bounds : -d ≤ 2 * r1 + r2 ∧ 2 * r1 + r2 ≤ d := by
    have hmod : (2 * p.re + r2 + d) % (2 * d) = (2 * p.re + r2 + d) - (2 * d) * q1 := Int.emod_def _ _
    have hlo : 0 ≤ (2 * p.re + r2 + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * p.re + r2 + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
    constructor <;> linarith
  have hsq1 : (2 * r1 + r2) ^ 2 ≤ d ^ 2 := by nlinarith
  have hsq2 : 4 * r2 ^ 2 ≤ d ^ 2 := by nlinarith
  have hnr : 16 * (⟨r1, r2⟩ : O11).norm ≤ 15 * d ^ 2 := by
    have hid : 16 * (⟨r1, r2⟩ : O11).norm = 4 * (2 * r1 + r2) ^ 2 + 11 * (4 * r2 ^ 2) := by
      simp only [norm]; ring
    linarith
  have hprod : (a - b * ediv a b).norm * d = (⟨r1, r2⟩ : O11).norm := by
    have hcb : b.conj.norm = d := by simp only [conj, norm, d]; ring
    rw [← hcb, ← norm_mul, hrem_conj]
  nlinarith

private noncomputable instance : EuclideanDomain O11 where
  quotient := ediv
  quotient_zero a := by simp [ediv, norm]
  remainder a b := a - b * ediv a b
  quotient_mul_add_remainder_eq a b := by ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun x : O11 => x.norm.natAbs) wellFounded_lt
  remainder_lt a b hb := by
    have hlt := norm_rem_lt a b hb
    have hnn1 := norm_nonneg (a - b * ediv a b)
    have hnn2 := norm_nonneg b
    omega
  mul_left_not_lt a b hb := by
    have hnn1 := norm_nonneg a
    have hpos2 : 1 ≤ b.norm := by
      have hnn2 := norm_nonneg b
      have hne : b.norm ≠ 0 := fun h => hb ((norm_eq_zero b).mp h)
      omega
    have hnm := norm_mul a b
    have hle : a.norm ≤ (a * b).norm := by nlinarith
    have hnn3 := norm_nonneg (a * b)
    omega

private lemma isUnit_of_norm_eq_one (x : O11) (hx : x.norm = 1) : IsUnit x := by
  have h4 : (2 * x.re + x.im) ^ 2 + 11 * x.im ^ 2 = 4 := by
    have : 4 * x.norm = (2 * x.re + x.im) ^ 2 + 11 * x.im ^ 2 := by simp only [norm]; ring
    linarith
  have him : x.im = 0 := by
    by_contra hne
    have hge : 1 ≤ x.im ^ 2 := by rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    nlinarith [sq_nonneg (2 * x.re + x.im)]
  rw [him] at h4
  have hre : x.re = 1 ∨ x.re = -1 := by
    have hlt : x.re < 2 := by by_contra h; push Not at h; nlinarith
    have hgt : -2 < x.re := by by_contra h; push Not at h; nlinarith
    have hne0 : x.re ≠ 0 := by intro h0; rw [h0] at h4; norm_num at h4
    omega
  rcases hre with h1 | h1
  · have hx1 : x = 1 := by ext <;> simp [h1, him]
    rw [hx1]; exact isUnit_one
  · have hx1 : x = -1 := by ext <;> simp [h1, him]
    rw [hx1]; exact isUnit_one.neg

private lemma unit_is_cube (u : O11ˣ) : ∃ v : O11, (u : O11) = v ^ 3 := by
  have hnorm : (u : O11).norm = 1 := by
    have h1 : (u : O11).norm * ((u⁻¹ : O11ˣ) : O11).norm = 1 := by
      rw [← norm_mul, Units.mul_inv]; rfl
    have hnn1 := norm_nonneg (u : O11)
    have hnn2 := norm_nonneg ((u⁻¹ : O11ˣ) : O11)
    have hpos2 : 1 ≤ ((u⁻¹ : O11ˣ) : O11).norm := by
      rcases lt_or_ge ((u⁻¹ : O11ˣ) : O11).norm 1 with hlt | hge
      · have h0 : ((u⁻¹ : O11ˣ) : O11).norm = 0 := by omega
        rw [h0] at h1; norm_num at h1
      · exact hge
    nlinarith
  have h4 : (2 * (u : O11).re + (u : O11).im) ^ 2 + 11 * (u : O11).im ^ 2 = 4 := by
    have : 4 * (u : O11).norm = (2 * (u : O11).re + (u : O11).im) ^ 2 + 11 * (u : O11).im ^ 2 := by
      simp only [norm]; ring
    linarith
  have him : (u : O11).im = 0 := by
    by_contra hne
    have hge : 1 ≤ (u : O11).im ^ 2 := by rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    nlinarith [sq_nonneg (2 * (u : O11).re + (u : O11).im)]
  rw [him] at h4
  have hre : (u : O11).re = 1 ∨ (u : O11).re = -1 := by
    have hlt : (u : O11).re < 2 := by by_contra h; push Not at h; nlinarith
    have hgt : -2 < (u : O11).re := by by_contra h; push Not at h; nlinarith
    have hne0 : (u : O11).re ≠ 0 := by intro h0; rw [h0] at h4; norm_num at h4
    omega
  rcases hre with h1 | h1
  · exact ⟨1, by ext <;> simp [h1, him]⟩
  · exact ⟨-1, by ext <;> simp [h1, him, pow_succ]⟩

end O11

theorem curve_rank0_mordell8 (x y : ℕ) : x ^ 2 + x + 3 ≠ y ^ 3 := by
  intro h
  let : GCDMonoid O11 := EuclideanDomain.gcdMonoid O11
  set α : O11 := ⟨(x : ℤ), 1⟩
  set β : O11 := ⟨(x : ℤ) + 1, -1⟩
  set yc : O11 := ⟨(y : ℤ), 0⟩
  have hmul : α * β = yc ^ 3 := by
    ext
    · simp only [α, β, yc, pow_succ, pow_zero, one_mul, O11.mul_re, O11.mul_im]
      zify at h; linear_combination h
    · simp only [α, β, yc, pow_succ, pow_zero, one_mul, O11.mul_re, O11.mul_im]
      ring
  have hgcd_unit : IsUnit (gcd α β) := by
    set g := gcd α β
    have hgα : g ∣ α := gcd_dvd_left α β
    have hgβ : g ∣ β := gcd_dvd_right α β
    have hgdiff : g ∣ (⟨-1, 2⟩ : O11) := by
      have : (⟨-1, 2⟩ : O11) = α - β := by ext <;> simp [α, β]
      rw [this]; exact dvd_sub hgα hgβ
    have hnorm11 : g.norm ∣ 11 := by
      obtain ⟨q, hq⟩ := hgdiff
      exact ⟨q.norm, by rw [← O11.norm_mul, ← hq]; rfl⟩
    have hnorm_alpha : g.norm ∣ (y : ℤ) ^ 3 := by
      obtain ⟨q, hq⟩ := hgα
      have hna : α.norm = (y : ℤ) ^ 3 := by
        simp only [α, O11.norm]; zify at h; linear_combination h
      exact ⟨q.norm, by rw [← O11.norm_mul, ← hq, hna]⟩
    have hgnn : 0 ≤ g.norm := O11.norm_nonneg g
    have hgn1 : g.norm = 1 := by
      obtain ⟨k, hk⟩ := hnorm11
      have hk_pos : 0 < k := by nlinarith
      have hgn_cases : g.norm = 1 ∨ g.norm = 11 := by
        have hle : g.norm ≤ 11 := by nlinarith
        have hne0 : g.norm ≠ 0 := by intro h0; rw [h0] at hk; norm_num at hk
        interval_cases hgn : g.norm <;> omega
      rcases hgn_cases with h1 | h11
      · exact h1
      · -- `11 ∣ y^3 → 11 ∣ y → 121 ∣ y^3 = x^2 + x + 3 → 121 ∣ (2x + 1)^2 + 11`, impossible!
        exfalso
        rw [h11] at hnorm_alpha
        have h11y : (11 : ℤ) ∣ (y : ℤ) := by
          have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
          exact hp.dvd_of_dvd_pow hnorm_alpha
        obtain ⟨m, hm⟩ := h11y
        have h121 : (121 : ℤ) ∣ (2 * (x : ℤ) + 1) ^ 2 + 11 := by
          refine ⟨4 * 11 * m ^ 3, ?_⟩
          have hz : (x : ℤ) ^ 2 + (x : ℤ) + 3 = (y : ℤ) ^ 3 := by exact_mod_cast h
          rw [hm] at hz
          linear_combination 4 * hz
        have h11_2x1 : (11 : ℤ) ∣ 2 * (x : ℤ) + 1 := by
          have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
          have h11sq : (11 : ℤ) ∣ (2 * (x : ℤ) + 1) ^ 2 := by
            obtain ⟨t, ht⟩ := h121
            exact ⟨11 * t - 1, by linarith⟩
          exact hp.dvd_of_dvd_pow h11sq
        obtain ⟨s, hs⟩ := h11_2x1
        obtain ⟨t, ht⟩ := h121
        rw [hs] at ht
        ring_nf at ht
        omega
    exact O11.isUnit_of_norm_eq_one g hgn1
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hmul
  rcases hw with ⟨u, hu⟩
  obtain ⟨v, hv⟩ := O11.unit_is_cube u
  set z : O11 := w * v
  have hz : α = z ^ 3 := by
    calc α = w ^ 3 * (u : O11) := hu.symm
      _ = w ^ 3 * v ^ 3 := by rw [hv]
      _ = (w * v) ^ 3 := (mul_pow w v 3).symm
  have him : z.im * (3 * z.re ^ 2 + 3 * z.re * z.im - 2 * z.im ^ 2) = 1 := by
    have h1 := congrArg O11.im hz
    simp only [α, pow_succ, pow_zero, one_mul, O11.mul_re, O11.mul_im] at h1
    linear_combination -h1
  have hzim : z.im = 1 ∨ z.im = -1 := by
    have hd : z.im ∣ 1 := ⟨3 * z.re ^ 2 + 3 * z.re * z.im - 2 * z.im ^ 2, him.symm⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hzim with h1 | h1
  · rw [h1] at him
    have hprod : z.re * (z.re + 1) = 1 := by linarith
    have hdiv2 : (2 : ℤ) ∣ z.re * (z.re + 1) := by
      rcases Int.even_or_odd z.re with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (z.re + 1), by rw [hk]; ring⟩
      · exact ⟨z.re * (k + 1), by rw [hk]; ring⟩
    rw [hprod] at hdiv2
    omega
  · rw [h1] at him
    omega

end RayoFOA
