import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.ModCases
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas


/-!
# Mordell

The Mordell curve `x^2 = y^3 + 2` has no solutions in non-negative integers.
(Indeed its only integer solutions are `(x, y) = (±1, -1)`.)

The proof below follows Brauer's argument: after shifting the cubed variable
by `1`, the equation becomes a norm equation `a^2 + 6z^2 = (z + 1)^3` in
`ℤ[√-6]`. The two conjugate factors are coprime ideals whose product is a
cube; since every ideal class in `ℚ(√-6)` has order dividing `2` (the
Minkowski bound is `< 4`, and the prime ideals above the ramified primes
`2` and `3` square to principal ideals), each factor is a cube of an element.
Comparing coefficients then forces `z = 0`, contradicting `z = b + 1 ≥ 1`.
-/

open scoped NumberField nonZeroDivisors

noncomputable section
namespace MordellAux

instance : Fact (¬ IsSquare (-6 : ℚ)) := ⟨fun h => by
  obtain ⟨x, hx⟩ := h; nlinarith [sq_nonneg x]⟩

abbrev K6 := QuadraticAlgebra ℚ (-6) 0

instance : NumberField K6 where

theorem finrankK6 : Module.finrank ℚ K6 = 2 := by
  simp [Module.finrank, QuadraticAlgebra.rank_eq_two]

theorem omega_sq : (QuadraticAlgebra.omega : K6) ^ 2 = -6 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]; simp

theorem normK6 (z : K6) : Algebra.norm ℚ z = z.re ^ 2 + 6 * z.im ^ 2 := by
  have h := QuadraticAlgebra.det_toLinearMap_eq_norm (a := (-6 : ℚ)) (b := (0 : ℚ)) z
  rw [Algebra.norm_apply]
  rw [show (Algebra.lmul ℚ K6) z = DistribSMul.toLinearMap ℚ K6 z from rfl, h,
    QuadraticAlgebra.norm_def]
  ring

theorem traceK6 (z : K6) : Algebra.trace ℚ K6 z = 2 * z.re := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℚ (QuadraticAlgebra.basis (-6) 0)]
  simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply]
  norm_num [show ((1 : K6).re) = 1 from rfl, show ((1 : K6).im) = 0 from rfl]
  ring

theorem int_of_trace_norm {x y : ℚ} {m n : ℤ} (htr : 2 * x = m) (hnorm : x ^ 2 + 6 * y ^ 2 = n) :
    ∃ a b : ℤ, x = a ∧ y = b := by
  have h24 : ∃ k : ℤ, 24 * y ^ 2 = k := by
    refine ⟨4 * n - m * m, ?_⟩
    have h1 : (24 : ℚ) * y ^ 2 = 4 * (x ^ 2 + 6 * y ^ 2) - (2 * x) ^ 2 := by ring
    rw [hnorm, htr] at h1
    push_cast
    linear_combination h1
  obtain ⟨k, hk⟩ := h24
  set p := y.num with hpdef
  set q := y.den with hqdef
  have hqpos : 0 < q := y.pos
  have hcop : Nat.Coprime p.natAbs q := y.reduced
  have hy : y = (p : ℚ) / q := (Rat.num_div_den y).symm
  have hEqZ : 24 * p * p = k * (q * q) := by
    have h2 : (24 : ℚ) * p * p = k * (q * q) := by
      have h3 := hk
      rw [hy] at h3
      field_simp at h3 ⊢
      linear_combination h3
    exact_mod_cast h2
  have hdvdNat : q * q ∣ 24 := by
    have h1 : (q * q : ℕ) ∣ 24 * (p.natAbs * p.natAbs) := by
      have h2 : ((q * q : ℤ)).natAbs ∣ (24 * p * p).natAbs :=
        Int.natAbs_dvd_natAbs.mpr ⟨k, by rw [hEqZ]; ring⟩
      simpa [Int.natAbs_mul, mul_assoc] using h2
    have hcop2 : Nat.Coprime (q * q) (p.natAbs * p.natAbs) := by
      have h := hcop.pow 2 2
      simpa [pow_two] using h.symm
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop2 h1
  have hqle : q ≤ 4 := by
    have hle : q * q ≤ 24 := Nat.le_of_dvd (by norm_num) hdvdNat
    nlinarith
  have hm2 : (m : ℚ) * m = (2 * x) * (2 * x) := by rw [htr]
  interval_cases q
  · have hyb : y = (p : ℚ) := by rw [hy]; simp
    have hZ2 : m * m + 24 * (p * p) = 4 * n := by
      have h2 : ((m * m + 24 * (p * p) : ℤ) : ℚ) = 4 * n := by
        push_cast
        rw [hm2, show (p : ℚ) = y from hyb.symm]
        linear_combination 4 * hnorm
      exact_mod_cast h2
    have hmeven : Even m := by
      have hev : Even (m * m) := ⟨2 * n - 12 * (p * p), by linear_combination hZ2⟩
      rcases Int.even_mul.mp hev with h | h <;> exact h
    obtain ⟨a, ha⟩ := hmeven
    refine ⟨a, p, ?_, hyb⟩
    have h3 : (2 : ℚ) * x = 2 * a := by rw [htr, ha]; push_cast; ring
    linarith
  · have hpq : (p : ℚ) = 2 * y := by
      rw [hy]; field_simp; ring
    have hZ2 : m * m + 6 * (p * p) = 4 * n := by
      have h2 : ((m * m + 6 * (p * p) : ℤ) : ℚ) = 4 * n := by
        push_cast
        rw [hm2, hpq]
        linear_combination 4 * hnorm
      exact_mod_cast h2
    have hpodd : Odd p := by
      have hndvd : ¬ 2 ∣ p.natAbs :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
      have hoddNat : Odd p.natAbs :=
        Nat.not_even_iff_odd.mp (fun hev => hndvd (even_iff_two_dvd.mp hev))
      obtain ⟨k, hk⟩ := hoddNat
      by_cases hp0 : 0 ≤ p
      · refine ⟨(k : ℤ), ?_⟩
        have h1 : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp0
        rw [← h1, hk]; push_cast; ring
      · refine ⟨(-(k : ℤ) - 1), ?_⟩
        have h1 : (p.natAbs : ℤ) = -p := by
          rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (neg_nonneg.mpr (le_of_not_ge hp0))
        have h2 : p = -((p.natAbs : ℤ)) := by rw [h1]; ring
        rw [h2, hk]; push_cast; ring
    have hmeven : Even m := by
      have hev : Even (m * m) := ⟨2 * n - 3 * (p * p), by linear_combination hZ2⟩
      rcases Int.even_mul.mp hev with h | h <;> exact h
    obtain ⟨r, hr⟩ := hmeven
    obtain ⟨u, hu⟩ := hpodd
    rw [hr, hu] at hZ2
    have h3 : (2 : ℤ) * (2 * n) = 2 * (2 * (r * r + 6 * u * u + 6 * u + 1) + 1) := by
      linear_combination -hZ2
    have hodd : (2 : ℤ) * n = 2 * (r * r + 6 * u * u + 6 * u + 1) + 1 :=
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) h3
    omega
  · norm_num at hdvdNat
  · norm_num at hdvdNat

theorem integral_iff {ξ : K6} :
    IsIntegral ℤ ξ ↔ ∃ m n : ℤ, ξ.re = m ∧ ξ.im = n := by
  constructor
  · intro hξ
    have htr := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) hξ
    have hnorm := Algebra.isIntegral_norm (K := ℚ) (R := ℤ) hξ
    rw [IsIntegrallyClosed.isIntegral_iff] at htr hnorm
    obtain ⟨m, hm⟩ := htr
    obtain ⟨n, hn⟩ := hnorm
    rw [traceK6] at hm
    rw [normK6] at hn
    exact int_of_trace_norm hm.symm hn.symm
  · rintro ⟨m, n, hre, him⟩
    have hξ : ξ = (m : K6) + (n : K6) * QuadraticAlgebra.omega := by
      apply QuadraticAlgebra.ext
      · simp [hre]
      · simp [him]
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * m) * Polynomial.X +
      Polynomial.C (m * m + 6 * n * n), ?_, ?_⟩
    · monicity!
    · rw [hξ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      push_cast
      norm_num
      linear_combination ((n : K6) ^ 2) * omega_sq


/-- The element `√-6` in the ring of integers. -/
def thetaO : 𝓞 K6 :=
  ⟨QuadraticAlgebra.omega, integral_iff.mpr ⟨0, 1, by simp, by simp⟩⟩

theorem coe_thetaO : (thetaO : K6) = QuadraticAlgebra.omega := rfl

noncomputable def reInt (x : 𝓞 K6) : ℤ :=
  Classical.choose (integral_iff.mp x.2)

noncomputable def imInt (x : 𝓞 K6) : ℤ :=
  Classical.choose (Classical.choose_spec (integral_iff.mp x.2))

theorem reInt_spec (x : 𝓞 K6) : (x : K6).re = (reInt x : ℚ) :=
  (Classical.choose_spec (Classical.choose_spec (integral_iff.mp x.2))).1

theorem imInt_spec (x : 𝓞 K6) : (x : K6).im = (imInt x : ℚ) :=
  (Classical.choose_spec (Classical.choose_spec (integral_iff.mp x.2))).2

theorem eq_re_add_im (x : 𝓞 K6) :
    x = (reInt x) • (1 : 𝓞 K6) + (imInt x) • thetaO := by
  apply NumberField.RingOfIntegers.ext
  have hval : (x : K6) = (reInt x : K6) + (imInt x : K6) * QuadraticAlgebra.omega := by
    apply QuadraticAlgebra.ext <;> simp [reInt_spec, imInt_spec]
  rw [hval]
  simp [coe_thetaO, zsmul_eq_mul]

theorem linIndep_pair : LinearIndependent ℤ (![(1 : 𝓞 K6), thetaO] : Fin 2 → 𝓞 K6) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hgK : (g 0 : K6) + (g 1 : K6) * QuadraticAlgebra.omega = 0 := by
    have := congrArg (fun x : 𝓞 K6 => (x : K6)) hg
    simpa [coe_thetaO, zsmul_eq_mul] using this
  have hre : (g 0 : ℚ) = 0 := by
    have := congrArg QuadraticAlgebra.re hgK
    simpa using this
  have him : (g 1 : ℚ) = 0 := by
    have := congrArg QuadraticAlgebra.im hgK
    simpa using this
  fin_cases i
  · exact_mod_cast hre
  · exact_mod_cast him

theorem span_pair_eq_top :
    Submodule.span ℤ (Set.range (![(1 : 𝓞 K6), thetaO] : Fin 2 → 𝓞 K6)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_re_add_im x]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨0, by simp⟩
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨1, by simp⟩

noncomputable def integralBasis : Module.Basis (Fin 2) ℤ (𝓞 K6) :=
  Module.Basis.mk linIndep_pair (le_of_eq span_pair_eq_top.symm)

theorem integralBasis_zero : integralBasis 0 = 1 := by simp [integralBasis]

theorem integralBasis_one : integralBasis 1 = thetaO := by simp [integralBasis]

theorem finrank_ok : Module.finrank ℤ (𝓞 K6) = 2 :=
  Module.finrank_eq_card_basis integralBasis


theorem trace_ok_one_mul_one : Algebra.trace ℤ (𝓞 K6) ((1 : 𝓞 K6) * 1) = 2 := by
  have h := Algebra.coe_trace_int ((1 : 𝓞 K6) * 1)
  simp [traceK6] at h
  exact_mod_cast h

theorem trace_ok_one_mul_theta : Algebra.trace ℤ (𝓞 K6) ((1 : 𝓞 K6) * thetaO) = 0 := by
  rw [one_mul]
  have h := Algebra.coe_trace_int ((1 : 𝓞 K6) * thetaO)
  simp [traceK6, coe_thetaO] at h
  exact_mod_cast h

theorem trace_ok_theta_mul_one : Algebra.trace ℤ (𝓞 K6) (thetaO * 1) = 0 := by
  rw [mul_one]
  have h := Algebra.coe_trace_int (thetaO * 1)
  simp [traceK6, coe_thetaO] at h
  exact_mod_cast h

theorem trace_ok_theta_mul_theta : Algebra.trace ℤ (𝓞 K6) (thetaO * thetaO) = -12 := by
  have hcoe : ((thetaO * thetaO : 𝓞 K6) : K6) = (-6 : K6) := by
    have hm : ((thetaO * thetaO : 𝓞 K6) : K6) = (thetaO : K6) * (thetaO : K6) :=
      map_mul _ _ _
    rw [hm, coe_thetaO, ← pow_two, omega_sq]
  have h := Algebra.coe_trace_int (thetaO * thetaO)
  rw [hcoe, traceK6] at h
  simp at h
  exact_mod_cast h

theorem discrK6 : NumberField.discr K6 = -24 := by
  rw [← NumberField.discr_eq_discr K6 integralBasis, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, integralBasis_zero, integralBasis_one]
  rw [trace_ok_one_mul_one, trace_ok_one_mul_theta, trace_ok_theta_mul_one,
    trace_ok_theta_mul_theta]
  norm_num


theorem nrComplex_le_one : NumberField.InfinitePlace.nrComplexPlaces K6 ≤ 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K6
  rw [finrankK6] at h
  omega

theorem exists_ideal_norm_le_three (C : ClassGroup (𝓞 K6)) :
    ∃ I : (Ideal (𝓞 K6))⁰, ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K6)) ≤ 3 := by
  obtain ⟨I, hI, hle⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hI, ?_⟩
  -- In current Mathlib the bound is `NumberField.minkowskiNormBound K`, a definition
  -- unfolding to the explicit formula below; the type ascription is definitional in
  -- both the folded (4.37+) and unfolded forms, so this works across versions.
  have hle' : ((Ideal.absNorm (I : Ideal (𝓞 K6)) : ℕ) : ℝ) ≤
      (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K6 *
        (((Module.finrank ℚ K6).factorial : ℝ) /
          ((Module.finrank ℚ K6 : ℝ) ^ Module.finrank ℚ K6) *
          Real.sqrt |(NumberField.discr K6 : ℝ)|) := hle
  rw [finrankK6, discrK6, show |((-24 : ℤ) : ℝ)| = (24 : ℝ) by norm_num] at hle'
  have hsqrt : Real.sqrt (24 : ℝ) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hr := nrComplex_le_one
  interval_cases h : NumberField.InfinitePlace.nrComplexPlaces K6
  · simp only [pow_zero, one_mul] at hle'
    have hM : ((2 : ℕ).factorial : ℝ) / (2 : ℕ) ^ 2 * Real.sqrt (24 : ℝ) < 4 := by
      have h1 : Real.sqrt (24 : ℝ) ≤ 5 := hsqrt
      norm_num at h1 ⊢
      nlinarith [h1, Real.sqrt_nonneg (24 : ℝ)]
    have hlt : ((Ideal.absNorm (I : Ideal (𝓞 K6)) : ℕ) : ℝ) < 4 := lt_of_le_of_lt hle' (by simpa using hM)
    have : Ideal.absNorm (I : Ideal (𝓞 K6)) < 4 := by exact_mod_cast hlt
    omega
  · have hM : (4 / Real.pi) ^ 1 * (((2 : ℕ).factorial : ℝ) / (2 : ℕ) ^ 2 * Real.sqrt (24 : ℝ)) < 4 := by
      have hfac : ((2 : ℕ).factorial : ℝ) / (2 : ℕ) ^ 2 * Real.sqrt (24 : ℝ) ≤ 5 / 2 := by
        have hfac1 : ((2 : ℕ).factorial : ℝ) / (2 : ℕ) ^ 2 = 1 / 2 := by norm_num
        rw [hfac1]
        have hmul := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        linarith
      have hle1 : (4 / Real.pi) ^ 1 * (((2 : ℕ).factorial : ℝ) / (2 : ℕ) ^ 2 * Real.sqrt (24 : ℝ))
          ≤ 10 / Real.pi := by
        rw [pow_one]
        have hmul2 := mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ 4 / Real.pi by positivity)
        have heq : (4 : ℝ) / Real.pi * (5 / 2) = 10 / Real.pi := by field_simp; ring
        rwa [heq] at hmul2
      have hlt24 : (10 : ℝ) / Real.pi < 4 := by
        rw [div_lt_iff₀ hpipos]
        linarith
      exact lt_of_le_of_lt hle1 hlt24
    have hlt : ((Ideal.absNorm (I : Ideal (𝓞 K6)) : ℕ) : ℝ) < 4 := lt_of_le_of_lt hle' hM
    have : Ideal.absNorm (I : Ideal (𝓞 K6)) < 4 := by exact_mod_cast hlt
    omega


theorem prime_sq_eq_span {p : ℕ} (hp : p.Prime) (hpdvd : (p : ℤ) ∣ NumberField.discr K6)
    {P : Ideal (𝓞 K6)} [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)}))
    (_hNorm : Ideal.absNorm P = p) :
    P ^ 2 = Ideal.span {((p : 𝓞 K6))} := by
  have := hP
  set S := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((p : 𝓞 K6))}) with hSdef
  have hspan_ne_bot : Ideal.span {((p : 𝓞 K6))} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K6)) (Ideal.span {(p : ℤ)}) =
      Ideal.span {((p : 𝓞 K6))} := by
    rw [Ideal.map_span]
    simp
  have hpInt : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  obtain ⟨Q0, hQprime, hQover, he_ne⟩ : ∃ Q : Ideal (𝓞 K6), Q.IsPrime ∧
      Q.LiesOver (Ideal.span {(p : ℤ)}) ∧ Q.ramificationIdx ℤ ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hunram : Algebra.IsUnramifiedIn (𝓞 K6) (Ideal.span {(p : ℤ)}) := by
      rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro Q hQprime hQover
      exact hcon Q hQprime hQover
    exact (NumberField.not_dvd_discr_iff_isUnramifiedIn K6 (𝓞 K6) hpInt).mpr hunram hpdvd
  have : Q0.IsPrime := hQprime
  have : Q0.LiesOver (Ideal.span {(p : ℤ)}) := hQover
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hpInt.ne_zero)
  have hQ0mem : Q0 ∈ S := by
    rw [hSdef, ← hmap]
    exact (Ideal.mem_primesOver_iff_mem_normalizedFactors (A := 𝓞 K6)
      (p := Ideal.span {(p : ℤ)}) (P := Q0)
      (Ideal.span_singleton_eq_bot.not.mpr hpInt.ne_zero)).mp ⟨hQprime, hQover⟩
  have hcountQ0 : 2 ≤ S.count Q0 := by
    have hcount := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(p : ℤ)}) Q0 (by rw [hmap]; exact hspan_ne_bot)
    rw [hmap, ← hSdef] at hcount
    have hpos : 0 < S.count Q0 := Multiset.count_pos.mpr hQ0mem
    omega
  have hfactor_norm : ∀ Q ∈ S, p ≤ Ideal.absNorm Q := by
    intro Q hQ
    rw [hSdef, ← hmap] at hQ
    obtain ⟨hQprime, hQover⟩ := (Ideal.mem_primesOver_iff_mem_normalizedFactors
      (A := 𝓞 K6) (p := Ideal.span {(p : ℤ)}) (P := Q)
      (Ideal.span_singleton_eq_bot.not.mpr hpInt.ne_zero)).mpr hQ
    have : Q.IsPrime := hQprime
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQover
    have hnormpow := Ideal.natAbs_pow_inertiaDeg (R := 𝓞 K6) (p : ℤ) Q
    have hpos : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ Q.inertiaDeg ℤ := pow_le_pow_right₀ hp.pos hpos
      _ = Ideal.absNorm Q := by
          rw [← hnormpow]
          simp
  have hprodNorm : (S.map Ideal.absNorm).prod = p ^ 2 := by
    rw [← map_multiset_prod, hSdef, Ideal.prod_normalizedFactors_eq_self hspan_ne_bot,
      Ideal.absNorm_span_natCast, finrank_ok]
  have hcard_le : p ^ S.card ≤ p ^ 2 := by
    rw [← hprodNorm]
    have hconst : (S.map fun _ => p).prod = p ^ S.card := by simp
    rw [← hconst]
    exact Multiset.prod_map_le_prod_map (fun _ => p) Ideal.absNorm hfactor_norm
  have hcard2 : S.card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    have h1 : p ^ 3 ≤ p ^ S.card := pow_le_pow_right₀ hp.pos (by omega)
    have h2 : p ^ 2 < p ^ 3 := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [pow_pos hp.pos 2]
    omega
  have hrep_le : Multiset.replicate 2 Q0 ≤ S := by
    rw [Multiset.le_iff_count]
    intro Q
    by_cases hQ : Q = Q0
    · subst hQ
      simpa using hcountQ0
    · simp [hQ]
  have hSeq : S = Multiset.replicate 2 Q0 :=
    (Multiset.eq_of_le_of_card_le hrep_le (by simpa using hcard2)).symm
  have hpmemP : ((p : 𝓞 K6)) ∈ P := by
    have hmemZ : (p : ℤ) ∈ P.under ℤ := by
      rw [← hP.over]
      exact Ideal.subset_span rfl
    simpa [Ideal.under, algebraMap_int_eq] using hmemZ
  have hPmem : P ∈ S := by
    rw [hSdef]
    exact (Ideal.mem_normalizedFactors_iff hspan_ne_bot).mpr
      ⟨inferInstance, by simpa [Ideal.span_singleton_le_iff_mem] using hpmemP⟩
  have hPQ0 : P = Q0 := by
    rw [hSeq] at hPmem
    exact (Multiset.mem_replicate.mp hPmem).2
  have hprodS : S.prod = Ideal.span {((p : 𝓞 K6))} := by
    rw [hSdef]
    exact Ideal.prod_normalizedFactors_eq_self hspan_ne_bot
  rw [hSeq, Multiset.prod_replicate, ← hPQ0] at hprodS
  exact hprodS


theorem ideal_sq_isPrincipal_of_absNorm_le_three {J : Ideal (𝓞 K6)} (hJ0 : J ≠ ⊥)
    (hJle : Ideal.absNorm J ≤ 3) : Submodule.IsPrincipal (J ^ 2) := by
  have hJpos : 0 < Ideal.absNorm J :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hJ0))
  have hcases : Ideal.absNorm J = 1 ∨ Ideal.absNorm J = 2 ∨ Ideal.absNorm J = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp h1
    rw [htop, pow_two]
    simpa using (top_isPrincipal (R := 𝓞 K6))
  · have hp : Nat.Prime 2 := by norm_num
    have hprime : J.IsPrime := by
      apply Ideal.isPrime_of_irreducible_absNorm
      rw [h2]
      exact Nat.irreducible_iff_prime.mpr hp.prime
    have : J.IsPrime := hprime
    have hpInt : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpmem : ((2 : 𝓞 K6)) ∈ J := by
      have h := Ideal.absNorm_mem J
      rw [h2] at h
      exact h
    have hover : J.LiesOver (Ideal.span {(2 : ℤ)}) :=
      (Ideal.liesOver_span_iff hprime.ne_top hpInt).mpr (by exact_mod_cast hpmem)
    rw [prime_sq_eq_span hp (by rw [discrK6]; norm_num) hover h2]
    infer_instance
  · have hp : Nat.Prime 3 := by norm_num
    have hprime : J.IsPrime := by
      apply Ideal.isPrime_of_irreducible_absNorm
      rw [h3]
      exact Nat.irreducible_iff_prime.mpr hp.prime
    have : J.IsPrime := hprime
    have hpInt : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpmem : ((3 : 𝓞 K6)) ∈ J := by
      have h := Ideal.absNorm_mem J
      rw [h3] at h
      exact h
    have hover : J.LiesOver (Ideal.span {(3 : ℤ)}) :=
      (Ideal.liesOver_span_iff hprime.ne_top hpInt).mpr (by exact_mod_cast hpmem)
    rw [prime_sq_eq_span hp (by rw [discrK6]; norm_num) hover h3]
    infer_instance

theorem class_sq_eq_one (C : ClassGroup (𝓞 K6)) : C ^ 2 = 1 := by
  obtain ⟨I, hI, hNormle⟩ := exists_ideal_norm_le_three C
  have hJ0 : (I : Ideal (𝓞 K6)) ≠ ⊥ := by
    have h := nonZeroDivisors.coe_ne_zero I
    simpa [Ideal.zero_eq_bot] using h
  have hprincipal : Submodule.IsPrincipal ((I : Ideal (𝓞 K6)) ^ 2) :=
    ideal_sq_isPrincipal_of_absNorm_le_three hJ0 hNormle
  have hmk : ClassGroup.mk0 (I ^ 2) = 1 := (ClassGroup.mk0_eq_one_iff (pow_mem I.2 2)).mpr hprincipal
  rw [← hI, ← hmk]
  simp [pow_two, map_mul]


theorem finalStep {r s z : ℤ} (hz : z = 3 * r * r * s - 6 * s * s * s)
    (hnorm : z + 1 = r * r + 6 * s * s) : z = 0 := by
  have h1 : r * r * (3 * s - 1) = 6 * s * s * s + 6 * s * s - 1 := by
    linear_combination -hz + hnorm
  have h2 : (3 * s - 1) * (18 * s * s + 24 * s + 8 - 9 * (r * r)) = 1 := by
    linear_combination -9 * h1
  have hs : 3 * s - 1 = 1 ∨ 3 * s - 1 = -1 := by
    have hunit : IsUnit (3 * s - 1) :=
      ⟨⟨3 * s - 1, 18 * s * s + 24 * s + 8 - 9 * (r * r), h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    have := Int.isUnit_iff.mp hunit
    rcases this with h | h
    · left; exact h
    · right; exact h
  have hs0 : s = 0 := by omega
  rw [hz, hs0]
  ring

/-- `A + Z√-6` in the ring of integers. -/
def alphaO (A Z : ℤ) : 𝓞 K6 := (A : 𝓞 K6) + (Z : 𝓞 K6) * thetaO

/-- `A - Z√-6` in the ring of integers. -/
def alphaBarO (A Z : ℤ) : 𝓞 K6 := (A : 𝓞 K6) - (Z : 𝓞 K6) * thetaO

theorem coe_alphaO (A Z : ℤ) :
    ((alphaO A Z : 𝓞 K6) : K6) = (A : K6) + (Z : K6) * QuadraticAlgebra.omega := by
  simp [alphaO, coe_thetaO]

theorem coe_alphaBarO (A Z : ℤ) :
    ((alphaBarO A Z : 𝓞 K6) : K6) = (A : K6) - (Z : K6) * QuadraticAlgebra.omega := by
  simp [alphaBarO, coe_thetaO]

theorem alphaO_mul_alphaBarO {A Z : ℤ} (hEq : A * A + 6 * (Z * Z) = (Z + 1) ^ 3) :
    alphaO A Z * alphaBarO A Z = ((Z + 1 : ℤ) : 𝓞 K6) ^ 3 := by
  apply NumberField.RingOfIntegers.ext
  have hEqK : (A : K6) * A + 6 * ((Z : K6) * Z) = ((Z : K6) + 1) ^ 3 := by
    exact_mod_cast hEq
  have hcoe : (((Z + 1 : ℤ) : 𝓞 K6) : K6) = (Z : K6) + 1 := by simp
  simp only [map_mul, map_pow, coe_alphaO, coe_alphaBarO, hcoe]
  linear_combination hEqK - ((Z : K6) * Z) * omega_sq


theorem norm_int_alphaO (A Z : ℤ) :
    Algebra.norm ℤ (alphaO A Z) = A ^ 2 + 6 * Z ^ 2 := by
  have h := Algebra.coe_norm_int (alphaO A Z)
  rw [coe_alphaO, normK6] at h
  simp at h
  exact_mod_cast h

theorem norm_int_two_mul_A (A : ℤ) :
    Algebra.norm ℤ (2 * (A : 𝓞 K6)) = 4 * A ^ 2 := by
  have hval : ((2 * (A : 𝓞 K6) : 𝓞 K6) : K6) = ((2 * A : ℤ) : K6) := by
    simp only [map_mul, map_ofNat, map_intCast, Int.cast_mul, Int.cast_ofNat]
  have h := Algebra.coe_norm_int (2 * (A : 𝓞 K6))
  rw [hval, normK6] at h
  have hre : (((2 * A : ℤ) : K6).re) = ((2 * A : ℤ) : ℚ) := by
    simp only [QuadraticAlgebra.re_intCast]
  have him : (((2 * A : ℤ) : K6).im) = 0 := by
    simp only [QuadraticAlgebra.im_intCast]
  rw [hre, him] at h
  have h2 : ((Algebra.norm ℤ (2 * (A : 𝓞 K6)) : ℤ) : ℚ) = ((4 * A ^ 2 : ℤ) : ℚ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h2

theorem norm_int_two_mul_Z_theta (Z : ℤ) :
    Algebra.norm ℤ (2 * (Z : 𝓞 K6) * thetaO) = 24 * Z ^ 2 := by
  have hval : ((2 * (Z : 𝓞 K6) * thetaO : 𝓞 K6) : K6) =
      ((2 * Z : ℤ) : K6) * QuadraticAlgebra.omega := by
    simp only [map_mul, map_ofNat, map_intCast, coe_thetaO, Int.cast_mul, Int.cast_ofNat]
  have h := Algebra.coe_norm_int (2 * (Z : 𝓞 K6) * thetaO)
  rw [hval, normK6] at h
  have hre : (((2 * Z : ℤ) : K6) * QuadraticAlgebra.omega).re = 0 := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    norm_num
  have him : (((2 * Z : ℤ) : K6) * QuadraticAlgebra.omega).im =
      ((2 * Z : ℤ) : ℚ) := by
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    norm_num
  rw [hre, him] at h
  have h2 : ((Algebra.norm ℤ (2 * (Z : 𝓞 K6) * thetaO) : ℤ) : ℚ) =
      ((24 * Z ^ 2 : ℤ) : ℚ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h2


theorem coprime_span_alphaBar {A Z : ℤ} (hEq : A * A + 6 * (Z * Z) = (Z + 1) ^ 3)
    (hgcd : Nat.Coprime A.natAbs Z.natAbs) (hodd : Odd (Z + 1)) :
    IsCoprime (Ideal.span {alphaO A Z}) (Ideal.span {alphaBarO A Z}) := by
  rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff]
  by_contra hne
  have hne_top : Ideal.span {alphaO A Z} ⊔ Ideal.span {alphaBarO A Z} ≠ ⊤ := by
    simpa [Ideal.one_eq_top] using hne
  obtain ⟨𝔭, h𝔭max, hle⟩ := Ideal.exists_le_maximal _ hne_top
  have : 𝔭.IsPrime := h𝔭max.isPrime
  have hαmem : alphaO A Z ∈ 𝔭 :=
    hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hᾱmem : alphaBarO A Z ∈ 𝔭 :=
    hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h2Amem : (2 * (A : 𝓞 K6)) ∈ 𝔭 := by
    have hsum := add_mem hαmem hᾱmem
    have heq : alphaO A Z + alphaBarO A Z = 2 * (A : 𝓞 K6) := by
      simp only [alphaO, alphaBarO]; ring
    rwa [heq] at hsum
  have h2Zmem : (2 * (Z : 𝓞 K6) * thetaO) ∈ 𝔭 := by
    have hdiff := sub_mem hαmem hᾱmem
    have heq : alphaO A Z - alphaBarO A Z = 2 * (Z : 𝓞 K6) * thetaO := by
      simp only [alphaO, alphaBarO]; ring
    rwa [heq] at hdiff
  set d := Ideal.absNorm 𝔭 with hddef
  have hdpos : 0 < d := by
    rw [hddef, Ideal.absNorm_pos_iff_mem_nonZeroDivisors]
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (by
      simpa [Ideal.zero_eq_bot] using h𝔭max.ne_bot_of_isIntegral_int)
  have hdvdα : (d : ℤ) ∣ (Z + 1) ^ 3 := by
    have h := Ideal.absNorm_dvd_norm_of_mem hαmem
    rw [norm_int_alphaO] at h
    have heq : A ^ 2 + 6 * Z ^ 2 = (Z + 1) ^ 3 := by linear_combination hEq
    rwa [heq] at h
  have hdvdA : (d : ℤ) ∣ 4 * A ^ 2 := by
    have h := Ideal.absNorm_dvd_norm_of_mem h2Amem
    rwa [norm_int_two_mul_A] at h
  have hdvdZ : (d : ℤ) ∣ 24 * Z ^ 2 := by
    have h := Ideal.absNorm_dvd_norm_of_mem h2Zmem
    rwa [norm_int_two_mul_Z_theta] at h
  have hdvdα_nat : d ∣ (Z + 1).natAbs ^ 3 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvdα
  have hdvdA_nat : d ∣ 4 * (A.natAbs * A.natAbs) := by
    simpa [Int.natAbs_mul, pow_two] using Int.natAbs_dvd_natAbs.mpr hdvdA
  have hdvdZ_nat : d ∣ 24 * (Z.natAbs * Z.natAbs) := by
    simpa [Int.natAbs_mul, pow_two] using Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hdodd2 : ¬ 2 ∣ d := by
    intro hd2
    have h2dvd : (2 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd2
    have h3 : (2 : ℤ) ∣ (Z + 1) ^ 3 := dvd_trans h2dvd hdvdα
    have h4 : (2 : ℤ) ∣ Z + 1 := Int.prime_two.dvd_of_dvd_pow h3
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h4)
  have hcop_d2 : Nat.Coprime d 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hdodd2).symm
  have hcop_d4 : Nat.Coprime d 4 := by
    have h := hcop_d2.pow_right 2
    simpa using h
  have hdvdA2 : d ∣ A.natAbs * A.natAbs := hcop_d4.dvd_of_dvd_mul_left hdvdA_nat
  have hdvd6Z : d ∣ 6 * (Z.natAbs * Z.natAbs) := by
    have h := hdvdZ_nat
    rw [show (24 : ℕ) * (Z.natAbs * Z.natAbs) = 4 * (6 * (Z.natAbs * Z.natAbs)) by ring] at h
    exact hcop_d4.dvd_of_dvd_mul_left h
  have hdvd3Z : d ∣ 3 * (Z.natAbs * Z.natAbs) := by
    have h := hdvd6Z
    rw [show (6 : ℕ) * (Z.natAbs * Z.natAbs) = 2 * (3 * (Z.natAbs * Z.natAbs)) by ring] at h
    exact hcop_d2.dvd_of_dvd_mul_left h
  have hcopInt : IsCoprime (A * A) (Z * Z) := by
    have hnat : Nat.Coprime (A.natAbs * A.natAbs) (Z.natAbs * Z.natAbs) := by
      have h := hgcd.pow 2 2
      simpa [pow_two] using h
    have h2 := (Nat.isCoprime_iff_coprime).mpr hnat
    convert h2 using 2 <;> push_cast <;> simp
  obtain ⟨u, v, huv⟩ := hcopInt
  have hdvdA2Z : (d : ℤ) ∣ A * A := by
    have h2 : (d : ℤ) ∣ ((A.natAbs * A.natAbs : ℕ) : ℤ) := by exact_mod_cast hdvdA2
    push_cast at h2
    simpa [pow_two, sq_abs] using h2
  have hdvd3ZZ : (d : ℤ) ∣ 3 * (Z * Z) := by
    have h2 : (d : ℤ) ∣ ((3 * (Z.natAbs * Z.natAbs) : ℕ) : ℤ) := by exact_mod_cast hdvd3Z
    push_cast at h2
    simpa [pow_two, sq_abs] using h2
  have hdvd3Zint : (d : ℤ) ∣ (3 : ℤ) := by
    have h3 : (3 : ℤ) = u * (3 * (A * A)) + v * (3 * (Z * Z)) := by
      linear_combination -3 * huv
    rw [h3]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvdA2Z 3) u)
      (dvd_mul_of_dvd_right hdvd3ZZ v)
  have hdvd3nat : d ∣ 3 := by exact_mod_cast hdvd3Zint
  have hdne1 : d ≠ 1 := by
    intro hd1
    have htop : 𝔭 = ⊤ := Ideal.absNorm_eq_one_iff.mp hd1
    exact h𝔭max.ne_top htop
  have hd3 : d = 3 := by
    rcases (Nat.dvd_prime (show Nat.Prime 3 by norm_num)).mp hdvd3nat with h | h
    · exact absurd h hdne1
    · exact h
  have h3dvdA : (3 : ℤ) ∣ A := by
    have h3nat : 3 ∣ A.natAbs := by
      have h := hd3 ▸ hdvdA2
      rw [← pow_two] at h
      exact (show Nat.Prime 3 by norm_num).dvd_of_dvd_pow h
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h3nat)
  have h9A : (9 : ℤ) ∣ A * A := by
    obtain ⟨t, ht⟩ := h3dvdA
    exact ⟨t * t, by rw [ht]; ring⟩
  have heq9 : (((Z : ℤ) : ZMod 9) + 1) ^ 3 = 6 * ((Z : ℤ) : ZMod 9) ^ 2 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 9)) hEq
    push_cast at hcast
    have hA0 : ((A : ℤ) : ZMod 9) ^ 2 = 0 := by
      have h0 : ((A * A : ℤ) : ZMod 9) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (A * A) 9).mpr h9A
      push_cast at h0
      linear_combination h0
    linear_combination -hcast + hA0
  have hz9 : ((Z : ℤ) : ZMod 9) = (((Z % 9 : ℤ)) : ZMod 9) := by
    rw [ZMod.intCast_eq_intCast_iff]
    show Z % 9 = (Z % 9) % 9
    rw [Int.emod_emod]
  rw [hz9] at heq9
  mod_cases hZ : Z % 9
  all_goals try rw [hZ] at heq9
  all_goals exact absurd heq9 (by decide)


theorem normK_int_coord (y : 𝓞 K6) :
    Algebra.norm ℚ (y : K6) = (((reInt y) ^ 2 + 6 * (imInt y) ^ 2 : ℤ) : ℚ) := by
  rw [normK6, reInt_spec, imInt_spec]
  push_cast
  ring

theorem eq_one_or_neg_one_of_isUnit {x : 𝓞 K6} (hx : IsUnit x) : x = 1 ∨ x = -1 := by
  obtain ⟨u, hu⟩ := hx
  set v : 𝓞 K6 := (u⁻¹).val with hvdef
  have hxv : x * v = 1 := by
    rw [← hu]
    exact Units.mul_inv u
  have hprodZ : ((reInt x) ^ 2 + 6 * (imInt x) ^ 2) * ((reInt v) ^ 2 + 6 * (imInt v) ^ 2) = 1 := by
    have hprodQ : Algebra.norm ℚ (x : K6) * Algebra.norm ℚ (v : K6) = 1 := by
      have hcoe : ((x * v : 𝓞 K6) : K6) = 1 := by rw [hxv]; simp
      rw [← map_mul, ← map_mul, hxv]
      simp
    rw [normK_int_coord, normK_int_coord] at hprodQ
    exact_mod_cast hprodQ
  have hnormx : (reInt x) ^ 2 + 6 * (imInt x) ^ 2 = 1 := by
    have hunit : IsUnit ((reInt x) ^ 2 + 6 * (imInt x) ^ 2) :=
      ⟨⟨_, _, hprodZ, by rw [mul_comm]; exact hprodZ⟩, rfl⟩
    rcases Int.isUnit_iff.mp hunit with h | h
    · exact h
    · have hnonneg : (0 : ℤ) ≤ (reInt x) ^ 2 + 6 * (imInt x) ^ 2 := by positivity
      omega
  have him0 : imInt x = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ (imInt x) ^ 2 := Int.add_one_le_of_lt (sq_pos_iff.mpr hne)
    have h2 : (0 : ℤ) ≤ (reInt x) ^ 2 := sq_nonneg _
    omega
  have hre : reInt x = 1 ∨ reInt x = -1 := by
    apply sq_eq_one_iff.mp
    rw [him0] at hnormx
    simpa using hnormx
  rcases hre with hre | hre
  · left
    rw [eq_re_add_im x, him0, hre]
    simp
  · right
    rw [eq_re_add_im x, him0, hre]
    simp

theorem coe_eq_alphaO {x : 𝓞 K6} {r s : ℤ} (hre : (x : K6).re = r) (him : (x : K6).im = s) :
    x = alphaO r s := by
  apply NumberField.RingOfIntegers.ext
  rw [coe_alphaO]
  apply QuadraticAlgebra.ext <;> simp [hre, him]

theorem exists_cube_alphaO {A Z : ℤ} (hEq : A * A + 6 * (Z * Z) = (Z + 1) ^ 3)
    (hgcd : Nat.Coprime A.natAbs Z.natAbs) (hodd : Odd (Z + 1)) :
    ∃ r s : ℤ, alphaO A Z = (alphaO r s) ^ 3 := by
  have hprod : alphaO A Z * alphaBarO A Z = ((Z + 1 : ℤ) : 𝓞 K6) ^ 3 :=
    alphaO_mul_alphaBarO hEq
  have hIJ : Ideal.span {alphaO A Z} * Ideal.span {alphaBarO A Z} =
      (Ideal.span {((Z + 1 : ℤ) : 𝓞 K6)}) ^ 3 := by
    calc Ideal.span {alphaO A Z} * Ideal.span {alphaBarO A Z} =
          Ideal.span {alphaO A Z * alphaBarO A Z} :=
        by rw [Ideal.span_singleton_mul_span_singleton]
      _ = Ideal.span {((Z + 1 : ℤ) : 𝓞 K6) ^ 3} := by rw [hprod]
      _ = (Ideal.span {((Z + 1 : ℤ) : 𝓞 K6)}) ^ 3 := by
          simp only [pow_three, Ideal.span_singleton_mul_span_singleton]
  have hcop : IsCoprime (Ideal.span {alphaO A Z}) (Ideal.span {alphaBarO A Z}) :=
    coprime_span_alphaBar hEq hgcd hodd
  have hgcd_unit : IsUnit (gcd (Ideal.span {alphaO A Z}) (Ideal.span {alphaBarO A Z})) := by
    rw [Ideal.isCoprime_iff_gcd.mp hcop]
    exact isUnit_one
  obtain ⟨Aideal, hAassoc⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hIJ
  have hIeq : Ideal.span {alphaO A Z} = Aideal ^ 3 :=
    (associated_iff_eq.mp hAassoc).symm
  have hα0 : alphaO A Z ≠ 0 := by
    intro h0
    have hnorm := norm_int_alphaO A Z
    rw [h0] at hnorm
    simp at hnorm
    have hEq' : A ^ 2 + 6 * Z ^ 2 = (Z + 1) ^ 3 := by linear_combination hEq
    rw [hEq'] at hnorm
    have hz1 : Z + 1 ≠ 0 := by
      intro hz
      rw [hz] at hodd
      simp at hodd
    exact hz1 ((pow_eq_zero_iff (show (3 : ℕ) ≠ 0 by norm_num)).mp hnorm.symm)
  have hA0 : Aideal ≠ ⊥ := by
    intro h0
    rw [h0] at hIeq
    simp at hIeq
    exact hα0 hIeq
  have hAmem : Aideal ∈ (Ideal (𝓞 K6))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hA0)
  set a0 : (Ideal (𝓞 K6))⁰ := ⟨Aideal, hAmem⟩ with ha0def
  have hclassA3 : (ClassGroup.mk0 a0) ^ 3 = 1 := by
    rw [← map_pow]
    apply (ClassGroup.mk0_eq_one_iff (pow_mem a0.2 3)).mpr
    show Submodule.IsPrincipal (Aideal ^ 3)
    rw [← hIeq]
    infer_instance
  have hclassA : ClassGroup.mk0 a0 = 1 := by
    have hsq := class_sq_eq_one (ClassGroup.mk0 a0)
    have ha : (ClassGroup.mk0 a0) ^ 3 = ClassGroup.mk0 a0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, hsq, pow_one, one_mul]
    exact ha.symm.trans hclassA3
  have hAprincipal : Submodule.IsPrincipal Aideal :=
    (ClassGroup.mk0_eq_one_iff a0.2).mp hclassA
  obtain ⟨γ, hγ⟩ := hAprincipal.principal
  have hspanγ3 : Ideal.span {γ ^ 3} = Ideal.span {alphaO A Z} := by
    rw [hIeq, hγ]
    simp only [pow_three, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspanγ3.symm
  -- hu : alphaO A Z * u.val = γ^3  (Associated (alphaO A Z) (γ^3))
  have hγint : IsIntegral ℤ (γ : K6) := γ.2
  obtain ⟨r, s, hre, him⟩ := integral_iff.mp hγint
  have hγeq : γ = alphaO r s := coe_eq_alphaO hre him
  rcases eq_one_or_neg_one_of_isUnit u.isUnit with hu1 | hu1
  · refine ⟨r, s, ?_⟩
    rw [hγeq] at hu
    rw [hu1, mul_one] at hu
    exact hu
  · refine ⟨-r, -s, ?_⟩
    have hneg : alphaO (-r) (-s) = -alphaO r s := by
      simp only [alphaO]
      push_cast
      ring
    rw [hγeq] at hu
    rw [hu1] at hu
    rw [hneg, Odd.neg_pow (show Odd 3 by decide)]
    linear_combination -hu


theorem alphaO_cube_expand (r s : ℤ) :
    (((alphaO r s) ^ 3 : 𝓞 K6) : K6) =
      ((r ^ 3 - 18 * r * s ^ 2 : ℤ) : K6) +
        ((3 * r ^ 2 * s - 6 * s ^ 3 : ℤ) : K6) * QuadraticAlgebra.omega := by
  have hcoe : (((alphaO r s) ^ 3 : 𝓞 K6) : K6) =
      ((r : K6) + (s : K6) * QuadraticAlgebra.omega) ^ 3 := by
    simp only [map_pow, coe_alphaO]
  rw [hcoe]
  push_cast
  linear_combination (3 * (r : K6) * (s : K6) ^ 2 + (s : K6) ^ 3 * QuadraticAlgebra.omega) * omega_sq

theorem alphaO_cube_re (r s : ℤ) :
    (((alphaO r s) ^ 3 : 𝓞 K6) : K6).re = ((r ^ 3 - 18 * r * s ^ 2 : ℤ) : ℚ) := by
  rw [alphaO_cube_expand]
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
  ring

theorem alphaO_cube_im (r s : ℤ) :
    (((alphaO r s) ^ 3 : 𝓞 K6) : K6).im = ((3 * r ^ 2 * s - 6 * s ^ 3 : ℤ) : ℚ) := by
  rw [alphaO_cube_expand]
  simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
  ring

theorem cube_eq_of_nonneg {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) (h : U ^ 3 = V ^ 3) : U = V := by
  have hfac : (U - V) * (U * U + U * V + V * V) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · omega
  · have hU0 : U * U = 0 := by nlinarith [mul_nonneg hU hV, sq_nonneg U, sq_nonneg V]
    have hV0 : V * V = 0 := by nlinarith [mul_nonneg hU hV, sq_nonneg U, sq_nonneg V]
    have : U = 0 := by
      rcases mul_eq_zero.mp hU0 with h | h <;> exact h
    have : V = 0 := by
      rcases mul_eq_zero.mp hV0 with h | h <;> exact h
    omega


theorem no_nat_sol : ¬ ∃ a b : ℕ, a * a = b * (b * b) + 2 := by
  rintro ⟨a, b, hab⟩
  have hbodd : Odd b := by
    by_contra hbnot
    have hbeven : Even b := Nat.not_odd_iff_even.mp hbnot
    obtain ⟨k, hk⟩ := hbeven
    have hcast := congrArg (fun n : ℕ => (n : ZMod 8)) hab
    push_cast at hcast
    have hbc : ((b : ℕ) : ZMod 8) = 2 * ((k : ℕ) : ZMod 8) := by
      rw [hk]; push_cast; ring
    rw [hbc] at hcast
    generalize ((a : ℕ) : ZMod 8) = u at hcast
    generalize ((k : ℕ) : ZMod 8) = w at hcast
    have hu : u ∈ Finset.univ := Finset.mem_univ _
    have hw : w ∈ Finset.univ := Finset.mem_univ _
    fin_cases hu <;> fin_cases hw <;> exact absurd hcast (by decide)
  have hcastZ : (a : ℤ) * (a : ℤ) = (b : ℤ) * ((b : ℤ) * (b : ℤ)) + 2 := by
    exact_mod_cast hab
  have hEq : (a : ℤ) * (a : ℤ) + 6 * ((((b + 1 : ℕ) : ℤ)) * (((b + 1 : ℕ) : ℤ))) =
      (((b + 1 : ℕ) : ℤ) + 1) ^ 3 := by
    push_cast
    linear_combination hcastZ
  have hgcd_nat : Nat.Coprime a (b + 1) := by
    have hdvd1 : ((Nat.gcd a (b + 1) : ℕ) : ℤ) ∣ 1 := by
      have hdvd_a : ((Nat.gcd a (b + 1) : ℕ) : ℤ) ∣ (a : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_left a (b + 1)
      have hdvd_bp1 : ((Nat.gcd a (b + 1) : ℕ) : ℤ) ∣ ((b : ℤ) + 1) := by
        have h2 : ((Nat.gcd a (b + 1) : ℕ) : ℤ) ∣ (((b + 1 : ℕ)) : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_right a (b + 1)
        push_cast at h2
        exact h2
      have hsub : ((Nat.gcd a (b + 1) : ℕ) : ℤ) ∣
          ((a : ℤ) * (a : ℤ) - ((b : ℤ) + 1) * ((b : ℤ) * (b : ℤ) - (b : ℤ) + 1)) :=
        dvd_sub (dvd_mul_of_dvd_right hdvd_a _) (by rw [mul_comm]; exact dvd_mul_of_dvd_right hdvd_bp1 _)
      have heq1 : (a : ℤ) * (a : ℤ) - ((b : ℤ) + 1) * ((b : ℤ) * (b : ℤ) - (b : ℤ) + 1) = 1 := by
        linear_combination hcastZ
      rwa [heq1] at hsub
    have hdvd1nat : Nat.gcd a (b + 1) ∣ 1 := by exact_mod_cast hdvd1
    exact Nat.dvd_one.mp hdvd1nat
  have hgcd : Nat.Coprime ((a : ℤ)).natAbs (((b + 1 : ℕ) : ℤ)).natAbs := by
    simpa only [Int.natAbs_natCast] using hgcd_nat
  have hoddZ1 : Odd (((b + 1 : ℕ) : ℤ) + 1) := by
    obtain ⟨k, hk⟩ := hbodd
    refine ⟨(k : ℤ) + 1, ?_⟩
    rw [hk]
    push_cast
    ring
  obtain ⟨r, s, hcube⟩ := exists_cube_alphaO hEq hgcd hoddZ1
  have him_eq : (((b + 1 : ℕ) : ℤ)) = 3 * r * r * s - 6 * s * s * s := by
    have hcoe := congrArg (fun x : 𝓞 K6 => ((x : K6).im)) hcube
    have himL : (((alphaO (a : ℤ) (((b + 1 : ℕ)) : ℤ) : 𝓞 K6) : K6).im) =
        ((((b + 1 : ℕ) : ℤ)) : ℚ) := by
      rw [coe_alphaO]
      simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      ring
    rw [himL, alphaO_cube_im] at hcoe
    have h2 : (((b + 1 : ℕ) : ℤ)) = 3 * r ^ 2 * s - 6 * s ^ 3 := by exact_mod_cast hcoe
    linear_combination h2
  have hnorm_eq : r * r + 6 * (s * s) = ((b + 1 : ℕ) : ℤ) + 1 := by
    have hnormZ : (r ^ 2 + 6 * s ^ 2) ^ 3 = ((((b + 1 : ℕ) : ℤ)) + 1) ^ 3 := by
      have h1 := congrArg (Algebra.norm ℤ) hcube
      rw [norm_int_alphaO, map_pow, norm_int_alphaO] at h1
      have hEq'' : (a : ℤ) ^ 2 + 6 * (((b + 1 : ℕ) : ℤ)) ^ 2 =
          ((((b + 1 : ℕ) : ℤ)) + 1) ^ 3 := by linear_combination hEq
      rw [hEq''] at h1
      exact h1.symm
    apply cube_eq_of_nonneg (by nlinarith [sq_nonneg r, sq_nonneg s])
    · have h0 : (0 : ℤ) ≤ (((b + 1 : ℕ)) : ℤ) := by exact_mod_cast Nat.zero_le _
      omega
    linear_combination hnormZ
  have hz0 : (((b + 1 : ℕ) : ℤ)) = 0 :=
    finalStep him_eq (by linear_combination -hnorm_eq)
  have hpos : (0 : ℤ) < (((b + 1 : ℕ) : ℤ)) := by exact_mod_cast Nat.succ_pos b
  omega

end MordellAux

/-- There are no non-negative integer solutions to the Mordell curve `x^2 = y^3 + 2`.

Note: There are 2 known solutions in the integers: `(±1, -1)` -/
def SquareNeCubeAddTwo := ¬ ∃ (a b : Nat), a * a = b * (b * b) + 2

theorem square_ne_cube_add_two : SquareNeCubeAddTwo :=
  MordellAux.no_nat_sol
