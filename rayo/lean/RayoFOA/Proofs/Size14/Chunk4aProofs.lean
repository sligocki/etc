import RayoFOA.NumberTheory.Mordell
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import RayoFOA.Proofs.Size14.Chunk4a1c
import RayoFOA.Proofs.Size14.Chunk4a2b
import RayoFOA.Proofs.Size14.Chunk4a2c
import RayoFOA.Proofs.Size14.Chunk4a3
import RayoFOA.Proofs.Size14.Chunk4a3b0
import RayoFOA.Proofs.Size14.Chunk4a3b1a
import RayoFOA.Proofs.Size14.Chunk4a3c0
import RayoFOA.Proofs.Size14.Chunk4a3c2b3
import RayoFOA.Proofs.Size14.Chunk4a3c5
import RayoFOA.Proofs.Size14.Chunk4a4
import RayoFOA.Proofs.Size14.Chunk4a4b0
import RayoFOA.Proofs.Size14.Chunk4a4b1a
import RayoFOA.Proofs.Size14.Chunk4a4b1b
import RayoFOA.Proofs.Size14.Chunk4a4b2
import RayoFOA.Proofs.Size14.Chunk4a4b3

/-!
# Size 14 Chunk 4a Proofs: `not(ex(ex(eq)))` (69/69 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

/-! ## Helper lemmas -/

private theorem mod_check2 (m : Nat) (hm : 0 < m) (f : Nat → Nat → Bool)
    (h : (List.range m).all fun i => (List.range m).all fun j => f i j)
    (a b : Nat) : f (a % m) (b % m) = true := by
  simp only [List.all_eq_true, List.mem_range] at h
  exact h (a % m) (Nat.mod_lt a hm) (b % m) (Nat.mod_lt b hm)

/-- Every natural number `n ≡ 3 (mod 4)` has a prime factor `p ≡ 3 (mod 4)`. -/
private theorem exists_prime_dvd_mod4_eq3 : ∀ n : Nat, n % 4 = 3 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hmod
    have hge : 2 ≤ n := by omega
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hmod⟩
    · obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hp_odd : p % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ p := by omega
        have h2n : 2 ∣ n := dvd_trans h2 hpdvd
        omega
      by_cases hp3 : p % 4 = 3
      · exact ⟨p, hpp, hpdvd, hp3⟩
      · have hp1 : p % 4 = 1 := by omega
        obtain ⟨q, hq⟩ := hpdvd
        have hqlt : q < n := by
          have hp2 : 2 ≤ p := hpp.two_le
          have hqpos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · omega
            · exact hpos
          nlinarith
        have hqmod : q % 4 = 3 := by
          have : (p * q) % 4 = 3 := by rw [← hq]; exact hmod
          rw [Nat.mul_mod, hp1] at this; omega
        obtain ⟨r, hrp, hrdvd, hrmod⟩ := ih q hqlt hqmod
        exact ⟨r, hrp, dvd_trans hrdvd ⟨p, by rw [hq, Nat.mul_comm]⟩, hrmod⟩

/-- No `a, b : Nat` satisfy `5 + a * a = b * (b * b)`. -/
private theorem no_sol_5_add_sq_eq_cube (a b : Nat) (h : 5 + a * a = b * (b * b)) : False := by
  have hb1 : b % 4 = 1 := by
    have h4 : (5 + a * a) % 4 = (b * (b * b)) % 4 := congrArg (· % 4) h
    have hchk := mod_check2 4 (by omega)
      (fun i j => !((5 + i * i) % 4 == (j * (j * j)) % 4) || j == 1) (by decide) a b
    have h4' : (5 + (a % 4) * (a % 4)) % 4 = ((b % 4) * ((b % 4) * (b % 4))) % 4 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h4
    simp only [h4', beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
    exact hchk
  have hm : (b * b + b + 1) % 4 = 3 := by
    rw [Nat.add_mod, Nat.add_mod (b * b), Nat.mul_mod, hb1]
  obtain ⟨p, hpp, hpdvd, hp3⟩ := exists_prime_dvd_mod4_eq3 (b * b + b + 1) hm
  have hfac : a * a + 4 = (b - 1) * (b * b + b + 1) := by
    have hge : 1 ≤ b := by omega
    zify [hge] at h ⊢; nlinarith
  have hp_dvd : p ∣ a * a + 4 := by
    rw [hfac]; exact dvd_mul_of_dvd_right hpdvd _
  haveI : Fact (Nat.Prime p) := ⟨hpp⟩
  have h0 : ((a : ZMod p) ^ 2 + (2 : ZMod p) ^ 2) = 0 := by
    have hcast : ((a * a + 4 : Nat) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    push_cast at hcast; linear_combination hcast
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by omega) h2d; omega
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(a : ZMod p) * (2 : ZMod p)⁻¹, ?_⟩
    rw [← pow_two, mul_pow, inv_pow]
    have h2sq : (2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 h2ne
    have : (a : ZMod p) ^ 2 = -((2 : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
    rw [this, neg_mul, mul_inv_cancel₀ h2sq]
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  exact hne3 hp3

private theorem no_sol_5_add_2y_eq_mul (y1 y2 : Nat) (h : 2 * y2 + 5 = y2 * (y1 * 5)) : False := by
  have hdvd : y2 ∣ 5 := by
    have h1 : y2 ∣ 2 * y2 := ⟨2, Nat.mul_comm _ _⟩
    have h2 : y2 ∣ y2 * (y1 * 5) := ⟨y1 * 5, rfl⟩
    rw [← h] at h2; exact (Nat.dvd_add_right h1).mp h2
  have hle := Nat.le_of_dvd (by omega) hdvd
  interval_cases y2 <;> omega

private theorem no_sol_y_add_9_eq_3mul (y1 y2 : Nat) (h : y2 + 9 = y2 * (y1 * 3)) : False := by
  have hdvd : y2 ∣ 9 := by
    have h1 : y2 ∣ y2 := dvd_refl y2
    have h2 : y2 ∣ y2 * (y1 * 3) := ⟨y1 * 3, rfl⟩
    rw [← h] at h2; exact (Nat.dvd_add_right h1).mp h2
  have hle := Nat.le_of_dvd (by omega) hdvd
  interval_cases y2 <;> omega

private theorem no_sol_sq_eq_3_mul_add_2 (y1 y2 : Nat) (h : y2 * y2 = 3 * (y2 * y1 + 2)) : False := by
  have h3 : 3 ∣ y2 * y2 := ⟨y2 * y1 + 2, h⟩
  have hy3 : 3 ∣ y2 := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3 |>.elim id id
  obtain ⟨k, rfl⟩ := hy3
  have : 3 * (k * k) = 3 * (k * y1) + 2 := by nlinarith
  omega

private theorem no_sol_add_5_eq_sq_sq (y1 y2 : Nat) (h : y2 + 5 = y2 * y2 + y1 * y1) : False := by
  match y2 with
  | 0 | 1 | 2 =>
    match y1 with
    | 0 | 1 | 2 => omega
    | k + 3 => nlinarith
  | k + 3 => nlinarith

private theorem no_sol_add_5_eq_sum_sq (y1 y2 : Nat) (h : y2 + 5 = (y2 + y1) * (y2 + y1)) : False := by
  by_cases hlt : y2 + y1 ≤ 2
  · have : (y2 + y1) * (y2 + y1) ≤ 4 := Nat.mul_le_mul hlt hlt
    omega
  · have hge : 3 ≤ y2 + y1 := by omega
    have : 3 * (y2 + y1) ≤ (y2 + y1) * (y2 + y1) := Nat.mul_le_mul hge (Nat.le_refl _)
    omega

/-! ## `sa = 1` (`Chunk4a1c`: 1 holdout) -/

theorem s14_notExExEq_1_v2_tag2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_1fast .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 1 (.var 2) 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_1_v2_tag2_eq] at h
  simp only [s14_notExExEq_1_v2_tag2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound14_of_witness 5 (by omega) ?_
  rintro ⟨y1, y2, heq⟩
  simp only [Formula.eval, Term.eval, extendEnv] at heq
  match y1, y2 with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 => omega
  | _ + 2, _ => nlinarith
  | _, _ + 3 => nlinarith

/-! ## `sa = 4` (`Chunk4a2b` + `Chunk4a2c`: 16 holdouts) -/

theorem s14_notExExEq_4_tag1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 1))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_4_tag1_eq] at h
  simp only [s14_notExExEq_4_tag1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · -- `y2²+1 = x*(y1+2)+1`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨4 * k + 2, 2 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2*(x+1) = y1²+3` -> witness `x = 4` (mod 5)
    refine bound14_of_witness 4 (by omega) ?_
    rintro ⟨y1, y2, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h5 : (y1 * y1 + 3) % 5 = 0 := by omega
    have hchk := mod_check2 5 (by omega) (fun i _ => (i * i + 3) % 5 != 0) (by decide) y1 0
    have h5' : ((y1 % 5) * (y1 % 5) + 3) % 5 = 0 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h5
    simp only [h5', bne_self_eq_false] at hchk; exact Bool.noConfusion hchk
  · -- `y2*(x+1) = y1³+1`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2*(x+1) = y1*x²+1`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2*(x+1) = x*(y1*x)+1`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_notExExEq_4_tag2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_4_tag2_eq] at h
  simp only [s14_notExExEq_4_tag2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound14_of_unsat fun x h => ?_
  match x with
  | 0 => exact h ⟨1, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  | 1 => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  | k + 2 => exact h ⟨k, k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_notExExEq_4_tag3_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 3))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_4_tag3_eq] at h
  simp only [s14_notExExEq_4_tag3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y2²+1 = y2*(y1+x+1)` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, y2, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    have hdvd : y2 ∣ 1 := by
      have h1 : y2 ∣ y2 * y2 := ⟨y2, rfl⟩
      have h2 : y2 ∣ y2 * (y1 + 2 + 1) := ⟨y1 + 2 + 1, rfl⟩
      rw [← heq] at h2; exact (Nat.dvd_add_right h1).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases y2 <;> omega
  · -- `y2²+1 = y1*(y2+x+1)`
    exact bound14_of_unsat fun x h => h ⟨x * x + 1, x * x + x + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2²+1 = y1*(y1*x+1)` -> witness `x = 5` (mod 9)
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h9 : (y2 * y2 + 1) % 9 = (y1 * (y1 * 5 + 1)) % 9 := congrArg (· % 9) heq
    have hchk := mod_check2 9 (by omega) (fun i j => (j * j + 1) % 9 != (i * (i * 5 + 1)) % 9) (by decide) y1 y2
    have heq' : ((y2 % 9) * (y2 % 9) + 1) % 9 = ((y1 % 9) * ((y1 % 9) * 5 + 1)) % 9 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h9
    simp only [heq', bne_self_eq_false] at hchk; exact Bool.noConfusion hchk
  · -- `y2²+1 = (y1+1)*(y2+x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k * k, k * k + k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2*(y2+1) = x*(y1+3)`
    exact bound14_of_unsat fun x h => h ⟨9 * x, 3 * x, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2*(y2+1) = x*(y1²+1)` -> witness `x = 5` (mod 9)
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩
    simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h9 : (y2 * (y2 + 1)) % 9 = (5 * (y1 * y1 + 1)) % 9 := congrArg (· % 9) heq
    have hchk := mod_check2 9 (by omega) (fun i j => (j * (j + 1)) % 9 != (5 * (i * i + 1)) % 9) (by decide) y1 y2
    have heq' : ((y2 % 9) * ((y2 % 9) + 1)) % 9 = (5 * ((y1 % 9) * (y1 % 9) + 1)) % 9 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h9
    simp only [heq', bne_self_eq_false] at hchk; exact Bool.noConfusion hchk
  · -- `x*(y2+1) = y1*(y1*(y1+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + 3 * k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `x*(y2+1) = y1*(y1*(x+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + 3 * k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `x*(y2+1) = (y1+1)*(y1*y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + 3 * k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `x*(y2+1) = (x+1)*(y1*y1)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 1, k * k + 3 * k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

/-! ## `sa = 3` (`Chunk4a3`, `Chunk4a3b0`, `Chunk4a3b1a`, `Chunk4a3c0`, `Chunk4a3c2b3`, `Chunk4a3c5`: 25 holdouts) -/

theorem s14_notExExEq_3_tag1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 3 1))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_3_tag1_eq] at h
  simp only [s14_notExExEq_3_tag1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · -- `y2² = (y1+(y1+x))+2`
    refine bound14_of_unsat fun x h => ?_
    have hev : 2 ∣ (x + 1) * (x + 2) := by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * (k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
    obtain ⟨q, hq⟩ := hev
    exact h ⟨q, x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; nlinarith⟩
  · -- `y2² = (x+(y1+y1))+2`
    refine bound14_of_unsat fun x h => ?_
    have hev : 2 ∣ (x + 1) * (x + 2) := by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * (k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
    obtain ⟨q, hq⟩ := hev
    exact h ⟨q, x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; nlinarith⟩
  · -- `y2*y1 = (x+1)*(y2+y1)+1`
    exact bound14_of_unsat fun x h => h ⟨x * x + 3 * x + 3, x + 2, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_notExExEq_3_tag2_k0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 2 0 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_3_tag2_k0_eq] at h
  simp only [s14_notExExEq_3_tag2_k0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · -- `y2+x = y2²+y1²` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_add_5_eq_sq_sq y1 y2 heq
  · -- `y1+x = y2²+y1²` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_add_5_eq_sq_sq y2 y1 (by omega)

theorem s14_notExExEq_3_tag2_k1_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 2 1 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_3_tag2_k1_4_eq] at h
  simp only [s14_notExExEq_3_tag2_k1_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y2² = x + y1*(y1+y1)` -> witness `x = 3` (mod 8)
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h8 : (y2 * y2) % 8 = (3 + y1 * (y1 + y1)) % 8 := congrArg (· % 8) heq
    have hchk := mod_check2 8 (by omega) (fun i j => (j * j) % 8 != (3 + i * (i + i)) % 8) (by decide) y1 y2
    have heq' : ((y2 % 8) * (y2 % 8)) % 8 = (3 + (y1 % 8) * ((y1 % 8) + (y1 % 8))) % 8 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h8
    simp only [heq', bne_self_eq_false] at hchk; exact Bool.noConfusion hchk
  · -- `y2² = x + y1³` -> witness `x = 2` (Mordell!)
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact square_ne_cube_add_two ⟨y2, y1, by omega⟩
  · -- `y2² = x + x*(y1+2)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨9 * k + 6, 3 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = x + x*(y1+x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨3 * k + 2, 2 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = x + (x + y1*x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨4 * k + 2, 2 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = (x+x) + y1*x`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨4 * k + 2, 2 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_notExExEq_3_tag3_k0_6_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 3 0 6))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_3_tag3_k0_6_eq] at h
  simp only [s14_notExExEq_3_tag3_k0_6_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound14_of_witness 5 (by omega) ?_
  rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
  exact no_sol_add_5_eq_sum_sq y2 y1 (by linear_combination heq)

theorem s14_notExExEq_3_a8_mul33_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulLe4a 2 (.add (.var 0) (.var 2)) 3 3))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_3_a8_mul33_eq] at h
  simp only [s14_notExExEq_3_a8_mul33_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound14_of_witness 5 (by omega) ?_
  rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
  exact no_sol_add_5_eq_sum_sq y1 y2 heq

theorem s14_notExExEq_3_tag3_k5_6_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 3 5 6))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_3_tag3_k5_6_eq] at h
  simp only [s14_notExExEq_3_tag3_k5_6_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y2² = x*(y1+4)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨4 * k, 2 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = x*(y2*y1+2)` -> witness `x = 3` (mod 9)
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_sq_eq_3_mul_add_2 y1 y2 heq
  · -- `y2² = x*(y1+x+2)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨3 * k + 1, 2 * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = x*(y1*x+2)` -> witness `x = 3` (mod 9)
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h3 : 3 ∣ y2 * y2 := ⟨y1 * 3 + 2, heq⟩
    have hy3 : 3 ∣ y2 := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3 |>.elim id id
    obtain ⟨k, rfl⟩ := hy3
    have : 3 * (k * k) = 3 * y1 + 2 := by nlinarith
    omega
  · -- `y2² = x*(y1+x²)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨(k + 1) * (k + 1) * k, (k + 1) * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = x*(x*(y1+x))`
    exact bound14_of_unsat fun x h => h ⟨x * x + x + 1, x * (x + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = x*((y1+1)*(x+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k * k + 3 * k + 1, (k + 1) * (k + 2), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = (y1+1)*(x*(x+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k * k + 3 * k + 1, (k + 1) * (k + 2), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = (x+1)*(y1+3)`
    exact bound14_of_unsat fun x h => h ⟨9 * x + 6, 3 * (x + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = (x+1)*(x*(y1+1))`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k * k + 3 * k + 1, (k + 1) * (k + 2), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2² = (y1+x)*(x*x)`
    exact bound14_of_unsat fun x h => h ⟨x * x + x + 1, x * (x + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y1² = x*(y2*y1+2)` -> witness `x = 3` (mod 9)
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_sq_eq_3_mul_add_2 y2 y1 (by rw [heq, Nat.mul_comm y2 y1])

/-! ## `sa = 5` (`Chunk4a4`, `Chunk4a4b0`, `Chunk4a4b1a`, `Chunk4a4b1b`, `Chunk4a4b2`, `Chunk4a4b3`: 27 holdouts) -/

theorem s14_notExExEq_5_tag2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 5 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_5_tag2_eq] at h
  simp only [s14_notExExEq_5_tag2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · -- `y2²+2 = x + y2*y1`
    refine bound14_of_unsat fun x h => ?_
    match x with
    | 0 => exact h ⟨3, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 1 => exact h ⟨2, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 2 => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | k + 3 => exact h ⟨k, k + 1, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y1²+2 = x + y2*y1`
    refine bound14_of_unsat fun x h => ?_
    match x with
    | 0 => exact h ⟨1, 3, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 1 => exact h ⟨1, 2, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 2 => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | k + 3 => exact h ⟨k + 1, k, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `3*y2 = y1 + x²`
    exact bound14_of_unsat fun x h => h ⟨2 * (x * x), x * x, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2 + x² = 3*y1`
    exact bound14_of_unsat fun x h => h ⟨x * x, 2 * (x * x), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_notExExEq_5_tag3_k0_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 0 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_5_tag3_k0_4_eq] at h
  simp only [s14_notExExEq_5_tag3_k0_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · -- `y2*(y2+1)+1 = y2*(y1+x)` -> witness `x = 4`
    refine bound14_of_witness 4 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have hdvd : y2 ∣ 1 := by
      have h1 : y2 ∣ y2 * (y2 + 1) := ⟨y2 + 1, rfl⟩
      have h2 : y2 ∣ y2 * (y1 + 4) := ⟨y1 + 4, rfl⟩
      rw [← heq] at h2; exact (Nat.dvd_add_right h1).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases y2 <;> omega
  · -- `y2*(y2+1)+1 = y1*(y2+x)`
    refine bound14_of_unsat fun x h => ?_
    match x with
    | 0 => exact h ⟨3, 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 1 => exact h ⟨1, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | k + 2 => exact h ⟨k * k + k + 1, (k + 1) * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2³ = x*(y1+2)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨8 * (k + 1) * (k + 1) - 2, 2 * (k + 1), by
        simp only [Formula.eval, Term.eval, extendEnv]
        have hge : 2 ≤ 8 * (k + 1) * (k + 1) := by nlinarith
        zify [hge]; ring⟩

theorem s14_notExExEq_5_tag3_k1_8_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 1 8))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_5_tag3_k1_8_eq] at h
  simp only [s14_notExExEq_5_tag3_k1_8_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · -- `y2*x+2 = y1*(y2+x)`
    refine bound14_of_unsat fun x h => ?_
    match x with
    | 0 => exact h ⟨1, 2, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 1 => exact h ⟨2, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | k + 2 => exact h ⟨k + 1, k * (k + 3), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y1+(y1+x) = x*(y2*y1)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y2 y1 (by linear_combination heq)
  · -- `x+(y1+y1) = x*(y2*y1)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y2 y1 (by linear_combination heq)

theorem s14_notExExEq_5_tag3_k5_8_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 5 8))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_5_tag3_k5_8_eq] at h
  simp only [s14_notExExEq_5_tag3_k5_8_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y2²+2 = y2*(y1+x)` -> witness `x = 4`
    refine bound14_of_witness 4 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have hdvd : y2 ∣ 2 := by
      have h1 : y2 ∣ y2 * y2 := ⟨y2, rfl⟩
      have h2 : y2 ∣ y2 * (y1 + 4) := ⟨y1 + 4, rfl⟩
      rw [← heq] at h2; exact (Nat.dvd_add_right h1).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases y2 <;> omega
  · -- `y2²+2 = y1*(y2+x)`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨3, 2, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k * k + 2, k * k + k + 2, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2+(y2+x) = y2*(y1*x)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y1 y2 (by linear_combination heq)
  · -- `y2+(y2+x) = y1*(y2*x)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y1 y2 (by linear_combination heq)
  · -- `y2+(y2+x) = x*(y2*y1)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y1 y2 (by linear_combination heq)
  · -- `x+(y2+y2) = y2*(y1*x)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y1 y2 (by linear_combination heq)
  · -- `x+(y2+y2) = y1*(y2*x)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y1 y2 (by linear_combination heq)
  · -- `x+(y2+y2) = x*(y2*y1)` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_2y_eq_mul y1 y2 (by linear_combination heq)

theorem s14_notExExEq_5_tag3_k2_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 2 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_5_tag3_k2_4_eq] at h
  simp only [s14_notExExEq_5_tag3_k2_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · -- `x*(y2+1)+1 = y1³`
    refine bound14_of_unsat fun x h => ?_
    cases x with
    | zero => exact h ⟨1, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact h ⟨k + 2, (k + 1) * (k + 1) + 3 * (k + 1) + 2, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · -- `y2*(y1+x) = (y2+1)²` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have hdvd : y2 ∣ 1 := by
      have h1 : y2 ∣ y2 * (y2 + 2) := ⟨y2 + 2, rfl⟩
      have h2 : y2 ∣ (y2 + 1) * (y2 + 1) := ⟨y1 + 5, heq.symm⟩
      have h3 : (y2 + 1) * (y2 + 1) = y2 * (y2 + 2) + 1 := by ring
      rw [h3] at h2; exact (Nat.dvd_add_right h1).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases y2 <;> omega
  · -- `y2*(y1+x) = (y1+1)²` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have hdvd : (y1 + 2) ∣ 1 := by
      have h1 : (y1 + 2) ∣ y1 * (y1 + 2) := ⟨y1, Nat.mul_comm _ _⟩
      have h2 : (y1 + 2) ∣ (y1 + 1) * (y1 + 1) := ⟨y2, by rw [← heq, Nat.mul_comm]⟩
      have h3 : (y1 + 1) * (y1 + 1) = y1 * (y1 + 2) + 1 := by ring
      rw [h3] at h2; exact (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd (by omega) hdvd; omega

theorem s14_notExExEq_5_tag3_k3_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 3 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notExExEq_5_tag3_k3_4_eq] at h
  simp only [s14_notExExEq_5_tag3_k3_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `y2+x² = y2*(y1*x)` -> witness `x = 3`
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_y_add_9_eq_3mul y1 y2 (by linear_combination heq)
  · -- `y2+x² = y1*(y2*x)` -> witness `x = 3`
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_y_add_9_eq_3mul y1 y2 (by linear_combination heq)
  · -- `y2+x² = x*(y2*y1)` -> witness `x = 3`
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_y_add_9_eq_3mul y1 y2 (by linear_combination heq)
  · -- `y1+x² = x*(y2*y1)` -> witness `x = 3`
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_y_add_9_eq_3mul y2 y1 (by linear_combination heq)
  · -- `x+y2² = y1*(y1+y1)` -> witness `x = 3` (mod 8)
    refine bound14_of_witness 3 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    have h8 : (3 + y2 * y2) % 8 = (y1 * (y1 + y1)) % 8 := congrArg (· % 8) heq
    have hchk := mod_check2 8 (by omega) (fun i j => (3 + j * j) % 8 != (i * (i + i)) % 8) (by decide) y1 y2
    have heq' : (3 + (y2 % 8) * (y2 % 8)) % 8 = ((y1 % 8) * ((y1 % 8) + (y1 % 8))) % 8 := by
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h8
    simp only [heq', bne_self_eq_false] at hchk; exact Bool.noConfusion hchk
  · -- `x+y2² = y1³` -> witness `x = 5`
    refine bound14_of_witness 5 (by omega) ?_
    rintro ⟨y1, y2, heq⟩; simp only [Formula.eval, Term.eval, extendEnv] at heq
    exact no_sol_5_add_sq_eq_cube y2 y1 heq

end RayoFOA
