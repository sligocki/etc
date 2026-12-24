import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import RayoFOA.Proofs.Size14.Chunk8a4b
import RayoFOA.Proofs.Size14.Chunk8a4c0
import RayoFOA.Proofs.Size14.Chunk8a4c1
import RayoFOA.Proofs.Size14.Chunk8a5b0
import RayoFOA.Proofs.Size14.Chunk8a5b1

/-!
# Size 14 Chunk 8a Proofs: `ex(ex(eq))` (42/42 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

private theorem exists_prime_dvd_mod4_eq3' : ∀ n : Nat, n % 4 = 3 → ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3 := by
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

/-- No `a, b, c : Nat` satisfy `a * a + 1 = c * (b * (b + 2))`. -/
private theorem no_sq_add1_eq_mul_b_b2 (a b c : Nat) (h : a * a + 1 = c * (b * (b + 2))) : False := by
  by_cases hpar : b % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hpar
    have h4 : 4 ∣ a * a + 1 := ⟨c * (k * (k + 1)), by linear_combination h⟩
    have hmod : (a * a + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · rw [Nat.add_mod, Nat.mul_mod, h0] at hmod; omega
    · rw [Nat.add_mod, Nat.mul_mod, h1] at hmod; omega
    · rw [Nat.add_mod, Nat.mul_mod, h2] at hmod; omega
    · rw [Nat.add_mod, Nat.mul_mod, h3] at hmod; omega
  · have hm : (b * (b + 2)) % 4 = 3 := by
      have : b % 4 = 1 ∨ b % 4 = 3 := by omega
      rcases this with h1 | h3
      · rw [Nat.mul_mod, Nat.add_mod b 2, h1]
      · rw [Nat.mul_mod, Nat.add_mod b 2, h3]
    obtain ⟨p, hpp, hpdvd, hp3⟩ := exists_prime_dvd_mod4_eq3' (b * (b + 2)) hm
    have hp_dvd : p ∣ a * a + 1 := by
      rw [h]; exact dvd_mul_of_dvd_right hpdvd c
    have : Fact (Nat.Prime p) := ⟨hpp⟩
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p), ?_⟩
      have hcast : ((a * a + 1 : Nat) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
      push_cast at hcast; linear_combination -hcast
    exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hp3

/-- No `a, b, c : Nat` satisfy `b * b * c = c + a * a + 1`. -/
private theorem no_sq_mul_eq_add_sq_add1 (a b c : Nat) (h : b * b * c = c + a * a + 1) : False := by
  match b with
  | 0 => simp at h
  | 1 => simp at h; omega
  | k + 2 =>
    exact no_sq_add1_eq_mul_b_b2 a (k + 1) c (by linear_combination -h)

/-- No `t, b : Nat` satisfy `t + 1 = t * (b * b)`. -/
private theorem no_succ_eq_self_mul_sq (t b : Nat) (h : t + 1 = t * (b * b)) : False := by
  match t with
  | 0 => simp at h
  | 1 =>
    match b with
    | 0 | 1 => omega
    | k + 2 => nlinarith
  | m + 2 =>
    match b with
    | 0 | 1 => omega
    | k + 2 =>
      have hk : 4 ≤ (k + 2) * (k + 2) := by nlinarith
      nlinarith

/-- No `a, b, c : Nat` satisfy `a * (c + 2) = b * (c + 2) + 1`. -/
private theorem no_mul_eq_mul_add1 (a b c : Nat) (h : a * (c + 2) = b * (c + 2) + 1) : False := by
  have hdvd : (c + 2) ∣ 1 := by
    have h1 : (c + 2) ∣ a * (c + 2) := ⟨a, Nat.mul_comm _ _⟩
    have h2 : (c + 2) ∣ b * (c + 2) := ⟨b, Nat.mul_comm _ _⟩
    rw [h] at h1; exact (Nat.dvd_add_right h2).mp h1
  have := Nat.le_of_dvd (by omega) hdvd; omega

theorem s14_exExEq_4_tag2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExEq_4 .both 67 (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 11 4 2)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExEq_4_tag2_eq] at h
  simp only [s14_exExEq_4_tag2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y1 x (by omega)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y1 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y2 x (by omega)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y2 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq x y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq x y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y2 y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y2 y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq y1 y2 (by linear_combination heq)

theorem s14_exExEq_4_tag3_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExEq_4 .both 67 (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 4 3 0 2)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExEq_4_tag3_0_eq] at h
  simp only [s14_exExEq_4_tag3_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 + y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 + y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 + x) y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 + x) y1 (by linear_combination heq)

theorem s14_exExEq_4_tag3_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExEq_4 .both 67 (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 4 3 1 2)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExEq_4_tag3_1_eq] at h
  simp only [s14_exExEq_4_tag3_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 y2 y1 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 y2 x y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 y2 y1 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 y2 x y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 y2 y1 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 y2 x y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_succ_eq_self_mul_sq (y2 * y1) x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 x y2 y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 x y1 y2 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 x y2 y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_add1_eq_mul_b_b2 x y1 y2 (by linear_combination heq)

theorem s14_exExEq_5_tag1_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExEq_5 .both 67 (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 5 1 0 2)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExEq_5_tag1_0_eq] at h
  simp only [s14_exExEq_5_tag1_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_mul_eq_mul_add1 y2 y1 x heq
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 x y2 y1 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 y1 y2 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 x y1 y2 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 y1 x y2 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 x y1 y2 (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_mul_eq_mul_add1 x y1 y2 heq
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 y1 y2 x (by linear_combination heq)
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_sq_mul_eq_add_sq_add1 y1 x y2 (by linear_combination heq)

theorem s14_exExEq_5_tag1_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExEq_5 .both 67 (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 5 1 1 2)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExEq_5_tag1_1_eq] at h
  simp only [s14_exExEq_5_tag1_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact no_mul_eq_mul_add1 y2 x y1 heq

end RayoFOA
