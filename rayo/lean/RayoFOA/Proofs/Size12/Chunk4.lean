import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 4: `ex(eq sa=1..5)`

Proves all 14 holdouts in `ex(eq)`:
- `sa = 1, 2, 4`: 0 holdouts
- `sa = 5`: 6 holdouts (4 by `v ∣ 2`, 2 by irrationality of `√2`)
- `sa = 3`: 8 holdouts (2 with witness `x = 2`, 2 Mayo champions with witnesses `x = 14, 79`,
  2 by irrationality of `√5`, 2 parameterized by the Mordell curve `y² = x³ + 2`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_exEqs_1 : holdouts12 (s12WrapEx (s12EqsAt 1 10 1)) = [] := by decide
theorem s12_exEqs_2 : holdouts12 (s12WrapEx (s12EqsAt 1 10 2)) = [] := by decide
theorem s12_exEqs_4 : holdouts12 (s12WrapEx (s12EqsAt 1 10 4)) = [] := by decide

/-- Irrationality of √2 over ℕ: `a² = 2·b² → b = 0`. -/
private theorem no_sq_eq_two_sq (b : Nat) : ∀ a : Nat, a * a = 2 * (b * b) → b = 0 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a h
    by_cases hb : b = 0
    · exact hb
    · have ha_even : a % 2 = 0 := by
        have hmod : (a * a) % 2 = 0 := by omega
        rw [Nat.mul_mod] at hmod
        have : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases this with h0 | h1
        · exact h0
        · rw [h1] at hmod; simp at hmod
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb2 : b * b = 2 * (a' * a') := by
        rw [ha_eq] at h
        have : (2 * a') * (2 * a') = 4 * (a' * a') := by
          have h1 : (2 * a') * (2 * a') = 2 * (2 * (a' * a')) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm a' 2 a']
          omega
        omega
      have ha'_lt : a' < b := by
        by_cases hle : b ≤ a'
        · have : b * b ≤ a' * a' := Nat.mul_le_mul hle hle
          have : b * b > 0 := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
          omega
        · omega
      have ha'0 := ih a' ha'_lt b hb2
      rw [ha'0] at hb2
      have := Nat.mul_eq_zero.mp hb2
      omega

/-- Irrationality of √5 over ℕ: `a² = 5·b² → b = 0`. -/
private theorem no_sq_eq_five_sq (b : Nat) : ∀ a : Nat, a * a = 5 * (b * b) → b = 0 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a h
    by_cases hb : b = 0
    · exact hb
    · have ha_div5 : a % 5 = 0 := by
        have hmod : (a * a) % 5 = 0 := by omega
        rw [Nat.mul_mod] at hmod
        have : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4
        · exact h0
        · rw [h1] at hmod; simp at hmod
        · rw [h2] at hmod; simp at hmod
        · rw [h3] at hmod; simp at hmod
        · rw [h4] at hmod; simp at hmod
      let a' := a / 5
      have ha_eq : a = 5 * a' := by omega
      have hb2 : b * b = 5 * (a' * a') := by
        rw [ha_eq] at h
        have : (5 * a') * (5 * a') = 25 * (a' * a') := by
          have h1 : (5 * a') * (5 * a') = 5 * (5 * (a' * a')) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm a' 5 a']
          omega
        omega
      have ha'_lt : a' < b := by
        by_cases hle : b ≤ a'
        · have : b * b ≤ a' * a' := Nat.mul_le_mul hle hle
          have : b * b > 0 := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
          omega
        · omega
      have ha'0 := ih a' ha'_lt b hb2
      rw [ha'0] at hb2
      have := Nat.mul_eq_zero.mp hb2
      omega

/-- Helper for `u² = (v + 1) * (u + v + 1)` → impossible by `√5 ∉ ℚ`. -/
private theorem no_sq_eq_golden (u v : Nat) (h : u * u = (v + 1) * (u + v + 1)) : False := by
  have hge : 2 * u ≥ v + 1 := by
    by_cases hlt : 2 * u < v + 1
    · have : u < v + 1 := by omega
      have : u * u < (v + 1) * (v + 1) := Nat.mul_lt_mul_of_lt_of_lt this this
      have : (v + 1) * (v + 1) ≤ (v + 1) * (u + v + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  let a := 2 * u - (v + 1)
  have ha : a + (v + 1) = 2 * u := by omega
  have hsq : a * a = 5 * ((v + 1) * (v + 1)) := by
    have h1 : (a + (v + 1)) * (a + (v + 1)) = 4 * (u * u) := by
      rw [ha]
      have : (2 * u) * (2 * u) = 2 * (2 * (u * u)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm u 2 u]
      omega
    have h2 : (a + (v + 1)) * (a + (v + 1)) = a * a + 2 * (a * (v + 1)) + (v + 1) * (v + 1) := by
      rw [Nat.add_mul, Nat.mul_add a, Nat.mul_add (v + 1), Nat.mul_comm (v + 1) a]; omega
    have h3 : 4 * ((v + 1) * (u + v + 1)) = 4 * ((v + 1) * u) + 4 * ((v + 1) * (v + 1)) := by
      rw [show u + v + 1 = u + (v + 1) by omega, Nat.mul_add, Nat.mul_add]
    have h4 : 2 * (a * (v + 1)) + 2 * ((v + 1) * (v + 1)) = 4 * ((v + 1) * u) := by
      have : (a + (v + 1)) * (v + 1) = (2 * u) * (v + 1) := by rw [ha]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm u (v + 1)] at this
      omega
    rw [h] at h1; omega
  have h0 := no_sq_eq_five_sq (v + 1) a hsq
  omega

/-- Helper for `a² + 2 = a * b²` → impossible over `ℕ`. -/
private theorem no_sq_add2_eq_mul_sq (a b : Nat) (h : a * a + 2 = a * (b * b)) : False := by
  have ha_le : a ≤ 2 := by
    by_cases hgt : a > 2
    · cases b with
      | zero => simp at h
      | succ b' =>
        have h1 : a * a + 2 = a * ((b' + 1) * (b' + 1)) := h
        have hdvd : a ∣ 2 := by
          refine ⟨(b' + 1) * (b' + 1) - a, ?_⟩
          have hge : a ≤ (b' + 1) * (b' + 1) := by
            by_cases hlt : (b' + 1) * (b' + 1) < a
            · have : a * ((b' + 1) * (b' + 1)) < a * a := Nat.mul_lt_mul_of_pos_left hlt (by omega)
              omega
            · omega
          rw [Nat.mul_sub]; omega
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    · omega
  match a with
  | 0 => simp at h
  | 1 =>
    simp at h
    cases b with
    | zero => simp at h
    | succ b' =>
      cases b' with
      | zero => simp at h
      | succ b'' =>
        have : (b'' + 1 + 1) * (b'' + 1 + 1) ≥ 4 := Nat.mul_le_mul (show 2 ≤ b'' + 1 + 1 by omega) (show 2 ≤ b'' + 1 + 1 by omega)
        omega
  | 2 =>
    have hb2 : b * b = 3 := by omega
    cases b with
    | zero => simp at hb2
    | succ b' =>
      cases b' with
      | zero => simp at hb2
      | succ b'' =>
        have : (b'' + 1 + 1) * (b'' + 1 + 1) ≥ 4 := Nat.mul_le_mul (show 2 ≤ b'' + 1 + 1 by omega) (show 2 ≤ b'' + 1 + 1 by omega)
        omega

private def s12_exEqs_3_list : List (Formula 0) :=
  [ .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 1)))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0)))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.mul (.var 1) (.mul (.var 1) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.add (.var 0) (.var 1)))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.succ (.succ (.mul (.var 0) (.mul (.var 0) (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 0)) (.succ (.add (.var 0) (.var 1)))))
  ]

theorem s12_exEqs_3_eq :
    holdouts12 (s12WrapEx (s12EqsAt 1 10 3)) = s12_exEqs_3_list := by decide

theorem s12_exEqs_3_bound
    (hMordell : ∀ a b : Nat, a * a ≠ b * (b * b) + 2)
    (φ : Formula 0) (h : φ ∈ holdouts12 (s12WrapEx (s12EqsAt 1 10 3))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_exEqs_3_eq] at h
  simp only [s12_exEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound12_of_witness 2 (by omega) ⟨14, rfl⟩
  · exact bound12_of_witness 2 (by omega) ⟨14, rfl⟩
  · exact bound12_of_two_witnesses 14 79 (by omega) (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩
  · exact bound12_of_two_witnesses 14 79 (by omega) (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    exact hMordell y1 m hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    exact no_sq_eq_golden y1 m hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    exact hMordell m y1 hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    have hy1' : m * m = (y1 + 1) * (m + y1 + 1) := by
      have : y1 + m + 1 = m + y1 + 1 := by omega
      rw [← this]; exact hy1
    exact no_sq_eq_golden m y1 hy1'

private def s12_exEqs_5_list : List (Formula 0) :=
  [ .ex (.eq (.succ (.succ (.mul (.var 0) (.var 0)))) (.mul (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.succ (.mul (.var 0) (.var 0)))) (.mul (.var 1) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.mul (.var 1) (.var 1)))) (.mul (.var 0) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.mul (.var 1) (.var 1)))) (.mul (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.mul (.var 0) (.add (.var 0) (.var 0))) (.mul (.succ (.var 1)) (.succ (.var 1))))
  , .ex (.eq (.mul (.var 1) (.add (.var 1) (.var 1))) (.mul (.succ (.var 0)) (.succ (.var 0))))
  ]

theorem s12_exEqs_5_eq :
    holdouts12 (s12WrapEx (s12EqsAt 1 10 5)) = s12_exEqs_5_list := by decide

theorem s12_exEqs_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapEx (s12EqsAt 1 10 5))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_exEqs_5_eq] at h
  simp only [s12_exEqs_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    exact no_sq_add2_eq_mul_sq y1 m hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    have : m * (y1 * m) = y1 * (m * m) := by simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [this] at hy1
    exact no_sq_add2_eq_mul_sq y1 m hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    have : y1 * (y1 * m) = m * (y1 * y1) := by simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [this] at hy1
    exact no_sq_add2_eq_mul_sq m y1 hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    exact no_sq_add2_eq_mul_sq m y1 hy1
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    have h2 : (m + 1) * (m + 1) = 2 * (y1 * y1) := by
      have : y1 * (y1 + y1) = 2 * (y1 * y1) := by simp [Nat.mul_add]; omega
      omega
    have := no_sq_eq_two_sq y1 (m + 1) h2
    rw [this] at h2; simp at h2
  · refine bound12_of_unsat fun m ⟨y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1
    have h2 : (y1 + 1) * (y1 + 1) = 2 * (m * m) := by
      have : m * (m + m) = 2 * (m * m) := by simp [Nat.mul_add]; omega
      omega
    have := no_sq_eq_two_sq m (y1 + 1) h2
    rw [this] at h2; simp at h2

end RayoFOA
