import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 3: `not(ex(not(...)))` and `not(ex(ex(...)))`

Sub-sliced by inner constructor for fast, low-memory kernel `decide`.
91 holdouts total, all elementary UNSAT or small-witness (`x ≤ 4`) proofs.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem nat_mul_succ_even (n : Nat) : (n + n * n) % 2 = 0 := by
  have : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases this with h0 | h1
  · rw [Nat.add_mod, Nat.mul_mod, h0]
  · rw [Nat.add_mod, Nat.mul_mod, h1]

private theorem no_sq_eq_two (n : Nat) : n * n ≠ 2 := by
  match n with
  | 0 => simp
  | 1 => simp
  | n' + 2 => have : (n' + 2) * (n' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ n' + 2 by omega) (show 2 ≤ n' + 2 by omega); omega

-- `not(ex(not(...)))` where inner `not` body has size 9 (s' = 8)
theorem s12_notExNotEqs_1 :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 1)))) = [] := by decide
theorem s12_notExNotEqs_2 :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 2)))) = [] := by decide
theorem s12_notExNotEqs_3 :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 3)))) = [] := by decide
theorem s12_notExNotEqs_4 :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 4)))) = [] := by decide

theorem s12_notExNotAnds_4 :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12AndsAt 1 8 4)))) = [] := by decide

private def s12_notExNotAnds_3_list : List (Formula 0) :=
  [ .not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.not (.eq (.var 0) (.var 1))))))) ]

theorem s12_notExNotAnds_3_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12AndsAt 1 8 3)))) = s12_notExNotAnds_3_list := by decide

theorem s12_notExNotAnds_3_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12AndsAt 1 8 3))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExNotAnds_3_eq] at h
  simp only [s12_notExNotAnds_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact bound12_of_witness 0 (by omega)
    (fun ⟨y1, hnot⟩ => hnot ⟨rfl, ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩)

private def s12_notExNotEx_list : List (Formula 0) :=
  [ (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.add (.var 0) (.var 1))))))))
  , (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.mul (.var 1) (.var 1))))))))
  , (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 1) (.add (.var 0) (.var 0))))))))
  , (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 1) (.mul (.var 0) (.var 0))))))))
  , (.not (.ex (.not (.ex (.eq (.succ (.succ (.var 2))) (.succ (.add (.var 0) (.var 1))))))))
  , (.not (.ex (.not (.ex (.eq (.succ (.succ (.var 2))) (.mul (.var 0) (.succ (.var 1))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.var 2)))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.add (.var 2) (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.mul (.var 2) (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 2) (.succ (.var 2))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.succ (.succ (.var 0)))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.add (.var 0) (.var 0))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.mul (.var 0) (.var 0))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.succ (.var 1))))))))
  , (.not (.ex (.not (.ex (.eq (.add (.var 2) (.var 2)) (.succ (.add (.var 0) (.var 1))))))))
  , (.not (.ex (.not (.ex (.eq (.mul (.var 2) (.var 2)) (.succ (.add (.var 0) (.var 1))))))))
  , (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2)))))))))
  , (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.add (.var 0) (.var 0)))))))))
  , (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 2)))))))))
  , (.not (.ex (.not (.ex (.not (.eq (.var 2) (.add (.var 1) (.mul (.var 0) (.var 1)))))))))
  , (.not (.ex (.not (.ex (.not (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 2)))))))))
  , (.not (.ex (.not (.ex (.not (.eq (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1)))))))))
  , (.not (.ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2))))))))
  ]

theorem s12_notExNotEx_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12WrapEx (enumPrunedFormulas 2 8))))) = s12_notExNotEx_list := by decide

theorem s12_notExNotEx_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapNot (s12WrapEx (enumPrunedFormulas 2 8)))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExNotEx_eq] at h
  simp only [s12_notExNotEx_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy2
      have : (m + 2) * (m + 2) ≥ m + 2 := Nat.le_mul_of_pos_right _ (by omega); omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy2
      cases y2 with
      | zero => simp at hy2
      | succ k => have : (k + 1) * (m + 2 + 1) ≥ m + 2 + 1 := Nat.le_mul_of_pos_left _ (by omega); omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨y1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
  · refine bound12_of_unsat fun m hm => ?_
    apply hm; refine ⟨m * m + m + 1, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hlo : (m + 1) * (m + 1) < y2 * y2 := by
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hhi : y2 * y2 < (m + 2) * (m + 2) := by
      have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    by_cases hle : y2 ≤ m + 1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : m + 2 ≤ y2 := by omega
      have := Nat.mul_le_mul hge hge; omega
  · refine bound12_of_unsat fun m hm => ?_
    apply hm; refine ⟨m + 2, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hlo : (m + 1) * (m + 1) < y2 * y2 := by
      have : (m + 1) * (m + 1) < (m + 2) * (m + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
    have hhi : y2 * y2 < (m + 2) * (m + 2) := by
      have : (m + 2) * (m + 1) < (m + 2) * (m + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); omega
    by_cases hle : y2 ≤ m + 1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : m + 2 ≤ y2 := by omega
      have := Nat.mul_le_mul hge hge; omega
  · exact bound12_of_unsat fun m hm => hm ⟨m + 4, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨2 * m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m * m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m * (m + 1) + 1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_witness 3 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨y1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
  · exact bound12_of_unsat fun m hm => hm ⟨m, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · refine bound12_of_unsat fun m hm => ?_
    apply hm; refine ⟨m * m + m + 3, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hlo : (m + 1) * (m + 1) < y2 * y2 := by
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hhi : y2 * y2 < (m + 2) * (m + 2) := by
      have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    by_cases hle : y2 ≤ m + 1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : m + 2 ≤ y2 := by omega
      have := Nat.mul_le_mul hge hge; omega
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
  · exact bound12_of_unsat fun m hm => hm ⟨2 * m, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m * m, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
  · exact bound12_of_witness 1 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
  · exact bound12_of_witness 0 (by omega) (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, fun ⟨h1, _⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1⟩)

-- `not(ex(ex(...)))` where inner `ex` body has size 9 (s' = 8)
theorem s12_notExExEx :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12WrapEx (enumPrunedFormulas 3 8))))) = [] := by decide

private def s12_notExExEqs_1_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.var 2) (.add (.var 0) (.add (.var 0) (.mul (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.add (.var 0) (.mul (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.mul (.var 0) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.add (.var 1) (.add (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.mul (.var 0) (.mul (.var 0) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.var 2) (.mul (.var 2) (.mul (.var 0) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.var 2) (.add (.add (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.var 2) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))))))
  ]

theorem s12_notExExEqs_1_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 1)))) = s12_notExExEqs_1_list := by decide

theorem s12_notExExEqs_1_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 1))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExExEqs_1_eq] at h
  simp only [s12_notExExEqs_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine bound12_of_unsat fun m hm => hm ⟨m % 2, m / 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  · refine bound12_of_witness 3 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y2 with
    | 0 => simp at hy
    | 1 => simp at hy; exact no_sq_eq_two y1 (by omega)
    | y2' + 2 => have : (y2' + 2) * (y2' + 2 + y1 * y1) ≥ 4 := Nat.mul_le_mul (show 2 ≤ y2' + 2 by omega) (show 2 ≤ y2' + 2 + y1 * y1 by omega); omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : (y2 * y1) * (y2 * y1) = 2 := by
      have h1 : (y2 * y1) * (y2 * y1) = y2 * (y2 * (y1 * y1)) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
      omega
    exact no_sq_eq_two (y2 * y1) this
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : (y2 * y1) * (y2 * y1) = 2 := by
      have h1 : (y2 * y1) * (y2 * y1) = y2 * (y1 * (y2 * y1)) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
      omega
    exact no_sq_eq_two (y2 * y1) this
  · refine bound12_of_witness 1 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : y2 * (y1 + (y1 + y1)) = 3 * (y2 * y1) := by simp [Nat.mul_add]; omega
    omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : y2 * (y1 * (2 * 2)) = 4 * (y2 * y1) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : y2 * (2 * (y1 * 2)) = 4 * (y2 * y1) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : (y2 * y1) * (y2 * y1) = 2 := by
      have h1 : (y2 * y1) * (y2 * y1) = y1 * (y2 * (y2 * y1)) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
      omega
    exact no_sq_eq_two (y2 * y1) this
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : 2 * (y2 * (y1 * 2)) = 4 * (y2 * y1) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy; omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy; omega
  · refine bound12_of_unsat fun m hm => hm ⟨m % 2, m / 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  · refine bound12_of_witness 3 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y1, y2 with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp at hy
    | y1' + 2, _ => have : (y1' + 2) * (y1' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ y1' + 2 by omega) (show 2 ≤ y1' + 2 by omega); omega
    | _, y2' + 2 => have : (y2' + 2) * (y2' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ y2' + 2 by omega) (show 2 ≤ y2' + 2 by omega); omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : (y2 * y1) * (y2 * y1) = 2 := by
      have h1 : (y2 * y1) * (y2 * y1) = (y2 * y2) * (y1 * y1) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
      omega
    exact no_sq_eq_two (y2 * y1) this
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_two (y2 + y1) hy.symm
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy; omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    exact no_sq_eq_two (y2 * y1) hy.symm
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy; omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have : (y2 * 2) * (y1 * 2) = 4 * (y2 * y1) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega

private def s12_notExExEqs_2_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.var 0) (.mul (.var 1) (.succ (.var 2))))))))
  , (.not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.var 1) (.mul (.var 0) (.succ (.var 2))))))))
  , (.not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.succ (.var 2)) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.succ (.var 1)) (.mul (.succ (.var 2)) (.mul (.var 0) (.var 1)))))))
  ]

theorem s12_notExExEqs_2_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 2)))) = s12_notExExEqs_2_list := by decide

theorem s12_notExExEqs_2_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExExEqs_2_eq] at h
  simp only [s12_notExExEqs_2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    cases y2 with | zero => simp at hy | succ k =>
      cases y1 with | zero => simp at hy | succ j =>
        have : (k + 1) * ((j + 1) * (2 + 1)) ≥ 3 * (k + 1) := by
          have h1 : 3 ≤ (j + 1) * (2 + 1) := Nat.le_mul_of_pos_left (2 + 1) (by omega)
          have h2 := Nat.mul_le_mul_left (k + 1) h1
          omega
        omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    cases y2 with | zero => simp at hy | succ k =>
      cases y1 with | zero => simp at hy | succ j =>
        have : (j + 1) * ((k + 1) * (2 + 1)) ≥ 3 * (k + 1) := by
          have h1 := Nat.le_mul_of_pos_left ((k + 1) * (2 + 1)) (show 0 < j + 1 by omega)
          omega
        omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    cases y2 with | zero => simp at hy | succ k =>
      cases y1 with | zero => simp at hy | succ j =>
        have : (k + 1) * (j + 1) ≥ k + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    cases y1 with | zero => simp at hy | succ j =>
      cases y2 with | zero => simp at hy | succ k =>
        have : (k + 1) * (j + 1) ≥ j + 1 := Nat.le_mul_of_pos_left _ (by omega); omega

private def s12_notExExEqs_3_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.succ (.succ (.var 0))) (.mul (.var 0) (.add (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.add (.var 1) (.mul (.var 2) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 2) (.add (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.add (.var 1) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 0) (.add (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 1) (.add (.var 0) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 1) (.add (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.var 1))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.add (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.add (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.add (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.succ (.succ (.mul (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.succ (.mul (.var 1) (.succ (.var 1))))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.succ (.succ (.var 1))))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.add (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.succ (.var 1)) (.succ (.var 1)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 2) (.add (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 2) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))
  ]

theorem s12_notExExEqs_3_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 3)))) = s12_notExExEqs_3_list := by decide

theorem s12_notExExEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 3))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExExEqs_3_eq] at h
  simp only [s12_notExExEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine bound12_of_witness 4 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    cases y2 with | zero => simp at hy | succ k =>
      have : (k + 1) * (y1 + 4) ≥ 4 * (k + 1) := by
        have := Nat.mul_le_mul_left (k + 1) (show 4 ≤ y1 + 4 by omega); omega
      omega
  · exact bound12_of_unsat fun m hm => hm ⟨m * m, m * m, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · refine bound12_of_unsat fun m hm => hm ⟨m, (m + m * m) / 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]; have := nat_mul_succ_even m; omega
  · exact bound12_of_unsat fun m hm => hm ⟨m, m * m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_add]⟩
  · refine bound12_of_unsat fun m hm => hm ⟨(m + 2) * (m + 2) - m - 2, m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) ≥ m + 2 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_unsat fun m hm => hm ⟨(m + 2) * (m + 2) - (m + 2) - m, m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => hm ⟨(m + 2) * (m + 2) - (m + 2) - m, m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => hm ⟨(m * m - m) / 2, m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have hge : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
    have hev := nat_mul_succ_even m; omega
  · refine bound12_of_unsat fun m hm => hm ⟨(m + 2) * (m + 2) - 2 * m, m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => ?_
    cases m with
    | zero => exact hm ⟨0, 0, rfl⟩
    | succ k =>
      refine hm ⟨4 * k + 2, 2 * (k + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      have h4 : 4 * k + 2 + 1 + 1 = 4 * (k + 1) := by omega
      rw [h4, Nat.mul_comm (k + 1) (4 * (k + 1)), Nat.mul_assoc, Nat.mul_left_comm (k + 1) 2 (k + 1), ← Nat.mul_assoc 2 2, Nat.mul_assoc 4]
  · refine bound12_of_unsat fun m hm => hm ⟨(m + 2) * (m + 2) - (m + 2) - m, m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => hm ⟨(m * m - m) / 2, m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have hge : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
    have hev := nat_mul_succ_even m; omega
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have hsq : ∀ n : Nat, (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := fun n => by
      have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases this with h0 | h1 | h2 | h3
      · left; rw [Nat.mul_mod, h0]
      · right; rw [Nat.mul_mod, h1]
      · left; rw [Nat.mul_mod, h2]
      · right; rw [Nat.mul_mod, h3]
    rcases hsq y1 with hy1 | hy1 <;> rcases hsq y2 with hy2 | hy2 <;> omega
  · refine bound12_of_unsat fun m hm => hm ⟨(m + 2) * (m + 2) - 2 * m, m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * (m + 1) + 2 - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * (m + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * (m + 1 + 1) + 1 - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * (m + 1 + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_witness 1 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y1 with
    | 0 => simp at hy
    | 1 => simp at hy
    | y1' + 2 =>
      cases y2 with | zero => simp at hy | succ k =>
        have h4 : 4 ≤ (y1' + 2) * (y1' + 2) := Nat.mul_le_mul (show 2 ≤ y1' + 2 by omega) (show 2 ≤ y1' + 2 by omega)
        have := Nat.mul_le_mul_left (k + 1) h4; omega
  · refine bound12_of_witness 3 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y2 with
    | 0 => simp at hy
    | 1 => simp at hy; omega
    | k + 2 =>
      cases y1 with | zero => simp at hy | succ j =>
        have : (k + 2) * ((j + 1) * 3) ≥ 3 * (k + 2) := by
          have := Nat.mul_le_mul_left (k + 2) (show 3 ≤ (j + 1) * 3 by omega); omega
        omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * (m + 1 + 1 + 1) - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * (m + 1 + 1 + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_witness 1 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y1 with
    | 0 => simp at hy
    | 1 => simp at hy
    | y1' + 2 =>
      cases y2 with | zero => simp at hy | succ k =>
        have h4 : 4 ≤ (y1' + 2) * (y1' + 2) := Nat.mul_le_mul (show 2 ≤ y1' + 2 by omega) (show 2 ≤ y1' + 2 by omega)
        have h5 : (y1' + 2) * ((k + 1) * (y1' + 2)) = (k + 1) * ((y1' + 2) * (y1' + 2)) := by
          simp [Nat.mul_left_comm]
        have := Nat.mul_le_mul_left (k + 1) h4; omega
  · refine bound12_of_witness 3 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y2 with
    | 0 => simp at hy
    | 1 => simp at hy; omega
    | k + 2 =>
      cases y1 with | zero => simp at hy | succ j =>
        have : (j + 1) * ((k + 2) * 3) ≥ 3 * (k + 2) := by
          have := Nat.le_mul_of_pos_left ((k + 2) * 3) (show 0 < j + 1 by omega); omega
        omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * ((m + 1) + (m + 1)) - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * ((m + 1) + (m + 1)) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) + (m + 1) * (m + 1) - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]; omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * ((m + 1) * (m + 1)) - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * ((m + 1) * (m + 1)) ≥ m + 1 := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)); omega
  · refine bound12_of_witness 3 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y2 with
    | 0 => simp at hy
    | 1 => simp at hy; omega
    | k + 2 =>
      cases y1 with | zero => simp at hy | succ j =>
        have : (k + 2) * (j + 1) ≥ k + 2 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_unsat fun m hm => hm ⟨m, (m + 1) * (m + 1) - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * (m + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 2, (m + 2) * (m + 2) - m - (m + 2), ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => ?_
    cases m with
    | zero => exact hm ⟨0, 0, rfl⟩
    | succ k =>
      refine hm ⟨k + 1, k, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]; simp [Nat.mul_add, Nat.add_mul]; omega
  · refine bound12_of_witness 1 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y2 with
    | 0 => simp at hy
    | 1 => simp at hy
    | y2' + 2 =>
      cases y1 with | zero => simp at hy | succ j =>
        have h4 : 4 ≤ (y2' + 2) * (y2' + 2) := Nat.mul_le_mul (show 2 ≤ y2' + 2 by omega) (show 2 ≤ y2' + 2 by omega)
        have h5 : (y2' + 2) * ((y2' + 2) * (j + 1)) = (j + 1) * ((y2' + 2) * (y2' + 2)) := by
          simp [Nat.mul_left_comm, Nat.mul_comm]
        have := Nat.mul_le_mul_left (j + 1) h4; omega
  · refine bound12_of_witness 3 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    match y1 with
    | 0 => simp at hy
    | 1 => simp at hy; omega
    | j + 2 =>
      cases y2 with | zero => simp at hy | succ k =>
        have : (k + 1) * (j + 2) ≥ j + 2 := Nat.le_mul_of_pos_left _ (by omega); omega

private def s12_notExExEqs_4_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.var 2)))))))
  , (.not (.ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.succ (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.succ (.add (.var 0) (.var 2))) (.mul (.var 1) (.succ (.var 1)))))))
  ]

theorem s12_notExExEqs_4_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 4)))) = s12_notExExEqs_4_list := by decide

theorem s12_notExExEqs_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExExEqs_4_eq] at h
  simp only [s12_notExExEqs_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine bound12_of_witness 2 (by omega) fun ⟨y1, y2, hy⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have hmod : (y2 * y2 + 1) % 3 = 0 := by omega
    have : y2 % 3 = 0 ∨ y2 % 3 = 1 ∨ y2 % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · rw [Nat.add_mod, Nat.mul_mod, h0] at hmod; simp at hmod
    · rw [Nat.add_mod, Nat.mul_mod, h1] at hmod; simp at hmod
    · rw [Nat.add_mod, Nat.mul_mod, h2] at hmod; simp at hmod
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * (m + 1) - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * (m + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega
  · refine bound12_of_unsat fun m hm => hm ⟨m + 1, (m + 1) * (m + 1 + 1) - m - 1, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : (m + 1) * (m + 1 + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega); omega

private def s12_notExExNot_list : List (Formula 0) :=
  [ .not (.ex (.ex (.not (.ex (.eq (.var 1) (.mul (.var 3) (.add (.var 0) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 0) (.var 3)) (.add (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))))))
  ]

theorem s12_notExExNot_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 8))))) = s12_notExExNot_list := by decide

theorem s12_notExExNot_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 8)))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExExNot_eq] at h
  simp only [s12_notExExNot_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · constructor
    · intro m hm; by_cases hm0 : m = 0; · omega
      exfalso; apply hm.1; refine ⟨1, 0, fun ⟨y3, hy3⟩ => ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy3
      have : 0 < m * (y3 + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.succ_pos y3); omega
    · intro m hm; by_cases hm0 : m = 0; · omega
      exfalso; apply hm.1; refine ⟨1, 0, fun ⟨y3, hy3⟩ => ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy3
      have : 0 < m * (y3 + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.succ_pos y3); omega
  · refine bound12_of_witness 0 (by omega) fun ⟨y1, y2, hnot⟩ => ?_
    exact hnot ⟨y2 + y1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · refine bound12_of_witness 0 (by omega) fun ⟨y1, y2, hnot⟩ => ?_
    exact hnot ⟨y2 * y1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · refine bound12_of_witness 1 (by omega) fun ⟨y1, y2, hnot⟩ => ?_
    exact hnot ⟨y2 * y1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · refine bound12_of_witness 1 (by omega) fun ⟨y1, y2, hnot⟩ => ?_
    exact hnot ⟨y2 + y1, by simp [Formula.eval, Term.eval, extendEnv]⟩

theorem s12_notExExAnds_3 :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12AndsAt 2 8 3)))) = [] := by decide

private def s12_notExExAnds_4_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.eq (.var 1) (.succ (.var 0)))))))
  , (.not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 0) (.var 2)))))))
  ]

theorem s12_notExExAnds_4_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12AndsAt 2 8 4)))) = s12_notExExAnds_4_list := by decide

theorem s12_notExExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12WrapEx (s12AndsAt 2 8 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExExAnds_4_eq] at h
  simp only [s12_notExExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, m + 1, rfl, rfl⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, m + 1, rfl, by simp [Formula.eval, Term.eval, extendEnv]⟩

end RayoFOA
