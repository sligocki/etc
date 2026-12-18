import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 2: `not(ex(eq sa=1..4))` and `not(ex(and sa=3..4))`

All 7 holdouts are UNSAT (`y1 = m + 2` or `y1 = m * (m + 1) / 2`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_notExEqs_1 : holdouts12 (s12WrapNot (s12WrapEx (s12EqsAt 1 9 1))) = [] := by decide
theorem s12_notExEqs_2 : holdouts12 (s12WrapNot (s12WrapEx (s12EqsAt 1 9 2))) = [] := by decide

private def s12_notExEqs_3_list : List (Formula 0) :=
  [ .not (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.succ (.var 0)) (.succ (.var 1)))))) ]

theorem s12_notExEqs_3_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12EqsAt 1 9 3))) = s12_notExEqs_3_list := by decide

theorem s12_notExEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12EqsAt 1 9 3)))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExEqs_3_eq] at h
  simp only [s12_notExEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound12_of_unsat fun m hm => hm ⟨m + 2, ?_⟩
  simp only [Formula.eval, Term.eval, extendEnv]
  have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
  have h2 : (m + 2 + 1) * (m + 1) + 1 = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
  omega

private theorem mul_succ_even (m : Nat) : 2 ∣ m * (m + 1) := by
  have : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases this with h0 | h1
  · refine ⟨(m / 2) * (m + 1), ?_⟩
    have hm : 2 * (m / 2) = m := by omega
    rw [← Nat.mul_assoc, hm]
  · refine ⟨m * ((m + 1) / 2), ?_⟩
    have hm : 2 * ((m + 1) / 2) = m + 1 := by omega
    rw [Nat.mul_left_comm, hm]

private def s12_notExEqs_4_list : List (Formula 0) :=
  [ .not (.ex (.eq (.succ (.add (.var 0) (.var 0))) (.succ (.mul (.var 1) (.succ (.var 1))))))
  , .not (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.succ (.var 1)) (.succ (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.succ (.var 1))) (.mul (.var 0) (.succ (.succ .zero)))))
  ]

theorem s12_notExEqs_4_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12EqsAt 1 9 4))) = s12_notExEqs_4_list := by decide

theorem s12_notExEqs_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12EqsAt 1 9 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExEqs_4_eq] at h
  simp only [s12_notExEqs_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine bound12_of_unsat fun m hm => ?_
    obtain ⟨k, hk⟩ := mul_succ_even m
    exact hm ⟨k, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · refine bound12_of_unsat fun m hm => hm ⟨m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have h1 : (m + 2) * m + 1 = m * m + 2 * m + 1 := by simp [Nat.add_mul]
    have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  · refine bound12_of_unsat fun m hm => ?_
    obtain ⟨k, hk⟩ := mul_succ_even m
    exact hm ⟨k, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

theorem s12_notExAnds_3 : holdouts12 (s12WrapNot (s12WrapEx (s12AndsAt 1 9 3))) = [] := by decide

private def s12_notExAnds_4_list : List (Formula 0) :=
  [ .not (.ex (.and (.not (.eq .zero (.var 0))) (.not (.eq (.var 0) (.succ (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.succ .zero)))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.succ (.var 1))))))
  ]

theorem s12_notExAnds_4_eq :
    holdouts12 (s12WrapNot (s12WrapEx (s12AndsAt 1 9 4))) = s12_notExAnds_4_list := by decide

theorem s12_notExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapNot (s12WrapEx (s12AndsAt 1 9 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_notExAnds_4_eq] at h
  simp only [s12_notExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound12_of_unsat fun m hm => hm ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv]⟩

end RayoFOA
