import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 1: `eq`, `not(eq)`, `not(and)`, `and`

All 6 holdouts across these 16 sub-slices are immediately UNSAT (`omega` / `Nat.mul_eq_zero`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_eqs_1 : holdouts12 (s12EqsAt 0 11 1) = [] := by decide
theorem s12_eqs_2 : holdouts12 (s12EqsAt 0 11 2) = [] := by decide
theorem s12_eqs_3 : holdouts12 (s12EqsAt 0 11 3) = [] := by decide
theorem s12_eqs_4 : holdouts12 (s12EqsAt 0 11 4) = [] := by decide
theorem s12_eqs_5 : holdouts12 (s12EqsAt 0 11 5) = [] := by decide

theorem s12_notEqs_1 : holdouts12 (s12WrapNot (s12EqsAt 0 10 1)) = [] := by decide
theorem s12_notEqs_2 : holdouts12 (s12WrapNot (s12EqsAt 0 10 2)) = [] := by decide
theorem s12_notEqs_3 : holdouts12 (s12WrapNot (s12EqsAt 0 10 3)) = [] := by decide
theorem s12_notEqs_4 : holdouts12 (s12WrapNot (s12EqsAt 0 10 4)) = [] := by decide
theorem s12_notEqs_5 : holdouts12 (s12WrapNot (s12EqsAt 0 10 5)) = [] := by decide

theorem s12_notAnds_3 : holdouts12 (s12WrapNot (s12AndsAt 0 10 3)) = [] := by decide
theorem s12_notAnds_4 : holdouts12 (s12WrapNot (s12AndsAt 0 10 4)) = [] := by decide
theorem s12_notAnds_5 : holdouts12 (s12WrapNot (s12AndsAt 0 10 5)) = [] := by decide

theorem s12_ands_3 : holdouts12 (s12AndsAt 0 11 3) = [] := by decide

private def s12_ands_4_list : List (Formula 0) :=
  [ .and (.not (.eq .zero (.var 0))) (.ex (.eq .zero (.mul (.var 1) (.succ (.var 0)))))
  , .and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 0) (.succ (.mul (.var 0) (.var 1)))))
  , .and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 0) (.mul (.var 1) (.succ (.var 0)))))
  , .and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 1) (.mul (.var 0) (.succ (.var 1)))))
  ]

theorem s12_ands_4_eq : holdouts12 (s12AndsAt 0 11 4) = s12_ands_4_list := by decide

theorem s12_ands_4_bound (φ : Formula 0) (h : φ ∈ holdouts12 (s12AndsAt 0 11 4)) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_ands_4_eq] at h
  simp only [s12_ands_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine bound12_of_unsat fun m ⟨h0, y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h0 hy1
    have := Nat.mul_eq_zero.mp hy1.symm; omega
  · refine bound12_of_unsat fun m ⟨h0, y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h0 hy1
    cases m with
    | zero => exact h0 rfl
    | succ m' =>
      have : y1 ≤ y1 * (m' + 1) := Nat.le_mul_of_pos_right y1 (Nat.succ_pos m')
      omega
  · refine bound12_of_unsat fun m ⟨h0, y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h0 hy1
    cases m with
    | zero => exact h0 rfl
    | succ m' =>
      have : y1 + 1 ≤ (m' + 1) * (y1 + 1) := Nat.le_mul_of_pos_left (y1 + 1) (Nat.succ_pos m')
      omega
  · refine bound12_of_unsat fun m ⟨h0, y1, hy1⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h0 hy1
    cases y1 with
    | zero => simp at hy1; exact h0 hy1.symm
    | succ y1' =>
      have : m + 1 ≤ (y1' + 1) * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (Nat.succ_pos y1')
      omega

private def s12_ands_5_list : List (Formula 0) :=
  [ .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq .zero (.add (.var 0) (.var 1))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1))))
  ]

theorem s12_ands_5_eq : holdouts12 (s12AndsAt 0 11 5) = s12_ands_5_list := by decide

theorem s12_ands_5_bound (φ : Formula 0) (h : φ ∈ holdouts12 (s12AndsAt 0 11 5)) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_ands_5_eq] at h
  simp only [s12_ands_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine bound12_of_unsat fun m ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hy2; omega
  · refine bound12_of_unsat fun m ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hy2; omega

end RayoFOA
