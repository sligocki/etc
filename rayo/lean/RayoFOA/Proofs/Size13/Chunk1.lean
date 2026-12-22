import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 1: `eq`, `not(eq)`, `not(and)`, `and`

17 of 18 sub-slices have 0 holdouts; the single holdout in `ands_4` has
witness `x = 1` (`0 ≠ 1 ∧ ∀y1. ∃y2. y2 ≠ y1`). 0 `sorry`.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_eqs_1 : holdouts13 (s13EqsAt 0 12 1) = [] := by decide +kernel
theorem s13_eqs_2 : holdouts13 (s13EqsAt 0 12 2) = [] := by decide +kernel
theorem s13_eqs_3 : holdouts13 (s13EqsAt 0 12 3) = [] := by decide +kernel
theorem s13_eqs_4 : holdouts13 (s13EqsAt 0 12 4) = [] := by decide +kernel
theorem s13_eqs_5 : holdouts13 (s13EqsAt 0 12 5) = [] := by decide +kernel
theorem s13_eqs_6 : holdouts13 (s13EqsAt 0 12 6) = [] := by decide +kernel

theorem s13_notEqs_1 : holdouts13 (s13WrapNot (s13EqsAt 0 11 1)) = [] := by decide +kernel
theorem s13_notEqs_2 : holdouts13 (s13WrapNot (s13EqsAt 0 11 2)) = [] := by decide +kernel
theorem s13_notEqs_3 : holdouts13 (s13WrapNot (s13EqsAt 0 11 3)) = [] := by decide +kernel
theorem s13_notEqs_4 : holdouts13 (s13WrapNot (s13EqsAt 0 11 4)) = [] := by decide +kernel
theorem s13_notEqs_5 : holdouts13 (s13WrapNot (s13EqsAt 0 11 5)) = [] := by decide +kernel

theorem s13_notAnds_3 : holdouts13 (s13WrapNot (s13AndsAt 0 11 3)) = [] := by decide +kernel
theorem s13_notAnds_4 : holdouts13 (s13WrapNot (s13AndsAt 0 11 4)) = [] := by decide +kernel
theorem s13_notAnds_5 : holdouts13 (s13WrapNot (s13AndsAt 0 11 5)) = [] := by decide +kernel

theorem s13_ands_3 : holdouts13 (s13AndsAt 0 12 3) = [] := by decide +kernel

private def s13_ands_4_list : List (Formula 0) :=
  [ .and (.not (.eq .zero (.var 0)))
         (.not (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  ]

theorem s13_ands_4_eq : holdouts13 (s13AndsAt 0 12 4) = s13_ands_4_list := by decide +kernel

theorem s13_ands_4_bound (φ : Formula 0) (h : φ ∈ holdouts13 (s13AndsAt 0 12 4)) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_ands_4_eq] at h
  simp only [s13_ands_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine bound13_of_witness 1 (by omega) ?_
  refine ⟨by simp [Formula.eval, Term.eval], ?_⟩
  intro ⟨y1, hno⟩
  exact hno ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩

theorem s13_ands_5 : holdouts13 (s13AndsAt 0 12 5) = [] := by decide +kernel
theorem s13_ands_6 : holdouts13 (s13AndsAt 0 12 6) = [] := by decide +kernel

end RayoFOA
