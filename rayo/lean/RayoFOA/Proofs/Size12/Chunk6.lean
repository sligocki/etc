import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 6: `ex(ex(eq))`, `ex(ex(not))`, `ex(ex(ex))`, `ex(ex(and))`

All 3 holdouts are immediate `omega` contradictions.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_exExEqs_1 : holdouts12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 1))) = [] := by decide
theorem s12_exExEqs_2 : holdouts12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 2))) = [] := by decide
theorem s12_exExEqs_3 : holdouts12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 3))) = [] := by decide
theorem s12_exExEqs_4 : holdouts12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 4))) = [] := by decide

theorem s12_exExNot : holdouts12 (s12WrapEx (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 9)))) = [] := by decide
theorem s12_exExEx : holdouts12 (s12WrapEx (s12WrapEx (s12WrapEx (enumPrunedFormulas 3 9)))) = [] := by decide
theorem s12_exExAnds_3 : holdouts12 (s12WrapEx (s12WrapEx (s12AndsAt 2 9 3))) = [] := by decide

private def s12_exExAnds_4_list : List (Formula 0) :=
  [ .ex (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.eq (.var 2) (.add (.var 0) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.eq (.var 1) (.add (.var 0) (.var 1)))))
  , .ex (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.eq (.var 0) (.add (.var 1) (.var 2)))))
  ]

theorem s12_exExAnds_4_eq :
    holdouts12 (s12WrapEx (s12WrapEx (s12AndsAt 2 9 4))) = s12_exExAnds_4_list := by decide

theorem s12_exExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapEx (s12WrapEx (s12AndsAt 2 9 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_exExAnds_4_eq] at h
  simp only [s12_exExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine bound12_of_unsat fun m ⟨y1, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

end RayoFOA
