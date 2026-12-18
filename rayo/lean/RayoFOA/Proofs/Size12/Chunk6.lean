import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 6: `ex(ex(eq))`, `ex(ex(not))`, `ex(ex(ex))`, `ex(ex(and))`

Only 1 holdout across all 8 sub-slices (`x = S y2 ∧ y2 = y1 + x`, trivial `omega`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_exExEqs_1 : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 1))) = [] := by decide
theorem s12_exExEqs_2 : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 2))) = [] := by decide
theorem s12_exExEqs_3 : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 3))) = [] := by decide
theorem s12_exExEqs_4 : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12EqsAt 2 9 4))) = [] := by decide

theorem s12_exExNot : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 9)))) = [] := by decide
theorem s12_exExEx : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12WrapEx (enumPrunedFormulas 3 9)))) = [] := by decide
theorem s12_exExAnds_3 : holdoutsSafe12 (s12WrapEx (s12WrapEx (s12AndsAt 2 9 3))) = [] := by decide

private def s12_exExAnds_4_list : List (Formula 0) :=
  [ .ex (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.eq (.var 0) (.add (.var 1) (.var 2))))) ]

theorem s12_exExAnds_4_eq :
    holdoutsSafe12 (s12WrapEx (s12WrapEx (s12AndsAt 2 9 4))) = s12_exExAnds_4_list := by decide

theorem s12_exExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapEx (s12WrapEx (s12AndsAt 2 9 4))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_exExAnds_4_eq] at h
  simp only [s12_exExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  rcases hm.1 with ⟨y1, y2, h1, h2⟩
  simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

end RayoFOA
