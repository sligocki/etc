import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 1: `eq`, `not(eq)`, `not(and)`, `and`

Proves all holdouts in these 16 sub-slices (only 2 holdouts total, both trivial `omega`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_eqs_1 : holdoutsSafe12 (s12EqsAt 0 11 1) = [] := by decide
theorem s12_eqs_2 : holdoutsSafe12 (s12EqsAt 0 11 2) = [] := by decide
theorem s12_eqs_3 : holdoutsSafe12 (s12EqsAt 0 11 3) = [] := by decide
theorem s12_eqs_4 : holdoutsSafe12 (s12EqsAt 0 11 4) = [] := by decide
theorem s12_eqs_5 : holdoutsSafe12 (s12EqsAt 0 11 5) = [] := by decide

theorem s12_notEqs_1 : holdoutsSafe12 (s12WrapNot (s12EqsAt 0 10 1)) = [] := by decide
theorem s12_notEqs_2 : holdoutsSafe12 (s12WrapNot (s12EqsAt 0 10 2)) = [] := by decide
theorem s12_notEqs_3 : holdoutsSafe12 (s12WrapNot (s12EqsAt 0 10 3)) = [] := by decide
theorem s12_notEqs_4 : holdoutsSafe12 (s12WrapNot (s12EqsAt 0 10 4)) = [] := by decide
theorem s12_notEqs_5 : holdoutsSafe12 (s12WrapNot (s12EqsAt 0 10 5)) = [] := by decide

theorem s12_notAnds_3 : holdoutsSafe12 (s12WrapNot (s12AndsAt 0 10 3)) = [] := by decide
theorem s12_notAnds_4 : holdoutsSafe12 (s12WrapNot (s12AndsAt 0 10 4)) = [] := by decide
theorem s12_notAnds_5 : holdoutsSafe12 (s12WrapNot (s12AndsAt 0 10 5)) = [] := by decide

theorem s12_ands_3 : holdoutsSafe12 (s12AndsAt 0 11 3) = [] := by decide
theorem s12_ands_4 : holdoutsSafe12 (s12AndsAt 0 11 4) = [] := by decide

private def s12_ands_5_list : List (Formula 0) :=
  [ .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq .zero (.add (.var 0) (.var 1))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1))))
  ]

theorem s12_ands_5_eq : holdoutsSafe12 (s12AndsAt 0 11 5) = s12_ands_5_list := by decide

theorem s12_ands_5_bound (φ : Formula 0) (h : φ ∈ holdoutsSafe12 (s12AndsAt 0 11 5))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_ands_5_eq] at h
  simp only [s12_ands_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rcases hm.1 with ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hy2; omega
  · rcases hm.1 with ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hy2; omega

end RayoFOA
