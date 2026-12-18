import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 5: `ex(not(eq))`, `ex(not(and))`, `ex(not(ex(...)))`

Sub-slices `ex(not(ex))` by its inner constructor (`eq`, `not`, `ex`, `and`)
to keep kernel `decide` fast and low-memory. 9 holdouts total.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_exNotEqs_1 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12EqsAt 1 9 1))) = [] := by decide
theorem s12_exNotEqs_2 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12EqsAt 1 9 2))) = [] := by decide
theorem s12_exNotEqs_3 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12EqsAt 1 9 3))) = [] := by decide
theorem s12_exNotEqs_4 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12EqsAt 1 9 4))) = [] := by decide

theorem s12_exNotAnds_3 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12AndsAt 1 9 3))) = [] := by decide
theorem s12_exNotAnds_4 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12AndsAt 1 9 4))) = [] := by decide

-- `ex(not(ex(...)))` where inner `ex` body has size 9 (s' = 8)
theorem s12_exNotExEqs_1 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12EqsAt 2 8 1)))) = [] := by decide
theorem s12_exNotExEqs_2 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12EqsAt 2 8 2)))) = [] := by decide
theorem s12_exNotExEqs_4 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12EqsAt 2 8 4)))) = [] := by decide

private def s12_exNotExEqs_3_list : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.succ (.var 2)))))))) ]

theorem s12_exNotExEqs_3_eq :
    holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12EqsAt 2 8 3)))) = s12_exNotExEqs_3_list := by decide

theorem s12_exNotExEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12EqsAt 2 8 3)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_exNotExEqs_3_eq] at h
  simp only [s12_exNotExEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  have h0 := hm.2 0 ⟨5, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
  omega

private def s12_exNotExNot_list : List (Formula 0) :=
  [ .ex (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))))))
  , .ex (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))))))
  ]

theorem s12_exNotExNot_eq :
    holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 8))))) = s12_exNotExNot_list := by decide

theorem s12_exNotExNot_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 8))))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_exNotExNot_eq] at h
  simp only [s12_exNotExNot_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨y1 + m + 1, fun ⟨y3, hy3⟩ => ?_⟩
    simp [Formula.eval, Term.eval, extendEnv] at hy3; omega
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨y1 * m + 1, fun ⟨y3, hy3⟩ => ?_⟩
    simp [Formula.eval, Term.eval, extendEnv] at hy3; omega

private def s12_exNotExEx_list : List (Formula 0) :=
  [ .ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 1)) (.succ (.add (.var 2) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 1)) (.succ (.mul (.var 2) (.var 3)))))))
  , .ex (.not (.ex (.ex (.not (.eq (.var 2) (.add (.var 3) (.mul (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))))))
  , .ex (.not (.ex (.ex (.not (.eq (.add (.var 2) (.var 3)) (.mul (.var 0) (.var 1)))))))
  ]

theorem s12_exNotExEx_eq :
    holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12WrapEx (enumPrunedFormulas 3 8))))) = s12_exNotExEx_list := by decide

theorem s12_exNotExEx_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12WrapEx (enumPrunedFormulas 3 8))))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_exNotExEx_eq] at h
  simp only [s12_exNotExEx_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨1, y1 + m + 1, ?_⟩
    simp [Formula.eval, Term.eval, extendEnv]
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨1, y1 * m + 1, ?_⟩
    simp [Formula.eval, Term.eval, extendEnv]
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨1, y1 + 1, ?_⟩
    simp [Formula.eval, Term.eval, extendEnv]; omega
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨1, y1 * m + 1, ?_⟩
    simp [Formula.eval, Term.eval, extendEnv]
  · rcases hm.1 with ⟨y1, hnot⟩
    exfalso; apply hnot; refine ⟨1, y1 + m + 1, ?_⟩
    simp [Formula.eval, Term.eval, extendEnv]

theorem s12_exNotExAnds_3 : holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12AndsAt 2 8 3)))) = [] := by decide

private def s12_exNotExAnds_4_list : List (Formula 0) :=
  [ .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.var 2)))))) ]

theorem s12_exNotExAnds_4_eq :
    holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12AndsAt 2 8 4)))) = s12_exNotExAnds_4_list := by decide

theorem s12_exNotExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapEx (s12WrapNot (s12WrapEx (s12AndsAt 2 8 4)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_exNotExAnds_4_eq] at h
  simp only [s12_exNotExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  rcases hm.1 with ⟨y1, hnot⟩
  exfalso; apply hnot; refine ⟨y1 + m + 1, ?_⟩
  simp [Formula.eval, Term.eval, extendEnv]; omega

end RayoFOA
