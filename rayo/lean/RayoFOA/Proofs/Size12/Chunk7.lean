import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 7: `ex(and sa=3..5)`

All 10 holdouts are immediate `omega` / `Nat.mul_eq_zero` contradictions.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s12_exAnds_3 : holdouts12 (s12WrapEx (s12AndsAt 1 10 3)) = [] := by decide

private def s12_exAnds_4_list : List (Formula 0) :=
  [ .ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq .zero (.add (.var 0) (.var 1)))))
  , .ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1)))))
  , .ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1)))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.var 1) (.succ (.succ (.succ (.var 0))))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.succ (.var 0)) (.succ (.succ (.var 1)))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.succ (.var 0)) (.add (.var 1) (.var 1))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2)))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq .zero (.mul (.var 0) (.succ (.var 1)))))
  ]

theorem s12_exAnds_4_eq :
    holdouts12 (s12WrapEx (s12AndsAt 1 10 4)) = s12_exAnds_4_list := by decide

theorem s12_exAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapEx (s12AndsAt 1 10 4))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_exAnds_4_eq] at h
  simp only [s12_exAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine bound12_of_unsat fun m ⟨y1, h1, y2, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, y2, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, y2, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, y2, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have h0 := Nat.mul_eq_zero.mp h2.symm; omega

private def s12_exAnds_5_list : List (Formula 0) :=
  [ .ex (.and (.eq (.var 1) (.succ (.succ (.var 0)))) (.eq (.succ (.var 0)) (.succ (.var 1))))
  , .ex (.and (.eq (.var 1) (.add (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.var 0)))))
  ]

theorem s12_exAnds_5_eq :
    holdouts12 (s12WrapEx (s12AndsAt 1 10 5)) = s12_exAnds_5_list := by decide

theorem s12_exAnds_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts12 (s12WrapEx (s12AndsAt 1 10 5))) :
    (∀ m, UniqueSol φ m → m ≤ 12) ∧ (∀ m, MinSol φ m → m ≤ 14) := by
  rw [s12_exAnds_5_eq] at h
  simp only [s12_exAnds_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine bound12_of_unsat fun m ⟨y1, h1, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound12_of_unsat fun m ⟨y1, h1, y2, h2⟩ => ?_; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

end RayoFOA
