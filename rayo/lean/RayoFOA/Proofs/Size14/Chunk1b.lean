import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 1b: `not(and)` (3 holdouts) and `and_3..4` (2 holdouts) — 5/5 proven, 0 `sorry`
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notAnds_3 : holdoutsPipelineSafe ds14_and .both 67 (s14WrapNot (s14AndsAt 0 12 3)) = [] := by decide +kernel
theorem s14_notAnds_4 : holdoutsPipelineSafe ds14_and .both 67 (s14WrapNot (s14AndsAt 0 12 4)) = [] := by decide +kernel
theorem s14_notAnds_6 : holdoutsPipelineSafe ds14_and .both 67 (s14WrapNot (s14AndsAt 0 12 6)) = [] := by decide +kernel
theorem s14_ands_3 : holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 3) = [] := by decide +kernel

theorem s14_not_ex_forall_eq (x : Nat) :
    ¬ Sat (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))) x := by
  intro ⟨y1, hall⟩
  exact hall ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩

private def s14_notAnds_5_list : List (Formula 0) :=
  [ .not (.and (.not (.eq (.zero) (.succ (.var 0)))) (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.and (.not (.eq (.var 0) (.succ (.var 0)))) (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  ]

theorem s14_notAnds_5_eq :
    holdoutsPipelineSafe ds14_and .both 67 (s14WrapNot (s14AndsAt 0 12 5)) = s14_notAnds_5_list := by
  decide +kernel

theorem s14_notAnds_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_and .both 67 (s14WrapNot (s14AndsAt 0 12 5))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_notAnds_5_eq] at h
  simp only [s14_notAnds_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound14_of_witness 0 (by omega) (fun ⟨_, h2⟩ => s14_not_ex_forall_eq 0 h2)
  · exact bound14_of_witness 0 (by omega) (fun ⟨_, h2⟩ => s14_not_ex_forall_eq 0 h2)
  · exact bound14_of_witness 0 (by omega) (fun ⟨_, h2⟩ => s14_not_ex_forall_eq 0 h2)

private def s14_ands_4_list : List (Formula 0) :=
  [ .and (.not (.eq (.zero) (.var 0))) (.not (.ex (.eq (.succ (.succ (.var 0))) (.add (.var 1) (.var 1)))))
  , .and (.not (.eq (.zero) (.var 0))) (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 0) (.var 0)))))))
  ]

theorem s14_ands_4_eq :
    holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 4) = s14_ands_4_list := by
  decide +kernel

theorem s14_ands_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 4)) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_ands_4_eq] at h
  simp only [s14_ands_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine bound14_of_unsat fun x ⟨hx, hno⟩ => ?_
    simp only [Formula.eval, Term.eval] at hx
    exact hno ⟨x + x - 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · refine bound14_of_unsat fun x ⟨_, hall⟩ => ?_
    apply hall
    refine ⟨2, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    match y2 with
    | 0 => simp at hy2
    | 1 => simp at hy2
    | k + 2 =>
      have : 2 * 2 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
      omega

end RayoFOA
