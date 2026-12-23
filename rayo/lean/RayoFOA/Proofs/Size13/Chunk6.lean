import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 6: `ex(not(...))`

- `exNot_eq` (15,738 formulas across `sa = 1..5`): 0 holdouts (`decide`).
- `exNot_ex` (51 holdouts) and `exNot_and` (3 holdouts): stubbed with `sorry`
  for incremental discharge.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_exNot_eq_1 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 1))) = [] := by decide +kernel
theorem s13_exNot_eq_2 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 2))) = [] := by decide +kernel
theorem s13_exNot_eq_3 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 3))) = [] := by decide +kernel
theorem s13_exNot_eq_4 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 4))) = [] := by decide +kernel
theorem s13_exNot_eq_5 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 5))) = [] := by decide +kernel

theorem s13_exNot_ex_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapNot (s13WrapEx (enumPrunedFormulas 2 10))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

private theorem s13_exNot_and_3 :
    holdouts13 (s13WrapEx (s13WrapNot (s13AndsAt 1 10 3))) = [] := by decide +kernel
private theorem s13_exNot_and_4 :
    holdouts13 (s13WrapEx (s13WrapNot (s13AndsAt 1 10 4))) = [] := by decide +kernel

private def s13_exNot_and_5_list : List (Formula 0) :=
  [ .ex (.not (.and (.not (.eq .zero (.succ (.var 1)))) (.ex (.not (.eq (.var 0) (.var 1))))))
  , .ex (.not (.and (.not (.eq (.var 1) (.succ (.var 1)))) (.ex (.not (.eq (.var 0) (.var 1))))))
  , .ex (.not (.and (.ex (.not (.eq (.var 0) (.var 1)))) (.ex (.not (.eq (.var 0) (.var 2))))))
  ]

private theorem s13_exNot_and_5_eq :
    holdouts13 (s13WrapEx (s13WrapNot (s13AndsAt 1 10 5))) = s13_exNot_and_5_list := by decide +kernel

theorem s13_exNot_and_bound (sa : Nat) (hsa : sa < 10 / 2 + 1) (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapNot (s13AndsAt 1 10 sa)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  match sa with
  | 0 =>
    have h0 : s13AndsAt 1 10 0 = [] := rfl
    simp [h0, s13WrapNot, s13WrapEx, holdouts13, holdoutsPipelineSafe] at h
  | 1 =>
    have h0 : s13AndsAt 1 10 1 = [] := rfl
    simp [h0, s13WrapNot, s13WrapEx, holdouts13, holdoutsPipelineSafe] at h
  | 2 =>
    have h0 : s13AndsAt 1 10 2 = [] := rfl
    simp [h0, s13WrapNot, s13WrapEx, holdouts13, holdoutsPipelineSafe] at h
  | 3 => rw [s13_exNot_and_3] at h; cases h
  | 4 => rw [s13_exNot_and_4] at h; cases h
  | 5 =>
    rw [s13_exNot_and_5_eq] at h
    simp only [s13_exNot_and_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact bound13_of_unsat fun m ⟨y, hno⟩ =>
        hno ⟨by simp [Formula.eval, Term.eval, extendEnv], ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
    · exact bound13_of_unsat fun m ⟨y, hno⟩ =>
        hno ⟨by simp [Formula.eval, Term.eval, extendEnv], ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
    · exact bound13_of_unsat fun m ⟨y, hno⟩ =>
        hno ⟨⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩, ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  | _ + 6 => omega

end RayoFOA
