import RayoFOA.Proofs.Size14.Chunk1b

/-!
# Size 14 Chunk 1c: `and_5..6` (18 holdouts) — 18/18 proven, 0 `sorry`
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def s14_ands_5_list : List (Formula 0) :=
  [ .and (.not (.eq (.zero) (.succ (.var 0)))) (.not (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .and (.not (.eq (.var 0) (.succ (.zero)))) (.not (.ex (.not (.eq (.var 0) (.mul (.var 0) (.var 1))))))
  , .and (.not (.eq (.var 0) (.succ (.zero)))) (.not (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .and (.not (.eq (.var 0) (.succ (.var 0)))) (.not (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 1)))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1)))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.eq (.succ (.var 1)) (.succ (.succ (.var 0))))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.not (.eq (.zero) (.mul (.var 0) (.var 1))))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.not (.eq (.var 0) (.add (.var 0) (.var 1))))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.var 1))))))
  , .and (.ex (.eq (.var 1) (.succ (.var 0)))) (.not (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .and (.ex (.not (.eq (.var 0) (.var 1)))) (.not (.ex (.not (.ex (.not (.eq (.var 0) (.var 1)))))))
  ]

theorem s14_ands_5_eq :
    holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 5) = s14_ands_5_list := by
  decide +kernel

theorem s14_ands_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 5)) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_ands_5_eq] at h
  simp only [s14_ands_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_witness 0 (by omega) ⟨by simp [Formula.eval, Term.eval], s14_not_ex_forall_eq 0⟩
  · refine bound14_of_unsat fun x ⟨hx, hall⟩ => ?_
    apply hall; refine ⟨1, fun h => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hx h; omega
  · exact bound14_of_witness 0 (by omega) ⟨by simp [Formula.eval, Term.eval], s14_not_ex_forall_eq 0⟩
  · exact bound14_of_witness 0 (by omega) ⟨by simp [Formula.eval, Term.eval], s14_not_ex_forall_eq 0⟩
  · refine bound14_of_unsat fun x ⟨⟨y, hy⟩, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    exact hno ⟨x + x - 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · refine bound14_of_unsat fun x ⟨⟨y, hy⟩, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have hpos : 0 < x * x := Nat.mul_pos (by omega) (by omega)
    exact hno ⟨x * x - 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · refine bound14_of_unsat fun x ⟨⟨y, hy⟩, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    exact hno ⟨y, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · refine bound14_of_unsat fun x ⟨⟨y, hy⟩, hall⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    apply hall; refine ⟨1, fun h => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h; omega
  · refine bound14_of_unsat fun x ⟨⟨y, hy⟩, hall⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    apply hall; refine ⟨0, fun h => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h; omega
  · refine bound14_of_unsat fun x ⟨⟨y, hy⟩, hall⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    apply hall; refine ⟨0, fun h => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at h; omega
  · exact bound14_of_witness 1 (by omega) ⟨⟨0, rfl⟩, s14_not_ex_forall_eq 1⟩
  · exact bound14_of_witness 0 (by omega) ⟨⟨1, by simp [Formula.eval, Term.eval, extendEnv]⟩, s14_not_ex_forall_eq 0⟩

private def s14_ands_6_list : List (Formula 0) :=
  [ .and (.not (.eq (.var 0) (.mul (.var 0) (.var 0)))) (.not (.ex (.eq (.var 1) (.succ (.succ (.var 0))))))
  , .and (.not (.ex (.eq (.var 1) (.succ (.var 0))))) (.ex (.not (.eq (.zero) (.mul (.var 0) (.var 1)))))
  , .and (.not (.ex (.eq (.var 1) (.succ (.var 0))))) (.ex (.not (.eq (.var 0) (.add (.var 0) (.var 1)))))
  , .and (.not (.ex (.eq (.var 1) (.succ (.var 0))))) (.ex (.not (.eq (.var 1) (.mul (.var 0) (.var 1)))))
  , .and (.ex (.eq (.var 1) (.add (.var 0) (.var 0)))) (.ex (.eq (.var 1) (.succ (.add (.var 0) (.var 0)))))
  , .and (.ex (.eq (.var 1) (.add (.var 0) (.var 0)))) (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.var 0))))
  ]

theorem s14_ands_6_eq :
    holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 6) = s14_ands_6_list := by
  decide +kernel

theorem s14_ands_6_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_and .both 67 (s14AndsAt 0 13 6)) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_ands_6_eq] at h
  simp only [s14_ands_6_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · refine bound14_of_unsat fun x ⟨hne, hno⟩ => ?_
    match x with
    | 0 => exact hne rfl
    | 1 => exact hne rfl
    | k + 2 => exact hno ⟨k, rfl⟩
  · refine bound14_of_unsat fun x ⟨hx0, ⟨y, hne⟩⟩ => ?_
    cases x with
    | zero => exact hne (by simp [Formula.eval, Term.eval, extendEnv])
    | succ k => exact hx0 ⟨k, rfl⟩
  · refine bound14_of_unsat fun x ⟨hx0, ⟨y, hne⟩⟩ => ?_
    cases x with
    | zero => exact hne (by simp [Formula.eval, Term.eval, extendEnv])
    | succ k => exact hx0 ⟨k, rfl⟩
  · refine bound14_of_unsat fun x ⟨hx0, ⟨y, hne⟩⟩ => ?_
    cases x with
    | zero => exact hne (by simp [Formula.eval, Term.eval, extendEnv])
    | succ k => exact hx0 ⟨k, rfl⟩
  · refine bound14_of_unsat fun x ⟨⟨y1, h1⟩, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound14_of_unsat fun x ⟨⟨y1, h1⟩, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

end RayoFOA
