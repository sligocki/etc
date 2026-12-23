import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 2: `not(ex(eq))` and `not(ex(and))`

All 31 holdouts across `notExEqs_1..5` (7) and `notExAnds_3..5` (24) are
discharged cleanly. 0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_notExEqs_1 : holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 1))) = [] := by decide +kernel
theorem s13_notExEqs_2 : holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 2))) = [] := by decide +kernel

private def s13_notExEqs_3_list : List (Formula 0) :=
  [ .not (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.succ (.var 0)) (.add (.var 1) (.var 1))))))
  ]

theorem s13_notExEqs_3_eq :
    holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 3))) = s13_notExEqs_3_list := by decide +kernel

theorem s13_notExEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 3)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_notExEqs_3_eq] at h
  simp only [s13_notExEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact bound13_of_unsat fun m hno =>
    hno ⟨2 * m + 1, by
      simp only [Formula.eval, Term.eval, extendEnv]
      have h1 : (2 * m) * (2 * m) = 4 * (m * m) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
      have h2 : (2 * m + 1) * m = 2 * (m * m) + m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
      omega⟩

private def s13_notExEqs_4_list : List (Formula 0) :=
  [ .not (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.succ (.add (.var 1) (.add (.var 1) (.var 1))))))
  , .not (.ex (.eq (.mul (.var 0) (.succ (.var 1))) (.succ (.mul (.var 1) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.eq (.mul (.var 1) (.succ (.var 0))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 1))))))
  , .not (.ex (.eq (.mul (.var 1) (.succ (.var 0))) (.mul (.succ (.var 1)) (.add (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.succ (.var 0))) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 1)))))
  ]

theorem s13_notExEqs_4_eq :
    holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 4))) = s13_notExEqs_4_list := by decide +kernel

theorem s13_notExEqs_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_notExEqs_4_eq] at h
  simp only [s13_notExEqs_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno =>
      hno ⟨3, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨1, rfl⟩
      | succ m' =>
        refine hno ⟨m' * m' + m' + 1, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have hmul : (m' * m' + m' + 1) * (m' + 2) = (m' + 1) * ((m' + 1) * (m' + 1)) + 1 := by
          have h2 : m' * (m' * 2) = 2 * (m' * m') := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
          omega
        exact hmul
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, rfl⟩
      | succ m' =>
        refine hno ⟨m' * m' + 3 * m' + 1, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        congr 1
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, rfl⟩
      | succ m' =>
        refine hno ⟨2 * m' + 3, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h2 : m' * (2 * m') = 2 * (m' * m') := Nat.mul_left_comm m' 2 m'
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, rfl⟩
      | succ m' =>
        refine hno ⟨m' * m' + 3 * m' + 1, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h3 : m' * (3 * m') = 3 * (m' * m') := Nat.mul_left_comm m' 3 m'
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega

private def s13_notExEqs_5_list : List (Formula 0) :=
  [ .not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 1))) (.mul (.var 1) (.mul (.var 1) (.var 1)))))
  ]

theorem s13_notExEqs_5_eq :
    holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 5))) = s13_notExEqs_5_list := by decide +kernel

theorem s13_notExEqs_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13EqsAt 1 10 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_notExEqs_5_eq] at h
  simp only [s13_notExEqs_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact bound13_of_unsat fun m hno => by
    cases m with
    | zero => exact hno ⟨0, rfl⟩
    | succ m' =>
      refine hno ⟨m' * (m' + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]

theorem s13_notExAnds_3 : holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 3))) = [] := by decide +kernel

private def s13_notExAnds_4_list : List (Formula 0) :=
  [ .not (.ex (.and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2))))))
  , .not (.ex (.and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.ex (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq .zero (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.succ (.var 0)))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  ]

theorem s13_notExAnds_4_eq :
    holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 4))) = s13_notExAnds_4_list := by decide +kernel

theorem s13_notExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_notExAnds_4_eq] at h
  simp only [s13_notExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno => hno ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv], ⟨1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m hno => hno ⟨m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by
      simp only [Formula.eval, Term.eval, extendEnv]
      have : (m + 2) * 2 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul_left _ (by omega)
      omega⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      cases y with
      | zero => exact h1 rfl
      | succ y' => exact h2 ⟨y', rfl⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m hno => hno ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv], ⟨m, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m hno => hno ⟨2 * (m + 1), by simp only [Formula.eval, Term.eval, extendEnv]; omega, ⟨m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_unsat fun m hno => hno ⟨(m + 2) * (m + 2), by
      simp only [Formula.eval, Term.eval, extendEnv]
      have : (m + 2) * 2 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul_left _ (by omega)
      omega, ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m hno => hno ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv], ⟨1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 1 (by omega) fun ⟨y, h1, y2, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      have := Nat.eq_one_of_mul_eq_one_left h2.symm; omega

private def s13_notExAnds_5_list : List (Formula 0) :=
  [ .not (.ex (.and (.eq .zero (.mul (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.eq (.var 0) (.mul (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 0))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 0))) (.ex (.not (.eq (.var 0) (.var 1))))))
  , .not (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 0))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.eq (.var 1) (.mul (.var 0) (.var 0))) (.ex (.not (.eq (.var 0) (.var 1))))))
  , .not (.ex (.and (.eq (.var 1) (.add (.var 0) (.var 1))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.eq (.succ (.var 0)) (.succ (.var 1))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.succ .zero))) (.not (.eq (.var 1) (.succ (.var 0))))))
  , .not (.ex (.and (.not (.eq (.var 0) (.succ (.var 1)))) (.ex (.eq (.var 1) (.succ (.var 0))))))
  ]

theorem s13_notExAnds_5_eq :
    holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 5))) = s13_notExAnds_5_list := by decide +kernel

theorem s13_notExAnds_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_notExAnds_5_eq] at h
  simp only [s13_notExAnds_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_witness 1 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 1 (by omega) fun ⟨y, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      rcases Nat.mul_eq_zero.mp h1.symm with h0 | h0 <;> omega
  · exact bound13_of_witness 2 (by omega) fun ⟨y, h1, _⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1
      match y with
      | 0 | 1 => simp at h1
      | y' + 2 =>
        have : 2 * 2 ≤ (y' + 2) * (y' + 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, y2, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m hno => hno ⟨m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m hno => hno ⟨m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩

end RayoFOA
