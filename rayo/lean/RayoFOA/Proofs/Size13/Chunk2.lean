import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 2: `not(ex(eq))` and `not(ex(and))`

- `notExEqs_1..5`: all 7 holdouts proven UNSAT (0 `sorry`).
- `notExAnds_3`: 0 holdouts (`decide`).
- `notExAnds_4..5`: 24 holdouts (stubbed with `sorry` for incremental discharge).
-/

namespace RayoFOA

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

theorem s13_notExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExAnds_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13AndsAt 1 10 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

end RayoFOA
