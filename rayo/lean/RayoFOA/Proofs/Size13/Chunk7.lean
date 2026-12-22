import RayoFOA.Proofs.Size13.Common
import RayoFOA.Proofs.Size13.Chunk7a

/-!
# Size 13 Chunk 7: `ex(ex(eq))` and `ex(ex(and))`

All 16 holdouts across `exExEqs_1..5` and `exExAnds_3..5` are discharged
cleanly (divisibility `v ∣ 1` / `gcd(v, v + 1) = 1` and `omega` /
`Nat.mul_eq_zero`). 0 `sorry`.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem sq_ne_succ_mul_succ (v k : Nat) : v * v ≠ v * (k + 1) + 1 := by
  intro h
  cases v with
  | zero => simp at h
  | succ v' =>
    cases v' with
    | zero => simp at h
    | succ v'' =>
      have h1 : (v'' + 2) * (v'' + 2) % (v'' + 2) = 0 := Nat.mul_mod_right _ _
      rw [h, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at h1
      have hlt : 1 < v'' + 2 := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      omega

private theorem sq_ne_succ_mul_pos (v k : Nat) : v * v ≠ (v + 1) * (k + 1) := by
  intro h
  cases v with
  | zero => simp at h
  | succ v' =>
    have h1 : (v' + 1) * (v' + 1) % (v' + 2) = 1 := by
      have : (v' + 1) * (v' + 1) = (v' + 2) * v' + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h, Nat.mul_mod_right] at h1
    omega

theorem s13_exExEqs_2 : holdouts13 (s13WrapEx (s13WrapEx (s13EqsAt 2 10 2))) = [] := by decide +kernel

private def s13_exExEqs_3_list : List (Formula 0) :=
  [ .ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.var 0) (.succ (.add (.var 1) (.var 2)))))))
  , .ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.var 0) (.succ (.mul (.var 1) (.var 2)))))))
  , .ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 0)) (.succ (.add (.var 1) (.var 2))))))
  , .ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 0)) (.succ (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.eq (.mul (.var 2) (.var 2)) (.succ (.mul (.var 2) (.succ (.add (.var 0) (.var 1)))))))
  , .ex (.ex (.eq (.mul (.var 2) (.var 2)) (.succ (.mul (.var 2) (.succ (.mul (.var 0) (.var 1)))))))
  , .ex (.ex (.eq (.mul (.var 2) (.var 2)) (.mul (.succ (.var 2)) (.succ (.add (.var 0) (.var 1))))))
  , .ex (.ex (.eq (.mul (.var 2) (.var 2)) (.mul (.succ (.var 2)) (.succ (.mul (.var 0) (.var 1))))))
  ]

theorem s13_exExEqs_3_eq :
    holdouts13 (s13WrapEx (s13WrapEx (s13EqsAt 2 10 3))) = s13_exExEqs_3_list := by decide +kernel

theorem s13_exExEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapEx (s13EqsAt 2 10 3)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exExEqs_3_eq] at h
  simp only [s13_exExEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_succ y2 (y1 + m) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_succ y2 (y1 * m) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_pos y2 (y1 + m) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_pos y2 (y1 * m) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_succ m (y2 + y1) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_succ m (y2 * y1) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_pos m (y2 + y1) (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_pos m (y2 * y1) (by simpa [Formula.eval, Term.eval, extendEnv] using h)

theorem s13_exExEqs_4 : holdouts13 (s13WrapEx (s13WrapEx (s13EqsAt 2 10 4))) = [] := by decide +kernel
theorem s13_exExEqs_5 : holdouts13 (s13WrapEx (s13WrapEx (s13EqsAt 2 10 5))) = [] := by decide +kernel

theorem s13_exExAnds_3 : holdouts13 (s13WrapEx (s13WrapEx (s13AndsAt 2 10 3))) = [] := by decide +kernel

private def s13_exExAnds_4_list : List (Formula 0) :=
  [ .ex (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.eq .zero (.mul (.var 0) (.succ (.var 2))))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.var 2))) (.eq .zero (.mul (.var 0) (.succ (.var 1))))))
  , .ex (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.eq (.var 0) (.succ (.add (.var 1) (.var 2))))))
  , .ex (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.eq (.var 0) (.mul (.var 2) (.succ (.var 1))))))
  ]

theorem s13_exExAnds_4_eq :
    holdouts13 (s13WrapEx (s13WrapEx (s13AndsAt 2 10 4))) = s13_exExAnds_4_list := by decide +kernel

theorem s13_exExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapEx (s13AndsAt 2 10 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exExAnds_4_eq] at h
  simp only [s13_exExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      rw [h1] at h2; rcases Nat.mul_eq_zero.mp h2.symm with h | h <;> omega
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      rw [h1] at h2; rcases Nat.mul_eq_zero.mp h2.symm with h | h <;> omega
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      have : m * 1 ≤ m * (y1 + 1) := Nat.mul_le_mul_left m (by omega)
      omega

private def s13_exExAnds_5_list : List (Formula 0) :=
  [ .ex (.ex (.and (.eq .zero (.add (.var 0) (.var 1))) (.eq (.var 0) (.succ (.succ (.var 2))))))
  , .ex (.ex (.and (.eq .zero (.add (.var 0) (.var 2))) (.eq (.var 0) (.succ (.succ (.var 1))))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.succ (.var 1)))) (.eq (.var 2) (.add (.var 0) (.var 2)))))
  , .ex (.ex (.and (.eq (.var 0) (.succ (.succ (.var 2)))) (.eq (.var 1) (.add (.var 0) (.var 1)))))
  ]

theorem s13_exExAnds_5_eq :
    holdouts13 (s13WrapEx (s13WrapEx (s13AndsAt 2 10 5))) = s13_exExAnds_5_list := by decide +kernel

theorem s13_exExAnds_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapEx (s13AndsAt 2 10 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exExAnds_5_eq] at h
  simp only [s13_exExAnds_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

end RayoFOA
