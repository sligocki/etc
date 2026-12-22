import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 5: `ex(and)`

All 9 holdouts across `exAnds_3..5` are elementary UNSAT. 0 `sorry`.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_exAnds_3 : holdouts13 (s13WrapEx (s13AndsAt 1 11 3)) = [] := by decide +kernel

private def s13_exAnds_4_list : List (Formula 0) :=
  [ .ex (.and (.not (.eq .zero (.var 0))) (.and (.eq .zero (.var 1)) (.eq (.var 0) (.var 1))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 0)) (.eq .zero (.var 1))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 0)) (.eq (.var 0) (.var 1))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.and (.eq .zero (.var 1)) (.eq (.var 0) (.var 1))))
  ]

theorem s13_exAnds_4_eq : holdouts13 (s13WrapEx (s13AndsAt 1 11 4)) = s13_exAnds_4_list := by decide +kernel

theorem s13_exAnds_4_bound (φ : Formula 0) (h : φ ∈ holdouts13 (s13WrapEx (s13AndsAt 1 11 4))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exAnds_4_eq] at h
  simp only [s13_exAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      by_cases hlt : y < m
      · have : y * y < m * m := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      · by_cases hgt : m < y
        · have : m * m < y * y := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
          omega
        · exact h1 (by omega)
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega

private def s13_exAnds_5_list : List (Formula 0) :=
  [ .ex (.and (.eq (.var 0) (.mul (.var 0) (.var 1))) (.eq (.succ (.var 1)) (.mul (.var 0) (.var 0))))
  , .ex (.and (.eq (.var 1) (.mul (.var 0) (.var 1))) (.eq (.succ (.var 0)) (.mul (.var 1) (.var 1))))
  , .ex (.and (.ex (.eq (.var 1) (.succ (.var 0)))) (.eq .zero (.mul (.var 0) (.succ (.var 1)))))
  ]

theorem s13_exAnds_5_eq : holdouts13 (s13WrapEx (s13AndsAt 1 11 5)) = s13_exAnds_5_list := by decide +kernel

theorem s13_exAnds_5_bound (φ : Formula 0) (h : φ ∈ holdouts13 (s13WrapEx (s13AndsAt 1 11 5))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exAnds_5_eq] at h
  simp only [s13_exAnds_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      cases y with
      | zero => simp at h2
      | succ y' =>
        have hm : m = 1 := by
          match m with
          | 0 => simp at h1
          | 1 => rfl
          | m' + 2 =>
            have : (y' + 1) * 2 ≤ (y' + 1) * (m' + 2) := Nat.mul_le_mul_left _ (by omega)
            omega
        subst hm
        match y' with
        | 0 => simp at h2
        | 1 => simp at h2
        | y'' + 2 =>
          have : 3 * 3 ≤ (y'' + 2 + 1) * (y'' + 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      cases m with
      | zero => simp at h2
      | succ m' =>
        have hy : y = 1 := by
          match y with
          | 0 => simp at h1
          | 1 => rfl
          | y' + 2 =>
            have : 2 * (m' + 1) ≤ (y' + 2) * (m' + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
        subst hy
        match m' with
        | 0 => simp at h2
        | 1 => simp at h2
        | m'' + 2 =>
          have : 3 * 3 ≤ (m'' + 2 + 1) * (m'' + 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
  · exact bound13_of_unsat fun m ⟨y, ⟨y2, hy2⟩, h0⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy2 h0
      rw [hy2] at h0
      rcases Nat.mul_eq_zero.mp h0.symm with h1 | h2 <;> omega

end RayoFOA
