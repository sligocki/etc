import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Champions: `Rayo_FOA(14) ≥ 67` and `Mayo_FOA(14) ≥ 77` (0 `sorry`)

- `champ14Rayo`: `∃y1. S(x * S(S(y1))) = y1 * S(y1 * y1)`
  (`x * (y1 + 2) + 1 = y1³ + y1`, so `(y1 + 2) ∣ 11`, unique solution `y1 = 9, x = 67`).
- `champ14Mayo`: `∃y1. S(y1 * (y1 * y1)) = x * S(S(S(y1)))`
  (`y1³ + 1 = x * (y1 + 3)`, so `(y1 + 3) ∣ 26`, solutions `{(77, 10), (468, 23)}`, minimum `77`).
-/

namespace RayoFOA

def champ14Rayo : Formula 0 :=
  .ex (.eq (.succ (.mul (.var 1) (.succ (.succ (.var 0)))))
           (.mul (.var 0) (.succ (.mul (.var 0) (.var 0)))))

theorem champ14Rayo_size : champ14Rayo.size = 14 := rfl

theorem champ14Rayo_uniqueSol : UniqueSol champ14Rayo 67 := by
  refine ⟨⟨9, rfl⟩, ?_⟩
  intro m ⟨y, hy⟩
  simp only [Formula.eval, Term.eval, extendEnv] at hy
  have hy' : m * (y + 2) + 1 = y * (y * y + 1) := hy
  -- `x * (y + 2) + 1 = y * (y² + 1) = (y + 2) * (y² - 2y + 5) - 10 + 1`
  -- i.e. `(y + 2) * (y² + 5) = (y + 2) * (m + 2*y) + 11`, so `(y + 2) ∣ 11`, forcing `y = 9`.
  have hdvd : (y + 2) ∣ 11 := by
    have hmul : (y + 2) * (y * y + 5) = y * (y * y + 1) + 2 * (y * y) + 4 * y + 10 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hmul2 : (y + 2) * (m + 2 * y) = m * (y + 2) + (y + 2) * (2 * y) := by
      rw [Nat.mul_add, Nat.mul_comm (y + 2) m]
    have hmul3 : (y + 2) * (2 * y) = 2 * (y * y) + 4 * y := by
      have h2 : y * (2 * y) = 2 * (y * y) := Nat.mul_left_comm y 2 y
      rw [Nat.add_mul]
      omega
    have hdiff : (y + 2) * (y * y + 5) = (y + 2) * (m + 2 * y) + 11 := by omega
    have hle : m + 2 * y ≤ y * y + 5 := by
      by_cases h : m + 2 * y ≤ y * y + 5
      · exact h
      · have hgt : y * y + 5 + 1 ≤ m + 2 * y := by omega
        have : (y + 2) * (y * y + 5 + 1) ≤ (y + 2) * (m + 2 * y) := Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_add] at this
        omega
    refine ⟨y * y + 5 - (m + 2 * y), ?_⟩
    have hsub : (y + 2) * (y * y + 5 - (m + 2 * y)) =
        (y + 2) * (y * y + 5) - (y + 2) * (m + 2 * y) := Nat.mul_sub_left_distrib ..
    omega
  have hy9 : y = 9 := by
    obtain ⟨k, hk⟩ := hdvd
    match k with
    | 0 => simp at hk
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | 4 => omega
    | 5 => omega
    | k' + 6 =>
      have : 2 * 6 ≤ (y + 2) * (k' + 6) := Nat.mul_le_mul (by omega) (by omega)
      omega
  subst hy9
  omega

def champ14Mayo : Formula 0 :=
  .ex (.eq (.succ (.mul (.var 0) (.mul (.var 0) (.var 0))))
           (.mul (.var 1) (.succ (.succ (.succ (.var 0))))))

theorem champ14Mayo_size : champ14Mayo.size = 14 := rfl

theorem champ14Mayo_minSol : MinSol champ14Mayo 77 := by
  refine ⟨⟨10, rfl⟩, ?_⟩
  intro m ⟨y, hy⟩
  simp only [Formula.eval, Term.eval, extendEnv] at hy
  have hy' : y * (y * y) + 1 = m * (y + 3) := hy
  -- `y³ + 1 = m * (y + 3)` and `(y + 3) * (y² + 9) = (y + 3) * (m + 3*y) + 26`, so `(y + 3) ∣ 26`.
  have hdvd : (y + 3) ∣ 26 := by
    have hmul : (y + 3) * (y * y + 9) = y * (y * y) + 3 * (y * y) + 9 * y + 27 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hmul2 : (y + 3) * (m + 3 * y) = m * (y + 3) + (y + 3) * (3 * y) := by
      rw [Nat.mul_add, Nat.mul_comm (y + 3) m]
    have hmul3 : (y + 3) * (3 * y) = 3 * (y * y) + 9 * y := by
      have h3 : y * (3 * y) = 3 * (y * y) := Nat.mul_left_comm y 3 y
      rw [Nat.add_mul]
      omega
    have hdiff : (y + 3) * (y * y + 9) = (y + 3) * (m + 3 * y) + 26 := by omega
    have hle : m + 3 * y ≤ y * y + 9 := by
      by_cases h : m + 3 * y ≤ y * y + 9
      · exact h
      · have hgt : y * y + 9 + 1 ≤ m + 3 * y := by omega
        have : (y + 3) * (y * y + 9 + 1) ≤ (y + 3) * (m + 3 * y) := Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_add] at this
        omega
    refine ⟨y * y + 9 - (m + 3 * y), ?_⟩
    have hsub : (y + 3) * (y * y + 9 - (m + 3 * y)) =
        (y + 3) * (y * y + 9) - (y + 3) * (m + 3 * y) := Nat.mul_sub_left_distrib ..
    omega
  have hy_cases : y = 10 ∨ y = 23 := by
    obtain ⟨k, hk⟩ := hdvd
    match k with
    | 0 => simp at hk
    | 1 => exact Or.inr (by omega)
    | 2 => exact Or.inl (by omega)
    | 3 => omega
    | 4 => omega
    | 5 => omega
    | 6 => omega
    | 7 => omega
    | 8 => omega
    | k' + 9 =>
      have : 3 * 9 ≤ (y + 3) * (k' + 9) := Nat.mul_le_mul (by omega) (by omega)
      omega
  rcases hy_cases with rfl | rfl <;> omega

end RayoFOA
