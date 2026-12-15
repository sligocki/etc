import RayoFOA.Mayo
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7
import RayoFOA.Proofs.Size8

/-!
# Small Values of `Mayo_FOA(n)` (`n = 3..8`)

Proves `Mayo_FOA(3) = 0`, `Mayo_FOA(4) = 1`, `Mayo_FOA(5) = 2`,
`Mayo_FOA(6) = 3`, `Mayo_FOA(7) = 4`, and `Mayo_FOA(8) = 5`.
-/

namespace RayoFOA

set_option maxRecDepth 100000

private theorem minSol_of_rayo {n k : Nat} (h : IsRayoFOA n k) :
    ∃ φ : Formula 0, φ.size = n ∧ MinSol φ k :=
  let ⟨φ, hsz, hu⟩ := h.1
  ⟨φ, hsz, hu.toMinSol⟩

private theorem formula_size_ge_3 {d : Nat} (φ : Formula d) : 3 ≤ φ.size := by
  induction φ with
  | eq a b => have := Term.size_pos a; have := Term.size_pos b; simp [Formula.size]; omega
  | not f ih => simp [Formula.size]; omega
  | and a b iha ihb => simp [Formula.size]; omega
  | ex f ih => simp [Formula.size]; omega

theorem mayo3_all : (enumFormulas 0 3).all (decideMayo 4 0) = true := by decide
theorem mayoFOA_3 : IsMayoFOA 3 0 := by
  rcases minSol_of_rayo rayoFOA_3 with ⟨φ, hsz, hmin⟩
  exact isMayoFOA_of_enum 3 0 4 φ hsz hmin mayo3_all

theorem mayo4_all : (enumFormulas 0 4).all (decideMayo 4 1) = true := by decide
theorem mayoFOA_4 : IsMayoFOA 4 1 := by
  rcases minSol_of_rayo rayoFOA_4 with ⟨φ, hsz, hmin⟩
  exact isMayoFOA_of_enum 4 1 4 φ hsz hmin mayo4_all

theorem mayo5_all : (enumFormulas 0 5).all (decideMayo 4 2) = true := by decide
theorem mayoFOA_5 : IsMayoFOA 5 2 := by
  rcases minSol_of_rayo rayoFOA_5 with ⟨φ, hsz, hmin⟩
  exact isMayoFOA_of_enum 5 2 4 φ hsz hmin mayo5_all

theorem mayo6_holdouts_eq :
    holdoutsMayo 4 3 (enumPrunedFormulas 0 6) = [] := by decide

theorem mayoFOA_6 : IsMayoFOA 6 3 := by
  rcases minSol_of_rayo rayoFOA_6 with ⟨φ, hsz, hmin⟩
  refine isMayoFOA_of_pruned 6 3 4 φ hsz hmin ?_ ?_
  · intro s hs ψ hψsz m hm
    match s with
    | 0 | 1 | 2 => have := formula_size_ge_3 ψ; omega
    | 3 => have := mayoFOA_3.2 ψ hψsz m hm; omega
    | 4 => have := mayoFOA_4.2 ψ hψsz m hm; omega
    | 5 => have := mayoFOA_5.2 ψ hψsz m hm; omega
    | s' + 6 => omega
  · intro ψ hho _ _; rw [mayo6_holdouts_eq] at hho; cases hho

theorem mayo7_holdouts_eq :
    holdoutsMayo 6 4 (enumPrunedFormulas 0 7) = [] := by decide

theorem mayoFOA_7 : IsMayoFOA 7 4 := by
  rcases minSol_of_rayo rayoFOA_7 with ⟨φ, hsz, hmin⟩
  refine isMayoFOA_of_pruned 7 4 6 φ hsz hmin ?_ ?_
  · intro s hs ψ hψsz m hm
    match s with
    | 0 | 1 | 2 => have := formula_size_ge_3 ψ; omega
    | 3 => have := mayoFOA_3.2 ψ hψsz m hm; omega
    | 4 => have := mayoFOA_4.2 ψ hψsz m hm; omega
    | 5 => have := mayoFOA_5.2 ψ hψsz m hm; omega
    | 6 => have := mayoFOA_6.2 ψ hψsz m hm; omega
    | s' + 7 => omega
  · intro ψ hho _ _; rw [mayo7_holdouts_eq] at hho; cases hho

private def mayo8_holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.var 1)))) ]

theorem mayo8_holdouts_eq :
    holdoutsMayo 8 5 (enumPrunedFormulas 0 8) = mayo8_holdouts := by decide

theorem mayoFOA_8 : IsMayoFOA 8 5 := by
  rcases minSol_of_rayo rayoFOA_8 with ⟨φ, hsz, hmin⟩
  refine isMayoFOA_of_pruned 8 5 8 φ hsz hmin ?_ ?_
  · intro s hs ψ hψsz m hm
    match s with
    | 0 | 1 | 2 => have := formula_size_ge_3 ψ; omega
    | 3 => have := mayoFOA_3.2 ψ hψsz m hm; omega
    | 4 => have := mayoFOA_4.2 ψ hψsz m hm; omega
    | 5 => have := mayoFOA_5.2 ψ hψsz m hm; omega
    | 6 => have := mayoFOA_6.2 ψ hψsz m hm; omega
    | 7 => have := mayoFOA_7.2 ψ hψsz m hm; omega
    | s' + 8 => omega
  · intro ψ hho m hm
    rw [mayo8_holdouts_eq] at hho
    simp only [mayo8_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hho
    subst hho
    -- ¬∃y1. S(x) = y1 + x: unsat (take y1 = 1)
    exfalso; apply hm.1; refine ⟨1, ?_⟩
    simp [Formula.eval, Term.eval, extendEnv]; omega

end RayoFOA
