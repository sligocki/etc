import RayoFOA.Mayo
import RayoFOA.Proofs.MayoSmall
import RayoFOA.Proofs.Size9

/-!
# Proof of `Mayo_FOA(9) = 6`
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem minSol_of_rayo9 {n k : Nat} (h : IsRayoFOA n k) :
    ∃ φ : Formula 0, φ.size = n ∧ MinSol φ k :=
  let ⟨φ, hsz, hu⟩ := h.1
  ⟨φ, hsz, hu.toMinSol⟩

private theorem formula_size_ge_3_9 {d : Nat} (φ : Formula d) : 3 ≤ φ.size := by
  induction φ with
  | eq a b => have := Term.size_pos a; have := Term.size_pos b; simp [Formula.size]; omega
  | not f ih => simp [Formula.size]; omega
  | and a b iha ihb => simp [Formula.size]; omega
  | ex f ih => simp [Formula.size]; omega

private def mayo9_holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.succ (.var 0)) (.succ (.succ (.succ (.var 1))))))
  , .not (.ex (.eq (.succ (.var 0)) (.succ (.add (.var 1) (.var 1)))))
  , .not (.ex (.eq (.succ (.var 0)) (.succ (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.succ (.succ .zero)) (.add (.var 0) (.var 1))))
  , .not (.ex (.eq (.succ (.succ (.var 1))) (.add (.var 0) (.var 1))))
  , .not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 1))))
  , .not (.ex (.eq (.add (.var 1) (.var 1)) (.mul (.var 0) (.var 1))))
  , .not (.ex (.not (.eq (.succ (.var 0)) (.add (.var 0) (.var 1)))))
  , .not (.ex (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 2)))))
  , .not (.ex (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.var 2)))))
  , .not (.ex (.and (.eq .zero (.var 0)) (.eq (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.add (.var 0) (.add (.var 1) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.mul (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.mul (.var 1) (.succ (.succ (.var 0)))))
  , .ex (.eq (.succ (.var 0)) (.add (.var 1) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 0)) (.mul (.var 1) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.mul (.var 0) (.succ (.succ (.var 1)))))
  , .ex (.eq (.succ (.var 1)) (.add (.var 0) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.mul (.var 0) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.add (.var 1) (.add (.var 0) (.var 0))))
  , .ex (.eq (.succ (.var 1)) (.mul (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.add (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 1))))
  , .ex (.eq (.add (.var 1) (.var 1)) (.succ (.add (.var 0) (.var 0))))
  , .ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.var 1)))))
  , .ex (.not (.ex (.not (.eq (.var 0) (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.not (.eq (.var 0) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.not (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .ex (.and (.eq .zero (.var 0)) (.eq (.var 0) (.succ (.var 1))))
  , .ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ (.var 1))))
  , .ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.succ (.var 0))))
  , .and (.eq .zero (.var 0)) (.ex (.eq (.var 1) (.succ (.var 0))))
  ]

theorem mayo9_holdouts_eq :
    holdoutsMayo 10 6 (enumPrunedFormulas 0 9) = mayo9_holdouts := by decide

private theorem no_succ_eq_mul_sq (a b : Nat) (h : a + 1 = a * (b * b)) : False := by
  cases a with
  | zero => simp at h
  | succ k =>
    cases b with
    | zero => simp at h
    | succ b' =>
      cases b' with
      | zero => simp at h
      | succ b'' =>
        have h4 : (b'' + 1 + 1) * (b'' + 1 + 1) ≥ 4 :=
          Nat.mul_le_mul (show 2 ≤ b'' + 1 + 1 by omega) (show 2 ≤ b'' + 1 + 1 by omega)
        have hmul : (k + 1) * ((b'' + 1 + 1) * (b'' + 1 + 1)) ≥ (k + 1) * 4 :=
          Nat.mul_le_mul_left (k + 1) h4
        omega

private theorem no_succ_eq_mul_succ2 (a b : Nat) (h : a + 1 = b * (a + 1 + 1)) : False := by
  cases b with
  | zero => simp at h
  | succ b' =>
    have : (b' + 1) * (a + 1 + 1) ≥ 1 * (a + 1 + 1) :=
      Nat.mul_le_mul_right (a + 1 + 1) (by omega)
    omega

theorem mayoFOA_9 : IsMayoFOA 9 6 := by
  rcases minSol_of_rayo9 rayoFOA_9 with ⟨φ, hsz, hmin⟩
  refine isMayoFOA_of_pruned 9 6 10 φ hsz hmin ?_ ?_
  · intro s hs ψ hψsz m hm
    match s with
    | 0 | 1 | 2 => have := formula_size_ge_3_9 ψ; omega
    | 3 => have := mayoFOA_3.2 ψ hψsz m hm; omega
    | 4 => have := mayoFOA_4.2 ψ hψsz m hm; omega
    | 5 => have := mayoFOA_5.2 ψ hψsz m hm; omega
    | 6 => have := mayoFOA_6.2 ψ hψsz m hm; omega
    | 7 => have := mayoFOA_7.2 ψ hψsz m hm; omega
    | 8 => have := mayoFOA_8.2 ψ hψsz m hm; omega
    | s' + 9 => omega
  · intro ψ hho m hm
    rw [mayo9_holdouts_eq] at hho
    simp only [mayo9_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hho
    rcases hho with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- ¬∃y. S(y) = x + 3: unsat (take y = x + 2)
      exfalso; apply hm.1; refine ⟨m + 2, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]
    · -- ¬∃y. S(y) = S(x + x): unsat (take y = x + x)
      exfalso; apply hm.1; refine ⟨m + m, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]
    · -- ¬∃y. S(y) = S(x * x): unsat (take y = x * x)
      exfalso; apply hm.1; refine ⟨m * m, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]
    · -- ¬∃y. 2 = y + x: sat at x = 3
      have h3 : Sat (.not (.ex (.eq (.succ (.succ .zero)) (.add (.var 0) (.var 1))))) 3 := by
        rintro ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy
      have := hm.2 3 h3; omega
    · -- ¬∃y. S(S(x)) = y + x: unsat (take y = 2)
      exfalso; apply hm.1; refine ⟨2, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]; omega
    · -- ¬∃y. y + x = x * x: unsat (take y = x * x - x)
      exfalso; apply hm.1; refine ⟨m * m - m, ?_⟩; simp only [Formula.eval, Term.eval, extendEnv]
      have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    · -- ¬∃y. x + x = y * x: unsat (take y = 2)
      exfalso; apply hm.1; refine ⟨2, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]; omega
    · -- ¬∃y. ¬(S(y) = y + x): sat at x = 1
      have h1 : Sat (.not (.ex (.not (.eq (.succ (.var 0)) (.add (.var 0) (.var 1)))))) 1 := by
        rintro ⟨y, hy⟩; apply hy; simp [Formula.eval, Term.eval, extendEnv]
      have := hm.2 1 h1; omega
    · -- ¬∃y1 y2. S(y2) = y1 + x: unsat (take y1 = 1, y2 = x)
      exfalso; apply hm.1; refine ⟨1, m, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]; omega
    · -- ¬∃y1 y2. S(y1) = y2 + x: unsat (take y1 = x, y2 = 1)
      exfalso; apply hm.1; refine ⟨m, 1, ?_⟩; simp [Formula.eval, Term.eval, extendEnv]; omega
    · -- ¬∃y. (0 = y ∧ y = x): sat at x = 1
      have h1 : Sat (.not (.ex (.and (.eq .zero (.var 0)) (.eq (.var 0) (.var 1))))) 1 := by
        rintro ⟨y, h0, hx⟩; simp [Formula.eval, Term.eval, extendEnv] at h0 hx; omega
      have := hm.2 1 h1; omega
    · -- ∃y. S(y) = y + (x + x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · -- ∃y. S(y) = y * (x * x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_sq y m hy
    · -- ∃y. S(y) = x * S(S(y)): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_succ2 y m hy
    · -- ∃y. S(y) = x + (y + x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · -- ∃y. S(y) = x * (y * x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [Nat.mul_left_comm] at hy; exact no_succ_eq_mul_sq y m hy
    · -- ∃y. S(x) = y * S(S(x)): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_succ2 m y hy
    · -- ∃y. S(x) = y + (y + x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · -- ∃y. S(x) = y * (y * x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
      rw [← Nat.mul_assoc, Nat.mul_comm (y * y) m] at hy; exact no_succ_eq_mul_sq m y hy
    · -- ∃y. S(x) = x + (y + y): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · -- ∃y. S(x) = x * (y * y): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact no_succ_eq_mul_sq m y hy
    · -- ∃y. y + y = S(x + x): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · -- ∃y. x + x = S(y + y): unsat
      exfalso; rcases hm.1 with ⟨y, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega
    · -- ∃y1. ¬∃y2. S(x) = y2 + y1: sat at x = 0 (take y1 = 2)
      have h0 : Sat (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.var 1)))))) 0 := by
        refine ⟨2, ?_⟩; rintro ⟨y2, hy2⟩; simp [Formula.eval, Term.eval, extendEnv] at hy2
      have := hm.2 0 h0; omega
    · -- ∃y1. ∀y2. y2 = y1 + x: unsat
      exfalso; rcases hm.1 with ⟨y1, hy1⟩
      have h0 : 0 = y1 + m := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
      have h1 : 1 = y1 + m := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
      omega
    · -- ∃y1. ∀y2. y2 = y1 * x: unsat
      exfalso; rcases hm.1 with ⟨y1, hy1⟩
      have h0 : 0 = y1 * m := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
      have h1 : 1 = y1 * m := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
      omega
    · -- ∃y1. ∀y2. y1 = y2 + x: unsat
      exfalso; rcases hm.1 with ⟨y1, hy1⟩
      have h0 : y1 = 0 + m := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
      have h1 : y1 = 1 + m := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
      omega
    · -- ∃y. (0 = y ∧ y = S(x)): unsat
      exfalso; rcases hm.1 with ⟨y, h0, h1⟩; simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega
    · -- ∃y. (y = x ∧ y = S(x)): unsat
      exfalso; rcases hm.1 with ⟨y, h0, h1⟩; simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega
    · -- ∃y. (y = x ∧ x = S(y)): unsat
      exfalso; rcases hm.1 with ⟨y, h0, h1⟩; simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega
    · -- 0 = x ∧ ∃y. x = S(y): unsat
      exfalso; rcases hm.1 with ⟨h0, y, h1⟩; simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega

end RayoFOA
