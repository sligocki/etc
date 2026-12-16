import RayoFOA.Deciders.Verdict
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7
import RayoFOA.Proofs.Size8
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10
import RayoFOA.Proofs.MayoSmall
import RayoFOA.Proofs.Mayo9

/-!
# Unified Proof of `Rayo_FOA(10) = 7` and `Mayo_FOA(10) = 7`

Uses the shared `Verdict` decider (`decideVerdict`) to prove both
`IsRayoFOA 10 7` and `IsMayoFOA 10 7` in a single pass with one shared list of
66 holdout proofs.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private theorem formula_size_ge_3_10 {d : Nat} (φ : Formula d) : 3 ≤ φ.size := by
  induction φ with
  | eq a b => have := Term.size_pos a; have := Term.size_pos b; simp [Formula.size]; omega
  | not f ih => simp [Formula.size]; omega
  | and a b iha ihb => simp [Formula.size]; omega
  | ex f ih => simp [Formula.size]; omega

private theorem both_of_unsat {φ : Formula 0} {k : Nat} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ k) ∧ (∀ m, MinSol φ m → m ≤ k) :=
  ⟨fun m hm => False.elim (h m hm.1), fun m hm => False.elim (h m hm.1)⟩

private theorem both_of_sat_le {φ : Formula 0} {k w : Nat} (hw : w ≤ k) (hs : Sat φ w) :
    (∀ m, UniqueSol φ m → m ≤ k) ∧ (∀ m, MinSol φ m → m ≤ k) :=
  ⟨fun m hm => by have := hm.2 w hs; omega, fun m hm => by have := hm.2 w hs; omega⟩

private theorem no_succ2_eq_mul_sq (a b : Nat) (h : a + 2 = a * (b * b)) : False := by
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

private theorem no_succ2_eq_add_sq (a b : Nat) (h : a + 2 = a + b * b) : False := by
  have hb2 : b * b = 2 := by omega
  cases b with
  | zero => simp at hb2
  | succ k =>
    cases k with
    | zero => simp at hb2
    | succ k' =>
      have : (k' + 1 + 1) * (k' + 1 + 1) ≥ 4 :=
        Nat.mul_le_mul (show 2 ≤ k' + 1 + 1 by omega) (show 2 ≤ k' + 1 + 1 by omega)
      omega

private theorem no_succ2_eq_mul_add (a b : Nat) (h : a + 2 = b * (a + b)) : False := by
  cases b with
  | zero => simp at h
  | succ b' =>
    cases b' with
    | zero => simp at h
    | succ b'' =>
      have hge : (b'' + 1 + 1) * (a + (b'' + 1 + 1)) ≥ 2 * (a + 2) :=
        Nat.mul_le_mul (show 2 ≤ b'' + 1 + 1 by omega) (by omega)
      omega

private theorem even_mul_succ (n : Nat) : ∃ k : Nat, k + k = n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + (n + 1), ?_⟩
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]; omega
    omega

private def s10Both_holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 1)))))
  , .not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.mul (.var 1) (.var 1)))))
  , .not (.ex (.not (.eq (.succ (.succ (.var 0))) (.add (.var 0) (.var 1)))))
  , .not (.ex (.not (.eq (.add (.var 0) (.var 0)) (.add (.var 0) (.var 1)))))
  , .not (.ex (.not (.eq (.add (.var 0) (.var 0)) (.mul (.var 0) (.var 1)))))
  , .not (.ex (.not (.eq (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 1)))))
  , .not (.ex (.not (.eq (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 0)))))
  , .not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 1)) (.mul (.var 0) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.var 1))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.eq (.var 1) (.succ (.succ (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.eq (.var 1) (.add (.var 0) (.mul (.var 2) (.var 2))))))
  , .not (.ex (.ex (.eq (.var 1) (.mul (.var 2) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 0)))))
  , .not (.ex (.and (.eq .zero (.var 0)) (.eq (.var 0) (.succ (.var 1)))))
  , .not (.ex (.and (.eq .zero (.var 0)) (.not (.eq (.var 0) (.var 1)))))
  , .not (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ .zero))))
  , .not (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ (.var 1)))))
  , .not (.ex (.and (.eq (.var 0) (.var 1)) (.not (.eq .zero (.var 0)))))
  , .ex (.eq (.succ (.var 0)) (.mul (.succ (.var 0)) (.add (.var 1) (.var 1))))
  , .ex (.eq (.succ (.var 1)) (.mul (.succ (.var 1)) (.add (.var 0) (.var 0))))
  , .ex (.eq (.succ (.succ (.var 0))) (.add (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 0) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 1) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 0))) (.mul (.var 1) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.add (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.mul (.var 0) (.var 1))))
  , .ex (.eq (.succ (.succ (.var 1))) (.add (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.add (.var 0) (.var 0)) (.succ (.mul (.var 1) (.succ (.var 1)))))
  , .ex (.eq (.mul (.var 0) (.var 1)) (.mul (.succ (.var 0)) (.succ (.var 1))))
  , .ex (.eq (.add (.var 1) (.var 1)) (.succ (.mul (.var 0) (.succ (.var 0)))))
  , .ex (.eq (.succ (.add (.var 0) (.var 0))) (.mul (.var 1) (.succ (.var 1))))
  , .ex (.eq (.succ (.add (.var 1) (.var 1))) (.mul (.var 0) (.succ (.var 0))))
  , .ex (.not (.ex (.eq (.var 1) (.add (.var 0) (.mul (.var 0) (.var 2))))))
  , .ex (.not (.ex (.eq (.var 2) (.mul (.var 0) (.add (.var 0) (.var 1))))))
  , .ex (.not (.ex (.eq (.var 2) (.add (.var 0) (.mul (.var 0) (.var 1))))))
  , .ex (.not (.ex (.eq (.var 2) (.mul (.var 0) (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.var 2) (.add (.var 0) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.succ (.succ (.var 2))) (.add (.var 0) (.var 1)))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.add (.var 1) (.var 2)))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))))
  , .ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 2)))))
  , .ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2)))))
  , .ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 0)))))
  , .ex (.not (.ex (.not (.eq (.var 0) (.mul (.var 1) (.succ (.var 2)))))))
  , .ex (.not (.ex (.not (.eq (.var 0) (.mul (.var 2) (.succ (.var 1)))))))
  , .ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.succ (.var 2)))))))
  , .ex (.not (.ex (.not (.eq (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.not (.eq (.succ (.var 0)) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.not (.eq (.succ (.var 1)) (.add (.var 0) (.var 2))))))
  , .ex (.not (.ex (.not (.eq (.succ (.var 2)) (.add (.var 0) (.var 1))))))
  , .ex (.not (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.var 2)))))
  , .ex (.and (.eq .zero (.var 0)) (.eq (.var 0) (.succ (.succ (.var 1)))))
  , .ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ (.succ (.var 1)))))
  , .ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.succ (.succ (.var 0)))))
  , .and (.eq .zero (.var 0)) (.ex (.eq (.var 1) (.succ (.succ (.var 0)))))
  ]

theorem s10Both_holdouts_eq :
    holdoutsVerdictBoth 12 7 (enumPrunedFormulas 0 10) = s10Both_holdouts := by decide

theorem rayoAndMayo_10 : IsRayoFOA 10 7 ∧ IsMayoFOA 10 7 := by
  rcases rayoFOA_10.1 with ⟨champ, hcsz, hcu⟩
  refine isRayoAndMayo_of_pruned 10 7 12 champ hcsz hcu ?_ ?_ ?_
  · intro s hs ψ hψsz m hm
    match s with
    | 0 | 1 | 2 => have := formula_size_ge_3_10 ψ; omega
    | 3 => have := rayoFOA_3.2 ψ hψsz m hm; omega
    | 4 => have := rayoFOA_4.2 ψ hψsz m hm; omega
    | 5 => have := rayoFOA_5.2 ψ hψsz m hm; omega
    | 6 => have := rayoFOA_6.2 ψ hψsz m hm; omega
    | 7 => have := rayoFOA_7.2 ψ hψsz m hm; omega
    | 8 => have := rayoFOA_8.2 ψ hψsz m hm; omega
    | 9 => have := rayoFOA_9.2 ψ hψsz m hm; omega
    | s' + 10 => omega
  · intro s hs ψ hψsz m hm
    match s with
    | 0 | 1 | 2 => have := formula_size_ge_3_10 ψ; omega
    | 3 => have := mayoFOA_3.2 ψ hψsz m hm; omega
    | 4 => have := mayoFOA_4.2 ψ hψsz m hm; omega
    | 5 => have := mayoFOA_5.2 ψ hψsz m hm; omega
    | 6 => have := mayoFOA_6.2 ψ hψsz m hm; omega
    | 7 => have := mayoFOA_7.2 ψ hψsz m hm; omega
    | 8 => have := mayoFOA_8.2 ψ hψsz m hm; omega
    | 9 => have := mayoFOA_9.2 ψ hψsz m hm; omega
    | s' + 10 => omega
  · intro ψ hho
    rw [s10Both_holdouts_eq] at hho
    simp only [s10Both_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hho
    rcases hho with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · -- 1. ¬∃y. y+y = x*S(x): unsat
      exact both_of_unsat fun m hm => hm (even_mul_succ m)
    · -- 2. ¬∃y. y+x = S(x*x): unsat
      exact both_of_unsat fun m hm => hm ⟨m * m + 1 - m, by
        simp only [Formula.eval, Term.eval, extendEnv]
        have : m ≤ m * m + 1 := by cases m with | zero => simp | succ k => have := Nat.le_mul_of_pos_left (k + 1) (show 0 < k + 1 by omega); omega
        omega⟩
    · -- 3. ¬∃y. ¬(S(S(y)) = y + x): sat at x = 2
      exact both_of_sat_le (w := 2) (by omega) (fun ⟨y, hy⟩ => hy (by simp [Formula.eval, Term.eval, extendEnv]))
    · -- 4. ¬∃y. ¬(y + y = y + x): unsat (y = x+1)
      exact both_of_unsat fun m hm => hm ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · -- 5. ¬∃y. ¬(y + y = y * x): sat at x = 2
      exact both_of_sat_le (w := 2) (by omega) (fun ⟨y, hy⟩ => hy (by simp [Formula.eval, Term.eval, extendEnv]; omega))
    · -- 6. ¬∃y. ¬(y * y = y * x): unsat (y = x+1)
      exact both_of_unsat fun m hm => hm ⟨m + 1, by
        simp only [Formula.eval, Term.eval, extendEnv]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ (m + 1) m
        omega⟩
    · -- 7. ¬∃y. ¬(y + x = y * y): unsat (y = 0 vs y = 2)
      exact both_of_unsat fun m hm => by
        have h0 : 0 + m = 0 * 0 := Classical.byContradiction fun hne => hm ⟨0, hne⟩
        have h2 : 2 + m = 2 * 2 := Classical.byContradiction fun hne => hm ⟨2, hne⟩
        omega
    · -- 8. ¬∃y1. ¬∃y2. y1 = x * S(y2): unsat (y1 = 1, y2 = 0 if x=0, else y1 = 0)
      exact both_of_unsat fun m hm => by
        cases m with
        | zero => exact hm ⟨1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
        | succ k => exact hm ⟨0, fun ⟨y2, hy2⟩ => by
            simp only [Formula.eval, Term.eval, extendEnv] at hy2
            have : (k + 1) * (y2 + 1) ≥ 1 := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos y2); omega⟩
    · -- 9. ¬∃y1. ¬∃y2. S(y2) = y1 + x: sat at x = 1
      exact both_of_sat_le (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    · -- 10. ¬∃y1. ¬∃y2. S(y1) = y2 + x: sat at x = 0
      exact both_of_sat_le (w := 0) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    · -- 11. ¬∃y1. ¬∃y2. S(y1) = y2 * x: sat at x = 1
      exact both_of_sat_le (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    · -- 12. ¬∃y1. ¬∃y2. S(x) = y2 + y1: unsat (y1 = x + 2)
      exact both_of_unsat fun m hm => hm ⟨m + 2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
    · -- 13. ¬∃y1. ¬∃y2. ¬(y1 = y2 * x): sat at x = 0 (take y2 = 0? No: y1=0 fails? Wait: x=1 -> y2 = y1+1)
      exact both_of_sat_le (w := 1) (by omega) (fun ⟨y1, hy1⟩ => hy1 ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    · -- 14. ¬∃y1 y2. y1 = S(S(y2 + x)): unsat (y2 = 0, y1 = x + 2)
      exact both_of_unsat fun m hm => hm ⟨m + 2, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · -- 15. ¬∃y1 y2. y1 = y2 + x*x: unsat
      exact both_of_unsat fun m hm => hm ⟨m * m, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · -- 16. ¬∃y1 y2. y1 = x * (y2 + x): unsat
      exact both_of_unsat fun m hm => hm ⟨m * m, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · -- 17. ¬∃y1 y2. x = y1 * (y2 + y1): unsat (y1 = 1, y2 = x - 1 if x ≥ 1; y1 = 0 if x = 0)
      exact both_of_unsat fun m hm => by
        cases m with
        | zero => exact hm ⟨0, 0, rfl⟩
        | succ k => exact hm ⟨1, k, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · -- 18. ¬∃y1 y2. y2 + x = y1 * y1: unsat (y1 = x, y2 = x*x - x)
      exact both_of_unsat fun m hm => hm ⟨m, m * m - m, by
        simp only [Formula.eval, Term.eval, extendEnv]
        have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
        omega⟩
    · -- 19. ¬∃y1 y2. y1 + x = y2 * y2: unsat
      exact both_of_unsat fun m hm => hm ⟨m * m - m, m, by
        simp only [Formula.eval, Term.eval, extendEnv]
        have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
        omega⟩
    · -- 20. ¬∃y. (0 = y ∧ y = S(x)): sat at x = 0
      exact both_of_sat_le (w := 0) (by omega) (fun ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega)
    · -- 21. ¬∃y. (0 = y ∧ y ≠ x): sat at x = 0
      exact both_of_sat_le (w := 0) (by omega) (fun ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega)
    · -- 22. ¬∃y. (y = x ∧ y = 1): sat at x = 0
      exact both_of_sat_le (w := 0) (by omega) (fun ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega)
    · -- 23. ¬∃y. (y = x ∧ y = S(x)): sat at x = 0
      exact both_of_sat_le (w := 0) (by omega) (fun ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega)
    · -- 24. ¬∃y. (y = x ∧ 0 ≠ y): sat at x = 0
      exact both_of_sat_le (w := 0) (by omega) (fun ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega)
    · -- 25. ∃y. S(y) = S(y) * (x + x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        cases m with
        | zero => simp at hy
        | succ k =>
          have : (y + 1) * (k + 1 + (k + 1)) ≥ (y + 1) * 2 := Nat.mul_le_mul_left (y + 1) (by omega)
          omega
    · -- 26. ∃y. S(x) = S(x) * (y + y): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        cases y with
        | zero => simp at hy
        | succ k =>
          have : (m + 1) * (k + 1 + (k + 1)) ≥ (m + 1) * 2 := Nat.mul_le_mul_left (m + 1) (by omega)
          omega
    · -- 27. ∃y. S(S(y)) = y + x*x: unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => no_succ2_eq_add_sq y m (by simp only [Formula.eval, Term.eval, extendEnv] at hy; omega)
    · -- 28. ∃y. S(S(y)) = y * (x*x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => no_succ2_eq_mul_sq y m (by simpa [Formula.eval, Term.eval, extendEnv] using hy)
    · -- 29. ∃y. S(S(y)) = x * (y + x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => no_succ2_eq_mul_add y m (by simpa [Formula.eval, Term.eval, extendEnv] using hy)
    · -- 30. ∃y. S(S(y)) = x * (y * x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rw [Nat.mul_left_comm] at hy; exact no_succ2_eq_mul_sq y m hy
    · -- 31. ∃y. S(S(x)) = y * (y + x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rw [Nat.add_comm y m] at hy; exact no_succ2_eq_mul_add m y hy
    · -- 32. ∃y. S(S(x)) = y * (y * x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rw [← Nat.mul_assoc, Nat.mul_comm (y * y) m] at hy; exact no_succ2_eq_mul_sq m y hy
    · -- 33. ∃y. S(S(x)) = x + y*y: unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => no_succ2_eq_add_sq m y (by simp only [Formula.eval, Term.eval, extendEnv] at hy; omega)
    · -- 34. ∃y. S(S(x)) = x * (y*y): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => no_succ2_eq_mul_sq m y (by simpa [Formula.eval, Term.eval, extendEnv] using hy)
    · -- 35. ∃y. y + y = S(x * S(x)): unsat (parity)
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rcases even_mul_succ m with ⟨k, hk⟩; omega
    · -- 36. ∃y. y * x = S(y) * S(x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        simp [Nat.mul_add, Nat.add_mul] at hy; omega
    · -- 37. ∃y. x + x = S(y * S(y)): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rcases even_mul_succ y with ⟨k, hk⟩; omega
    · -- 38. ∃y. S(y + y) = x * S(x): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rcases even_mul_succ m with ⟨k, hk⟩; omega
    · -- 39. ∃y. S(x + x) = y * S(y): unsat
      exact both_of_unsat fun m ⟨y, hy⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy
        rcases even_mul_succ y with ⟨k, hk⟩; omega
    · -- 40. ∃y1. ¬∃y2. y1 = y2 + y2 * x: sat at x = 1 (y1 = 1)
      exact both_of_sat_le (w := 1) (by omega) ⟨1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
    · -- 41. ∃y1. ¬∃y2. x = y2 * (y2 + y1): sat at x = 1 (y1 = 1)
      exact both_of_sat_le (w := 1) (by omega) ⟨1, fun ⟨y2, hy2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy2
        cases y2 with | zero => simp at hy2 | succ k =>
          have : (k + 1) * (k + 1 + 1) ≥ 1 * 2 := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show 2 ≤ k + 1 + 1 by omega); omega⟩
    · -- 42. ∃y1. ¬∃y2. x = y2 + y2 * y1: sat at x = 1 (y1 = 1)
      exact both_of_sat_le (w := 1) (by omega) ⟨1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
    · -- 43. ∃y1. ¬∃y2. x = y2 * (y1 + x): sat at x = 1 (y1 = 1)
      exact both_of_sat_le (w := 1) (by omega) ⟨1, fun ⟨y2, hy2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy2
        cases y2 with | zero => simp at hy2 | succ k =>
          have : (k + 1) * (1 + 1) ≥ 1 * 2 := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show 2 ≤ 1 + 1 by omega); omega⟩
    · -- 44. ∃y1. ¬∃y2. x = y2 + y1 * x: sat at x = 1 (y1 = 2)
      exact both_of_sat_le (w := 1) (by omega) ⟨2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
    · -- 45. ∃y1. ¬∃y2. x = x * (y2 + y1): sat at x = 1 (y1 = 2)
      exact both_of_sat_le (w := 1) (by omega) ⟨2, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
    · -- 46. ∃y1. ¬∃y2. S(y2) = S(y1 + x): unsat (y2 = y1 + x)
      exact both_of_unsat fun m ⟨y1, hy1⟩ => hy1 ⟨y1 + m, rfl⟩
    · -- 47. ∃y1. ¬∃y2. S(y2) = S(y1 * x): unsat (y2 = y1 * x)
      exact both_of_unsat fun m ⟨y1, hy1⟩ => hy1 ⟨y1 * m, rfl⟩
    · -- 48. ∃y1. ¬∃y2. S(S(x)) = y2 + y1: sat at x = 0 (y1 = 3)
      exact both_of_sat_le (w := 0) (by omega) ⟨3, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
    · -- 49. ∃y1. ¬∃y2. y2 + y2 = y1 + x: sat at x = 0 (y1 = 1)
      exact both_of_sat_le (w := 0) (by omega) ⟨1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
    · -- 50. ∃y1. ¬∃y2. y2 + y2 = y1 * x: sat at x = 1 (y1 = 1)
      exact both_of_sat_le (w := 1) (by omega) ⟨1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
    · -- 51. ∃y1. ¬∃y2. y2 * y2 = y1 * x: sat at x = 1 (y1 = 2)
      exact both_of_sat_le (w := 1) (by omega) ⟨2, fun ⟨y2, hy2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy2
        cases y2 with | zero => simp at hy2 | succ k => cases k with | zero => simp at hy2 | succ k' =>
          have : (k' + 1 + 1) * (k' + 1 + 1) ≥ 4 := Nat.mul_le_mul (show 2 ≤ k' + 1 + 1 by omega) (show 2 ≤ k' + 1 + 1 by omega); omega⟩
    · -- 52. ∃y1. ¬∃y2. y2 + y1 = y1 + x: unsat (y2 = x)
      exact both_of_unsat fun m ⟨y1, hy1⟩ => hy1 ⟨m, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
    · -- 53. ∃y1. ¬∃y2. y2 * y1 = y1 * x: unsat (y2 = x)
      exact both_of_unsat fun m ⟨y1, hy1⟩ => hy1 ⟨m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
    · -- 54. ∃y1. ¬∃y2. y1 + x = y2 * y2: sat at x = 0 (y1 = 2)
      exact both_of_sat_le (w := 0) (by omega) ⟨2, fun ⟨y2, hy2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy2
        cases y2 with | zero => simp at hy2 | succ k => cases k with | zero => simp at hy2 | succ k' =>
          have : (k' + 1 + 1) * (k' + 1 + 1) ≥ 4 := Nat.mul_le_mul (show 2 ≤ k' + 1 + 1 by omega) (show 2 ≤ k' + 1 + 1 by omega); omega⟩
    · -- 55. ∃y1. ∀y2. y2 = y1 * S(x): unsat (y2=0 vs y2=1)
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : 0 = y1 * (m + 1) := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : 1 = y1 * (m + 1) := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        omega
    · -- 56. ∃y1. ∀y2. y2 = x * S(y1): unsat
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : 0 = m * (y1 + 1) := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : 1 = m * (y1 + 1) := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        omega
    · -- 57. ∃y1. ∀y2. y1 = y2 * S(x): unsat
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : y1 = 0 * (m + 1) := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : y1 = 1 * (m + 1) := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        simp at h0 h1; omega
    · -- 58. ∃y1. ∀y2. S(y2) = y1 + x: unsat
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : 0 + 1 = y1 + m := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : 1 + 1 = y1 + m := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        omega
    · -- 59. ∃y1. ∀y2. S(y2) = y1 * x: unsat
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : 0 + 1 = y1 * m := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : 1 + 1 = y1 * m := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        omega
    · -- 60. ∃y1. ∀y2. S(y1) = y2 + x: unsat
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : y1 + 1 = 0 + m := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : y1 + 1 = 1 + m := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        omega
    · -- 61. ∃y1. ∀y2. S(x) = y2 + y1: unsat
      exact both_of_unsat fun m ⟨y1, hy1⟩ => by
        have h0 : m + 1 = 0 + y1 := Classical.byContradiction fun hne => hy1 ⟨0, hne⟩
        have h1 : m + 1 = 1 + y1 := Classical.byContradiction fun hne => hy1 ⟨1, hne⟩
        omega
    · -- 62. ∃y1. ¬∃y2. (y2 = y1 ∧ y2 = x): sat at x = 0 (y1 = 1)
      exact both_of_sat_le (w := 0) (by omega) ⟨1, fun ⟨y2, h1, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
    · -- 63. ∃y. (0 = y ∧ y = S(S(x))): unsat
      exact both_of_unsat fun m ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega
    · -- 64. ∃y. (y = x ∧ y = S(S(x))): unsat
      exact both_of_unsat fun m ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega
    · -- 65. ∃y. (y = x ∧ x = S(S(y))): unsat
      exact both_of_unsat fun m ⟨y, h0, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega
    · -- 66. 0 = x ∧ ∃y. x = S(S(y)): unsat
      exact both_of_unsat fun m ⟨h0, y, h1⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h0 h1; omega

theorem mayoFOA_10 : IsMayoFOA 10 7 := rayoAndMayo_10.2

end RayoFOA
