import RayoFOA.Proofs.Small
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10
import RayoFOA.Proofs.Size11.Common
import RayoFOA.Proofs.Size11.Chunk1
import RayoFOA.Proofs.Size11.Chunk2
import RayoFOA.Proofs.Size11.Chunk3
import RayoFOA.Proofs.Size11.Chunk4
import RayoFOA.Proofs.Size11.Chunk5
import RayoFOA.Proofs.Size11.Chunk6

/-!
# Proof that `Rayo_FOA(11) = 9` and `Mayo_FOA(11) = 9`

Champion formula: `x = SSS0 * SSS0` (AST size 11, unique solution `k = 9`).
Uses `isRayoAndMayoFOA_same` with `ds11` across 6 parallel chunks in
`Proofs/Size11/Chunk1..6.lean` (18 holdouts total, 0 `sorry`, 0 `native_decide`).
-/

namespace RayoFOA

/-- Champion formula for `n = 11`: `x = SSS0 * SSS0` (size 11, unique solution 9). -/
def champ11 : Formula 0 :=
  .eq (.var 0) (.mul (Term.numeral 3) (Term.numeral 3))

theorem champ11_size : champ11.size = 11 := rfl

theorem champ11_uniqueSol : UniqueSol champ11 9 := by
  refine ⟨rfl, ?_⟩
  intro m hm
  simpa [champ11, Sat, Formula.eval, Term.eval, Term.eval_numeral] using hm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem len_enum11_le : (enumPrunedFormulas 0 11).length ≤ 6 * 3800 := by decide

private theorem both_unsat11 {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ 9) ∧ (∀ m, MinSol φ m → m ≤ 9) :=
  ⟨fun m hm => False.elim (h m hm.1), fun m hm => False.elim (h m hm.1)⟩

private theorem both_sat11 {φ : Formula 0} {w : Nat} (hw : w ≤ 9) (hs : Sat φ w) :
    (∀ m, UniqueSol φ m → m ≤ 9) ∧ (∀ m, MinSol φ m → m ≤ 9) :=
  ⟨fun m hm => by have := hm.2 w hs; omega, fun m hm => by have := hm.2 w hs; omega⟩

private theorem even_sq_sub (n : Nat) : ∃ q, q + q + n = n * n := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q + k, ?_⟩
    have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

private theorem no_sq_eq_succ (y : Nat) (h : y + 1 = y * y) : False := by
  match y with
  | 0 | 1 => simp at h
  | y' + 2 =>
    have : (y' + 2) * (y' + 2) ≥ 2 * (y' + 2) := Nat.mul_le_mul_right (y' + 2) (by omega)
    omega

theorem rayoAndMayoFOA_11 : IsRayoFOA 11 9 ∧ IsMayoFOA 11 9 := by
  refine isRayoAndMayoFOA_same ds11 11 9 champ11 champ11_size champ11_uniqueSol ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (rayoFOA_8.2 φ hsz m hm) (by omega)
    | 9 => exact Nat.le_trans (rayoFOA_9.2 φ hsz m hm) (by omega)
    | 10 => exact Nat.le_trans (rayoFOA_10.2 φ hsz m hm) (by omega)
    | _ + 11 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (mayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (mayoFOA_8.2 φ hsz m hm) (by omega)
    | 9 => exact Nat.le_trans (mayoFOA_9.2 φ hsz m hm) (by omega)
    | 10 => exact Nat.le_trans (mayoFOA_10.2 φ hsz m hm) (by omega)
    | _ + 11 => omega
  · intro φ hho
    rcases mem_of_mem_holdouts11_slices6 (enumPrunedFormulas 0 11) 3800 len_enum11_le φ hho with
      hc1 | hc2 | hc3 | hc4 | hc5 | hc6
    · -- Chunk 1 (2 holdouts)
      rw [size11_chunk1_eq] at hc1
      simp only [size11_chunk1_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hc1
      rcases hc1 with rfl | rfl
      · refine both_unsat11 (fun m hm => ?_)
        rcases even_sq_sub m with ⟨q, hq⟩
        exact hm ⟨q, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · refine both_unsat11 (fun m hm => ?_)
        rcases even_sq_sub m with ⟨q, hq⟩
        exact hm ⟨q, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · -- Chunk 2 (7 holdouts)
      rw [size11_chunk2_eq] at hc2
      simp only [size11_chunk2_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hc2
      rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine both_unsat11 (fun m hm => hm ⟨m + 3, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩)
      · refine both_unsat11 (fun m hm => hm ⟨m + m + 1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩)
      · refine both_unsat11 (fun m hm => hm ⟨m * m + 1, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩)
      · refine both_unsat11 (fun m hm => ?_)
        cases m with
        | zero =>
          refine hm ⟨2, fun ⟨y2, hy2⟩ => ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv] at hy2
          match y2 with
          | 0 | 1 => simp at hy2
          | y' + 2 => have : (y' + 2) * (y' + 2) ≥ 4 := Nat.mul_le_mul (show 2 ≤ y' + 2 by omega) (show 2 ≤ y' + 2 by omega); omega
        | succ k =>
          refine hm ⟨(k + 1) * (k + 1) + 1, fun ⟨y2, hy2⟩ => ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv] at hy2
          by_cases hle : y2 ≤ k + 1
          · have : y2 * y2 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul hle hle; omega
          · have : y2 * y2 ≥ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
            have hsq : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * (k + 1) + 1 := by
              rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
      · refine both_unsat11 (fun m hm => hm ⟨m * m + m, m + 1, ?_⟩)
        simp only [Formula.eval, Term.eval, extendEnv]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      · refine both_unsat11 (fun m hm => hm ⟨m, m * m + 1 - m, ?_⟩)
        simp only [Formula.eval, Term.eval, extendEnv]
        have : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      · refine both_unsat11 (fun m hm => hm ⟨m, m * m, ?_⟩)
        simp only [Formula.eval, Term.eval, extendEnv]
        rw [Nat.mul_add, Nat.mul_one]
    · rw [size11_chunk3_eq] at hc3; cases hc3
    · -- Chunk 4 (1 holdout)
      rw [size11_chunk4_eq] at hc4
      simp only [size11_chunk4_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hc4
      subst hc4
      refine both_sat11 (w := 0) (by omega) ⟨4, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
    · rw [size11_chunk5_eq] at hc5; cases hc5
    · -- Chunk 6 (8 holdouts)
      rw [size11_chunk6_eq] at hc6
      simp only [size11_chunk6_holdouts, List.mem_cons, List.not_mem_nil, or_false] at hc6
      rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine both_unsat11 (fun m ⟨y, h1, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega)
      · refine both_unsat11 (fun m ⟨y, h1, h2⟩ => ?_)
        simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
        exact no_sq_eq_succ y (by omega)
      · refine both_unsat11 (fun m ⟨y, h1, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega)
      · refine both_unsat11 (fun m ⟨y, h1, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega)
      · refine both_unsat11 (fun m ⟨y, h1, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega)
      · refine both_unsat11 (fun m ⟨h1, h2⟩ => ?_)
        simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
        cases m with
        | zero => exact h1 rfl
        | succ k => exact h2 ⟨k, rfl⟩
      · refine both_unsat11 (fun m ⟨h1, y, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega)
      · refine both_unsat11 (fun m ⟨h1, y, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega)

theorem rayoFOA_11 : IsRayoFOA 11 9 := rayoAndMayoFOA_11.1
theorem mayoFOA_11 : IsMayoFOA 11 9 := rayoAndMayoFOA_11.2

end RayoFOA
