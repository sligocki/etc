import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import RayoFOA.Proofs.Size14.Chunk5CurvesA
import RayoFOA.Proofs.Size14.Chunk5CurvesQR
import RayoFOA.Proofs.Size14.Chunk5Rank0
import RayoFOA.Proofs.Size14.DiophantineHypotheses
import RayoFOA.Proofs.Size14.Chunk5_3a0a0
import RayoFOA.Proofs.Size14.Chunk5_3a0a4
import RayoFOA.Proofs.Size14.Chunk5_3c1
import RayoFOA.Proofs.Size14.Chunk5_3c2
import RayoFOA.Proofs.Size14.Chunk5_4a0
import RayoFOA.Proofs.Size14.Chunk5_4a1
import RayoFOA.Proofs.Size14.Chunk5_4b
import RayoFOA.Proofs.Size14.Chunk5_4c0a
import RayoFOA.Proofs.Size14.Chunk5_4c1
import RayoFOA.Proofs.Size14.Chunk5_5a0
import RayoFOA.Proofs.Size14.Chunk5_5a1
import RayoFOA.Proofs.Size14.Chunk5_5b
import RayoFOA.Proofs.Size14.Chunk5_5c0a
import RayoFOA.Proofs.Size14.Chunk5_5c0b
import RayoFOA.Proofs.Size14.Chunk5_5c1a
import RayoFOA.Proofs.Size14.Chunk5_5c1b
import RayoFOA.Proofs.Size14.Chunk5_6_0
import RayoFOA.Proofs.Size14.Chunk5_6_1
import RayoFOA.Proofs.Size14.Chunk5_6_2

/-!
# Size 14 Chunk 5 Proofs: `ex(eq)` (194 / 230 unconditionally proven; 36 covered by 15 generalized premises, 0 `sorry`)
-/

namespace RayoFOA

set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

private theorem quad_pos1 (v A B : Nat) (h : v * v = A * v + B) (hB : 0 < B) (h1 : B < A + 1) : False := by
  rcases le_or_gt v A with hv | hv <;> nlinarith

private theorem quad_pos2 (v A B : Nat) (h : v * v = A * v + B) (hB : 0 < B) (h2 : B < 2 * (A + 2))
    (hne1 : A + 1 ≠ B) : False := by
  have : v ≤ A ∨ v = A + 1 ∨ A + 2 ≤ v := by omega
  rcases this with hv | rfl | hv
  · nlinarith
  · apply hne1; nlinarith
  · nlinarith

private theorem quad_pos3 (v A B : Nat) (h : v * v = A * v + B) (hB : 0 < B) (h3 : B < 3 * (A + 3))
    (hne1 : A + 1 ≠ B) (hne2 : 2 * (A + 2) ≠ B) : False := by
  have : v ≤ A ∨ v = A + 1 ∨ v = A + 2 ∨ A + 3 ≤ v := by omega
  rcases this with hv | rfl | rfl | hv
  · nlinarith
  · apply hne1; nlinarith
  · apply hne2; nlinarith
  · nlinarith

private theorem quad_neg1 (v A B : Nat) (h : v * v + B = A * v) (hB : 0 < B) (_hA : 2 ≤ A) (h1 : B + 1 < A) : False := by
  have : v = 0 ∨ (1 ≤ v ∧ v + 1 ≤ A) ∨ A ≤ v := by omega
  rcases this with rfl | ⟨h1v, h2v⟩ | hv
  · omega
  · zify [h1v, h2v] at h hB _hA h1; nlinarith
  · nlinarith

private theorem quad_neg2 (v A B : Nat) (h : v * v + B = A * v) (hB : 0 < B) (hA : 4 ≤ A) (h2 : B + 4 < 2 * A)
    (hne1 : A ≠ B + 1) : False := by
  have : v = 0 ∨ v = 1 ∨ (2 ≤ v ∧ v + 2 ≤ A) ∨ v + 1 = A ∨ A ≤ v := by omega
  rcases this with rfl | rfl | ⟨h1v, h2v⟩ | h3v | hv
  · omega
  · apply hne1; omega
  · zify [h1v, h2v] at h hB hA h2; nlinarith
  · apply hne1; nlinarith
  · nlinarith

private theorem quad_neg3 (v A B : Nat) (h : v * v + B = A * v) (hB : 0 < B) (hA : 6 ≤ A) (h3 : B + 9 < 3 * A)
    (hne1 : A ≠ B + 1) (hne2 : 2 * A ≠ B + 4) : False := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ (3 ≤ v ∧ v + 3 ≤ A) ∨ v + 2 = A ∨ v + 1 = A ∨ A ≤ v := by omega
  rcases this with rfl | rfl | rfl | ⟨h1v, h2v⟩ | h3v | h4v | hv
  · omega
  · apply hne1; omega
  · apply hne2; omega
  · zify [h1v, h2v] at h hB hA h3; nlinarith
  · apply hne2; nlinarith
  · apply hne1; nlinarith
  · nlinarith

theorem s14_c5_3_t1_0a0_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 1 0 8))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t1_0a0_eq] at h
  simp only [s14_c5_3_t1_0a0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR7 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR7 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 2 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt x 5 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 x ((m + 3) * (m + 3)) (2 * (m + 3) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 x (y * y) (y * y + y + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR4 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 x ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 x ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_1 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR36 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 3 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_1 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR4 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 x (y * y + 1) (y + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 x (y * y + 1) (y + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_7 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_5 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A47 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A47 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_6 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_3_t1_0a4_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 1 4 8))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t1_0a4_eq] at h
  simp only [s14_c5_3_t1_0a4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR7 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR7 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 2 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt y 5 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 y ((m + 3) * (m + 3)) (2 * (m + 3) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 y (x * x) (x * x + x + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 y ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR4 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 y ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_1 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 3 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR36 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_1 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR4 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 y (x * x + 1) (x + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 y (x * x + 1) (x + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_7 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_5 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_6 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_3_t3_1_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 3 1 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t3_1_eq] at h
  simp only [s14_c5_3_t3_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 3 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt y 7 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 y ((m + 3) * (m + 3) + (m + 3)) (3 * (m + 3) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C33 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 y (x * x + x) (x * x + 3 * x + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_4 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_11 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C3 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | m + 1 => exact quad_pos1 y ((m + 1) * (m + 1) + 3 * (m + 1)) ((m + 1) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_E43 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_3_t3_2_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 3 2 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t3_2_eq] at h
  simp only [s14_c5_3_t3_2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C33 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 3 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt x 7 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 x ((m + 3) * (m + 3) + (m + 3)) (3 * (m + 3) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_4 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 x (y * y + y) (y * y + 3 * y + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A46 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A46 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_11 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C3 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | m + 1 => exact quad_pos1 x ((m + 1) * (m + 1) + 3 * (m + 1)) ((m + 1) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_E43 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B71 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_4_t1_0_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 1 0 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t1_0_eq] at h
  simp only [s14_c5_4_t1_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C25 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C25 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B58 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_2 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A11 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B16 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B2 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A11 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_12_14 (2*(x:ℤ) - y + 1).natAbs y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; rw [sq_abs]; first | linear_combination 4 * heq | linear_combination -4 * heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B2 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_2 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B16 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_4_t1_1_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 1 1 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t1_1_eq] at h
  simp only [s14_c5_4_t1_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B58 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A11 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_12_14 (2*(y:ℤ) - x + 1).natAbs x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; rw [sq_abs]; first | linear_combination 4 * heq | linear_combination -4 * heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B2 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_2 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A11 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B16 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B2 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_2 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B16 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_4_t2_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTag 1 12 4 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t2_eq] at h
  simp only [s14_c5_4_t2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_4_t3_0a_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 3 0 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t3_0a_eq] at h
  simp only [s14_c5_4_t3_0a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR26 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B60 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR35 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR6 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B56 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_E24 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR45 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR3 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR29 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR6 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_E44 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A23 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR3 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR26 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR35 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B60 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR6 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_E24 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B56 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR3 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR29 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR45 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR6 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A23 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR3 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_E44 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C38 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_4_t3_1_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 3 1 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t3_1_eq] at h
  simp only [s14_c5_4_t3_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C38 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t1_0_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 1 0 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t1_0_eq] at h
  simp only [s14_c5_5_t1_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B2 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B15 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | m + 4 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (m + 6) + 2 ≤ (m + 4) * (m + 4)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B15 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A63 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A51 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B66 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_rank0_mordell8 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_rank0_mordell9 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B68 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_15 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t1_1_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 1 1 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t1_1_eq] at h
  simp only [s14_c5_5_t1_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A51 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B66 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A63 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_rank0_mordell8 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_rank0_mordell9 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B68 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_15 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B15 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | m + 4 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (m + 6) + 2 ≤ (m + 4) * (m + 4)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B15 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B2 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C9 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C9 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t2_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTag 1 12 5 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t2_eq] at h
  simp only [s14_c5_5_t2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C41 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B17 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B17 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B17 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B17 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C41 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C10 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C10 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t3_0a_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 0 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_0a_eq] at h
  simp only [s14_c5_5_t3_0a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR1 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A70 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A62 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_16 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B67 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t3_0b_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 2 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_0b_eq] at h
  simp only [s14_c5_5_t3_0b_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B61 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B57 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B61 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B20 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B19 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B19 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B20 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B22 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t3_1a_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 1 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_1a_eq] at h
  simp only [s14_c5_5_t3_1a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B67 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A62 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_16 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B57 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_rank0_ell10 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C42 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B59 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B18 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A12 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A12 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B18 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_5_t3_1b_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 3 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_1b_eq] at h
  simp only [s14_c5_5_t3_1b_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_witness 23 (by omega) ⟨6, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B22 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B20 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B19 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B19 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B20 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_rank0_ell10 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B59 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C42 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A12 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B18 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A12 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B18 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_6_0_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 0 3 ++ s14EqsAtByTagMod 1 12 6 2 0 3 ++ s14EqsAtByTagMod 1 12 6 3 0 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_6_0_eq] at h
  simp only [s14_c5_6_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C9 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR13 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A50 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR13 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C10 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (match y with | 0 => omega | 1 => omega | 2 => omega | k + 3 => nlinarith) | m + 1 => exact quad_neg2 y ((m + 1) + 3) ((m + 1) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith) (by omega)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + 1) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B14 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B14 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR13 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A50 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR13 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_witness 20 (by omega) ⟨63, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_13 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_mordell_17 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_12_14 (2*(y:ℤ) + x + 1).natAbs x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; rw [sq_abs]; first | linear_combination 4 * heq | linear_combination -4 * heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B21 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_6_1_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 1 3 ++ s14EqsAtByTagMod 1 12 6 2 1 3 ++ s14EqsAtByTagMod 1 12 6 3 1 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_6_1_eq] at h
  simp only [s14_c5_6_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C9 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR27 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_two_witnesses 77 468 (by decide) (by omega) ⟨10, by simp [Formula.eval, Term.eval, extendEnv]⟩ ⟨23, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_13 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_witness 63 (by omega) ⟨20, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B21 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_ell_12_14 (2*(x:ℤ) + y + 1).natAbs y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; rw [sq_abs]; first | linear_combination 4 * heq | linear_combination -4 * heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => H.h_mordell_17 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq ⊢; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A52 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

theorem s14_c5_6_2_bound (H : Size14DiophantineHypotheses) (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 2 3 ++ s14EqsAtByTagMod 1 12 6 2 2 3 ++ s14EqsAtByTagMod 1 12 6 3 2 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_6_2_eq] at h
  simp only [s14_c5_6_2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_QR27 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_C10 y x (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_A52 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B14 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (match x with | 0 => omega | 1 => omega | 2 => omega | k + 3 => nlinarith) | m + 1 => exact quad_neg2 x ((m + 1) + 3) ((m + 1) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith) (by omega)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + 1) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => curve_B14 x y (by simp only [Formula.eval, Term.eval, extendEnv] at heq; zify at heq; first | linear_combination heq | linear_combination -heq)

end RayoFOA
