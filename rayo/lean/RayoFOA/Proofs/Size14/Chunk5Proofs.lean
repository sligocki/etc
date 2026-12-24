import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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
# Size 14 Chunk 5 Proofs: `ex(eq)` (45 elementary holdouts proven; 185 hard Diophantine curves isolated)
-/

namespace RayoFOA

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

theorem s14_c5_3_t1_0a0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 1 0 8))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t1_0a0_eq] at h
  simp only [s14_c5_3_t1_0a0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2 - y^3 - y^2 - 3 = 0
  · sorry -- x^2 - y^3 - y^2 - 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 2 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt x 5 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 x ((m + 3) * (m + 3)) (2 * (m + 3) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 x (y * y) (y * y + y + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · sorry -- x^2 - y^3 - 2*y^2 - 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 x ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 x ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^2 - y^3 - 2*y^2 - y - 2 = 0
  · sorry -- x^2 - y^3 - y^2 - y - 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 3 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^2 - y^3 - 2*y^2 - y - 2 = 0
  · sorry -- x^2 - y^3 - 2*y^2 - 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 x (y * y + 1) (y + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 x (y * y + 1) (y + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^2 - y^3 - y^2 - 2*y - 3 = 0
  · sorry -- x^2 - y^3 - 2*y^2 - 2*y - 2 = 0
  · sorry -- x^2 - xy - x - 2*y^2 - 2*y - 1 = 0
  · sorry -- x^2 - xy - x - 2*y^2 - 2*y - 1 = 0
  · sorry -- x^2 - y^3 - 2*y^2 - y - 3 = 0

theorem s14_c5_3_t1_0a4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 1 4 8))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t1_0a4_eq] at h
  simp only [s14_c5_3_t1_0a4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^3 + x^2 - y^2 + 3 = 0
  · sorry -- x^3 + x^2 - y^2 + 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 2 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt y 5 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 y ((m + 3) * (m + 3)) (2 * (m + 3) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 y (x * x) (x * x + x + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 y ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^3 + 2*x^2 - y^2 + 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 2 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 y ((m + 2) * (m + 2)) ((m + 2) + 2) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^3 + 2*x^2 + x - y^2 + 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 3 with h1 | h2 <;> nlinarith) | m + 2 => exact quad_pos1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^3 + x^2 + x - y^2 + 3 = 0
  · sorry -- x^3 + 2*x^2 + x - y^2 + 2 = 0
  · sorry -- x^3 + 2*x^2 - y^2 + 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 y (x * x + 1) (x + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos1 y (x * x + 1) (x + 1) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^3 + x^2 + 2*x - y^2 + 3 = 0
  · sorry -- x^3 + 2*x^2 + 2*x - y^2 + 2 = 0
  · sorry -- x^3 + 2*x^2 + x - y^2 + 3 = 0

theorem s14_c5_3_t3_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 3 1 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t3_1_eq] at h
  simp only [s14_c5_3_t3_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt y 3 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt y 7 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 y ((m + 3) * (m + 3) + (m + 3)) (3 * (m + 3) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^3 + x^2 + 3*x - y^2 + 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 y (x * x + x) (x * x + 3 * x + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · sorry -- x^3 + 2*x^2 + 3*x - y^2 + 2 = 0
  · sorry -- x^3 + x^2 + xy + x - y^2 + y + 1 = 0
  · sorry -- x^3 + 3*x^2 + 4*x - y^2 + 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (rcases le_or_gt y 1 with h1 | h2 <;> nlinarith) | m + 1 => exact quad_pos1 y ((m + 1) * (m + 1) + 3 * (m + 1)) ((m + 1) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- 2*x^2 + 2*xy + 3*x - y^2 + y + 1 = 0

theorem s14_c5_3_t3_2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 3 3 2 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_3_t3_2_eq] at h
  simp only [s14_c5_3_t3_2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2 - y^3 - y^2 - 3*y - 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | 1 => (rcases le_or_gt x 3 with h1 | h2 <;> nlinarith) | 2 => (rcases le_or_gt x 7 with h1 | h2 <;> nlinarith) | m + 3 => exact quad_pos1 x ((m + 3) * (m + 3) + (m + 3)) (3 * (m + 3) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^2 - y^3 - 2*y^2 - 3*y - 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; exact quad_pos2 x (y * y + y) (y * y + 3 * y + 2) (by linear_combination heq) (by omega) (by nlinarith) (by intro h1; nlinarith)
  · sorry -- x^2 - xy - x - 2*y^2 - 3*y - 1 = 0
  · sorry -- x^2 - xy - x - 2*y^2 - 3*y - 1 = 0
  · sorry -- x^2 - xy - x - y^3 - y^2 - y - 1 = 0
  · sorry -- x^2 - y^3 - 3*y^2 - 4*y - 2 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (rcases le_or_gt x 1 with h1 | h2 <;> nlinarith) | m + 1 => exact quad_pos1 x ((m + 1) * (m + 1) + 3 * (m + 1)) ((m + 1) + 3) (by linear_combination heq) (by omega) (by nlinarith)
  · sorry -- x^2 - 2*xy - x - 2*y^2 - 3*y - 1 = 0
  · sorry -- x^2 - xy^2 - x - y^3 - y^2 - y - 1 = 0

theorem s14_c5_4_t1_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 1 0 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t1_0_eq] at h
  simp only [s14_c5_4_t1_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^3 - y^2 + 2 = 0
  · sorry -- x^2 - y^3 - 2 = 0
  · sorry -- x^2 - xy^2 + x - y^2 - y - 1 = 0
  · sorry -- x^2 + x - y^3 - 2*y^2 - 1 = 0
  · sorry -- x^2 - xy + x - 2*y^2 - 1 = 0
  · sorry -- x^2 - xy^2 + x - y^3 - 1 = 0
  · sorry -- x^2 - xy^2 + x - y - 1 = 0
  · sorry -- x^2 - xy + x - 2*y^2 - 1 = 0
  · sorry -- x^2 - xy + x - y^3 - 1 = 0
  · sorry -- x^2 - xy^2 + x - y - 1 = 0
  · sorry -- x^2 + x - y^3 - 2*y^2 - 1 = 0
  · sorry -- x^2 - xy^2 + x - y^3 - 1 = 0

theorem s14_c5_4_t1_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 1 1 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t1_1_eq] at h
  simp only [s14_c5_4_t1_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2y + x^2 + x - y^2 - y + 1 = 0
  · sorry -- 2*x^2 + xy - y^2 - y + 1 = 0
  · sorry -- x^3 + xy - y^2 - y + 1 = 0
  · sorry -- x^2y + x - y^2 - y + 1 = 0
  · sorry -- x^3 + 2*x^2 - y^2 - y + 1 = 0
  · sorry -- 2*x^2 + xy - y^2 - y + 1 = 0
  · sorry -- x^3 + x^2y - y^2 - y + 1 = 0
  · sorry -- x^2y + x - y^2 - y + 1 = 0
  · sorry -- x^3 + 2*x^2 - y^2 - y + 1 = 0
  · sorry -- x^3 + x^2y - y^2 - y + 1 = 0

theorem s14_c5_4_t2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTag 1 12 4 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t2_eq] at h
  simp only [s14_c5_4_t2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · sorry -- x^3 + x^2 + x - y^2 - 1 = 0
  · sorry -- x^3 + x^2 + x - y^2 - 1 = 0
  · sorry -- x^2 - y^3 - y^2 - y + 1 = 0
  · sorry -- x^2 - y^3 - y^2 - y + 1 = 0

theorem s14_c5_4_t3_0a_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 3 0 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t3_0a_eq] at h
  simp only [s14_c5_4_t3_0a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^3 + 3*x - y^2 - 1 = 0
  · sorry -- x^2y + xy + 2*x - y^2 - 1 = 0
  · sorry -- x^3 + x^2 + 2*x - y^2 - 1 = 0
  · sorry -- x^3 + 2*x^2 + x - y^2 - 1 = 0
  · sorry -- x^3 + x^2y + x - y^2 - 1 = 0
  · sorry -- 3*x^2 + x - y^2 - 1 = 0
  · sorry -- x^3 + x^2 + x - y^2 - 1 = 0
  · sorry -- x^3 + x^2 + xy - y^2 - 1 = 0
  · sorry -- x^3 + 3*x^2 - y^2 - 1 = 0
  · sorry -- x^3 + 2*x^2 - y^2 - 1 = 0
  · sorry -- x^3 + 2*x^2 + x - y^2 - 1 = 0
  · sorry -- 2*x^2 + 2*xy + x - y^2 + y - 1 = 0
  · sorry -- 4*x^2 + 2*x - y^2 - 1 = 0
  · sorry -- x^3 + 3*x^2 - y^2 - 1 = 0
  · sorry -- x^2 - y^3 - 3*y + 1 = 0
  · sorry -- x^2 - y^3 - y^2 - 2*y + 1 = 0
  · sorry -- x^2 - xy^2 - xy - 2*y + 1 = 0
  · sorry -- x^2 - y^3 - 2*y^2 - y + 1 = 0
  · sorry -- x^2 - 3*y^2 - y + 1 = 0
  · sorry -- x^2 - y^3 - y^2 - y + 1 = 0
  · sorry -- x^2 - xy^2 - y^3 - y + 1 = 0
  · sorry -- x^2 - y^3 - 3*y^2 + 1 = 0
  · sorry -- x^2 - y^3 - 2*y^2 + 1 = 0
  · sorry -- x^2 - xy - y^3 - y^2 + 1 = 0
  · sorry -- x^2 - y^3 - 2*y^2 - y + 1 = 0
  · sorry -- x^2 - 4*y^2 - 2*y + 1 = 0
  · sorry -- x^2 - y^3 - 3*y^2 + 1 = 0
  · sorry -- x^2 - 2*xy - x - 2*y^2 - y + 1 = 0
  · sorry -- x^2 + x - y^3 - 3*y^2 - 3*y - 1 = 0

theorem s14_c5_4_t3_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 3 1 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_4_t3_1_eq] at h
  simp only [s14_c5_4_t3_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · sorry -- x^3 + 3*x^2 + 3*x - y^2 - y + 1 = 0

theorem s14_c5_5_t1_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 1 0 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t1_0_eq] at h
  simp only [s14_c5_5_t1_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2y + x - y^2 - y + 1 = 0
  · sorry -- x^2 - xy^2 + x + y + 1 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | m + 4 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (m + 6) + 2 ≤ (m + 4) * (m + 4)); nlinarith))
  · sorry -- x^2y - x - y^2 - y - 1 = 0
  · sorry -- 2*x^2 - 2*y^2 - y - 1 = 0
  · sorry -- 2*x^2 - xy - y^2 - y - 1 = 0
  · sorry -- 2*x^2 - xy^2 - y - 1 = 0
  · sorry -- x^3 - y^2 - y - 3 = 0
  · sorry -- x^3 - y^2 - 2*y - 2 = 0
  · sorry -- x^3 - y^3 - 2 = 0
  · sorry -- x^3 - xy - x - y^2 - y - 1 = 0

theorem s14_c5_5_t1_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 1 1 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t1_1_eq] at h
  simp only [s14_c5_5_t1_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2 + xy + x - 2*y^2 + 1 = 0
  · sorry -- x^2y + x - 2*y^2 + 1 = 0
  · sorry -- 2*x^2 + x - 2*y^2 + 1 = 0
  · sorry -- x^2 + x - y^3 + 3 = 0
  · sorry -- x^2 + 2*x - y^3 + 2 = 0
  · sorry -- x^3 - y^3 + 2 = 0
  · sorry -- x^2 + xy + x - y^3 + y + 1 = 0
  · sorry -- x^2 - xy^2 + x + y + 1 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | m + 4 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (m + 6) + 2 ≤ (m + 4) * (m + 4)); nlinarith))
  · sorry -- x^2y - x - y^2 - y - 1 = 0
  · sorry -- x^2 - xy^2 + x - y - 1 = 0
  · sorry -- x^3 - y^2 - 2*y + 1 = 0
  · sorry -- x^2 + 2*x - y^3 - 1 = 0

theorem s14_c5_5_t2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTag 1 12 5 2))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t2_eq] at h
  simp only [s14_c5_5_t2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2 + 2*x - y^3 + y + 1 = 0
  · sorry -- x^2 - xy^2 + 2*x + y + 1 = 0
  · sorry -- x^2y - x - y^2 - 2*y - 1 = 0
  · sorry -- x^2 - xy^2 + 2*x + y + 1 = 0
  · sorry -- x^2y - x - y^2 - 2*y - 1 = 0
  · sorry -- x^3 - x - y^2 - 2*y - 1 = 0
  · sorry -- x^3 + x - y^2 - 2*y - 1 = 0
  · sorry -- x^2 + 2*x - y^3 - y + 1 = 0

theorem s14_c5_5_t3_0a_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 0 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_0a_eq] at h
  simp only [s14_c5_5_t3_0a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^3 + x^2 + x - y^2 - 1 = 0
  · sorry -- x^2 - y^3 - y^2 - y + 1 = 0
  · sorry -- x^2 - x - y^2 - 2*y - 1 = 0
  · sorry -- 2*x^2 - 2*y^2 - 3*y - 1 = 0
  · sorry -- 2*x^2 - y^3 - y^2 - y - 1 = 0
  · sorry -- 2*x^2 - xy^2 - xy - y - 1 = 0

theorem s14_c5_5_t3_0b_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 2 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_0b_eq] at h
  simp only [s14_c5_5_t3_0b_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2y + xy + x - y^2 - 2*y + 1 = 0
  · sorry -- x^2 - xy^2 - x - y^2 + y - 1 = 0
  · sorry -- x^2 - xy^2 - xy + 2*x - y - 1 = 0
  · sorry -- x^2y + x^2 - xy^2 + y + 1 = 0
  · sorry -- x^2 - xy^2 + 4*x + 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · sorry -- x^2y - y^2 - 4*y - 3 = 0
  · sorry -- x^2y - xy^2 - x - y^2 - 1 = 0
  · sorry -- x^3 - x^2y - x^2 - y - 1 = 0

theorem s14_c5_5_t3_1a_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 1 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_1a_eq] at h
  simp only [s14_c5_5_t3_1a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2y + xy + x - 2*y^2 + 1 = 0
  · sorry -- 2*x^2 + 3*x - 2*y^2 + 1 = 0
  · sorry -- x^3 + x^2 + x - 2*y^2 + 1 = 0
  · sorry -- x^2y + x^2 - x - y^2 + y + 1 = 0
  · sorry -- x^2 + 2*x - y^3 - 2*y + 1 = 0
  · sorry -- x^2 + 2*x - y^3 - y^2 - y + 1 = 0
  · sorry -- x^2 - xy^2 + 2*x - y^2 - y + 1 = 0
  · sorry -- x^2 - xy^2 + 2*x - 2*y^2 + 1 = 0
  · sorry -- x^2 - xy + 2*x - 2*y^2 + 1 = 0
  · sorry -- x^2 - xy + 2*x - 2*y^2 + 1 = 0
  · sorry -- x^2 - xy^2 + 2*x - 2*y^2 + 1 = 0

theorem s14_c5_5_t3_1b_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 5 3 3 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_5_t3_1b_eq] at h
  simp only [s14_c5_5_t3_1b_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_witness 23 (by omega) ⟨6, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · sorry -- xy^2 + x - y^3 + y^2 + 1 = 0
  · sorry -- x^2y + x^2 - xy^2 + y + 1 = 0
  · sorry -- x^2 - xy^2 + 4*x + 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => omega | 1 => omega | 2 => omega | 3 => omega | 4 => omega | m + 5 => (cases x with | zero => nlinarith | succ v' => (have h1 := Nat.mul_le_mul_left (v' + 1) (by nlinarith : 2 * (2 * (m + 5) + 1) + 1 ≤ (m + 5) * (m + 5)); nlinarith))
  · sorry -- x^2y - y^2 - 4*y - 3 = 0
  · sorry -- x^2y - xy^2 - x - y^2 - 1 = 0
  · sorry -- x^3 + 2*x - y^2 - 2*y - 1 = 0
  · sorry -- x^2y + x^2 + x - y^2 - 2*y - 1 = 0
  · sorry -- x^3 + x^2 + x - y^2 - 2*y - 1 = 0
  · sorry -- 2*x^2 + xy - y^2 - 2*y - 1 = 0
  · sorry -- x^2y + 2*x^2 - y^2 - 2*y - 1 = 0
  · sorry -- 2*x^2 + xy - y^2 - 2*y - 1 = 0
  · sorry -- x^2y + 2*x^2 - y^2 - 2*y - 1 = 0

theorem s14_c5_6_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 0 3 ++ s14EqsAtByTagMod 1 12 6 2 0 3 ++ s14EqsAtByTagMod 1 12 6 3 0 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_6_0_eq] at h
  simp only [s14_c5_6_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^3 - y^2 - 2*y + 1 = 0
  · sorry -- x^3 + x^2 - xy - y^2 - 1 = 0
  · sorry -- 2*x^2 - xy + 2*x - y^2 - 1 = 0
  · sorry -- x^3 + x^2 - xy - y^2 - 1 = 0
  · sorry -- x^2 + 2*x - y^3 - y + 1 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => (match y with | 0 => omega | 1 => omega | 2 => omega | k + 3 => nlinarith) | m + 1 => exact quad_neg2 y ((m + 1) + 3) ((m + 1) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith) (by omega)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + 1) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · sorry -- x^2y + x^2 - x - y^2 - 1 = 0
  · sorry -- x^2y + x^2 - x - y^2 - 1 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · sorry -- x^2 + xy - y^3 - y^2 + 1 = 0
  · sorry -- x^2 + xy - 2*y^2 - 2*y + 1 = 0
  · sorry -- x^2 + xy - y^3 - y^2 + 1 = 0
  · exact bound14_of_witness 20 (by omega) ⟨63, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · sorry -- x^3 - xy - y^2 - y + 1 = 0
  · sorry -- x^3 - 2*y^2 - 2*y + 1 = 0
  · sorry -- x^3 - xy - x - y^2 - y + 1 = 0
  · sorry -- x^3 - 2*xy - 2*y + 1 = 0

theorem s14_c5_6_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 1 3 ++ s14EqsAtByTagMod 1 12 6 2 1 3 ++ s14EqsAtByTagMod 1 12 6 3 1 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_6_1_eq] at h
  simp only [s14_c5_6_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2 + 2*x - y^3 - 1 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · sorry -- x^3 + x - y^2 - 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match x with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 y ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · sorry -- xy + 3*x - y^3 - 1 = 0
  · sorry -- x^2 + xy + x - y^3 - 1 = 0
  · exact bound14_of_witness 63 (by omega) ⟨20, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · sorry -- 2*xy + 2*x - y^3 - 1 = 0
  · sorry -- x^2 + xy + x - y^3 + y - 1 = 0
  · sorry -- 2*x^2 + 2*x - y^3 - 1 = 0
  · sorry -- 2*x^2 - xy - x - y^2 - y + 1 = 0

theorem s14_c5_6_2_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 2 3 ++ s14EqsAtByTagMod 1 12 6 2 2 3 ++ s14EqsAtByTagMod 1 12 6 3 2 3))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c5_6_2_eq] at h
  simp only [s14_c5_6_2_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sorry -- x^2 - y^3 - y + 3 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) (3) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · sorry -- x^3 + x - y^2 - 2*y - 1 = 0
  · sorry -- x^2 + xy + x - 2*y^2 + y - 1 = 0
  · sorry -- x^2 - xy^2 - y^2 + y + 1 = 0
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => (match x with | 0 => omega | 1 => omega | 2 => omega | k + 3 => nlinarith) | m + 1 => exact quad_neg2 x ((m + 1) + 3) ((m + 1) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith) (by omega)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + 1) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at heq; match y with | 0 => nlinarith | 1 => nlinarith | m + 2 => exact quad_neg1 x ((m + 2) * (m + 2) + (m + 2)) ((m + 2) + 1) (by linear_combination heq) (by omega) (by nlinarith) (by nlinarith)
  · sorry -- x^2 - xy^2 - y^2 + y + 1 = 0

end RayoFOA
