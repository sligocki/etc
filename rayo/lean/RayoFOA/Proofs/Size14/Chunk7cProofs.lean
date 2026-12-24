import Mathlib.Tactic.Ring
import RayoFOA.Proofs.Size14.Chunk7c3a0
import RayoFOA.Proofs.Size14.Chunk7c4a
import RayoFOA.Proofs.Size14.Chunk7c4b
import RayoFOA.Proofs.Size14.Chunk7c5a
import RayoFOA.Proofs.Size14.Chunk7c5b1
import RayoFOA.Proofs.Size14.Chunk7c5b2

/-!
# Size 14 Chunk 7c Proofs: `ex(not(ex(eq)))` (16/16 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

theorem s14_c7c_3_tag1_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAtByTagMod 2 10 3 1 0 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c7c_3_tag1_0_eq] at h
  simp only [s14_c7c_3_tag1_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact bound14_of_witness 0 (by omega) ⟨5, fun ⟨y2, heq⟩ => by
    simp only [Formula.eval, Term.eval, extendEnv] at heq; omega⟩

theorem s14_c7c_4_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 4 1 0 2 ++ s14EqsAtByTagMod 2 10 4 2 0 2 ++ s14EqsAtByTagMod 2 10 4 3 0 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c7c_4_0_eq] at h
  simp only [s14_c7c_4_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact bound14_of_unsat fun x ⟨y1, hne⟩ => hne ⟨2 * y1 + 1, by
    simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_c7c_4_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 4 1 1 2 ++ s14EqsAtByTagMod 2 10 4 2 1 2 ++ s14EqsAtByTagMod 2 10 4 3 1 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c7c_4_1_eq] at h
  simp only [s14_c7c_4_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => hne ⟨y1 + y1, by
      simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => hne ⟨y1 + y1, by
      simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_c7c_5_0_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 5 1 0 2 ++ s14EqsAtByTagMod 2 10 5 2 0 2 ++ s14EqsAtByTagMod 2 10 5 3 0 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c7c_5_0_eq] at h
  simp only [s14_c7c_5_0_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases y1 with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k * x, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases x with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases y1 with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k * x, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases x with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases y1 with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases x with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨y1 * k, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases y1 with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k * (k + 1), by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases x with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨y1 * k, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

theorem s14_c7c_5_1a_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 5 1 1 2 ++ s14EqsAtByTagMod 2 10 5 2 1 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c7c_5_1a_eq] at h
  simp only [s14_c7c_5_1a_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact bound14_of_witness 2 (by omega) ⟨5, fun ⟨y2, heq⟩ => by
    simp only [Formula.eval, Term.eval, extendEnv] at heq; omega⟩

theorem s14_c7c_5_1b_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 5 3 1 2))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_c7c_5_1b_eq] at h
  simp only [s14_c7c_5_1b_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound14_of_witness 1 (by omega) ⟨5, fun ⟨y2, heq⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at heq; omega⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases y1 with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨k + x, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩
  · exact bound14_of_unsat fun x ⟨y1, hne⟩ => by
      cases x with
      | zero => exact hne ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k => exact hne ⟨y1 + k, by simp only [Formula.eval, Term.eval, extendEnv]; ring⟩

end RayoFOA
