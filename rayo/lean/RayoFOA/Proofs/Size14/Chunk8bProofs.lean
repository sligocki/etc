import RayoFOA.Proofs.Size14.Chunk8b1b
import RayoFOA.Proofs.Size14.Chunk8b2d2

/-!
# Size 14 Chunk 8b Proofs: `ex(ex(and|not|ex))` (39/39 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

private theorem no_succ_eq_mul_of_ge {a b : Nat} (hge : b ≤ a) (h : a + 1 = a * b) : False := by
  match b with
  | 0 | 1 => omega
  | k + 2 => have := Nat.mul_le_mul (Nat.le_refl a) (show 2 ≤ k + 2 by omega); omega

theorem s14_exExAnd_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExAnd .both 67 (s14WrapEx (s14WrapEx (s14AndsAt 2 11 4)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExAnd_4_eq] at h
  simp only [s14_exExAnd_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; exact h1 h2
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, _, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h3; exact h1 h3
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; exact h1 h2
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; exact h1 h2
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_witness 0 (by omega) ⟨5, 1, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, trivial⟩⟩
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, _, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h3; exact h1 h3
  · exact bound14_of_unsat fun _ ⟨_, _, h1, _, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h3; exact h1 h3
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, h3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; exact h1 h2

theorem s14_exExAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExAnd .both 67 (s14WrapEx (s14WrapEx (s14AndsAt 2 11 5)))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExAnd_5_eq] at h
  simp only [s14_exExAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine bound14_of_unsat fun _ ⟨y1, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hy1 : y1 = 0 := by omega
    have hy2 : y2 = 0 := by omega
    subst hy1; subst hy2; simp at h2
  · refine bound14_of_unsat fun _ ⟨y1, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hy1 : y1 = 0 := by omega
    have hy2 : y2 = 0 := by omega
    subst hy1; subst hy2; simp at h2
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · refine bound14_of_unsat fun x ⟨_, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hx : x = 0 := by omega
    have hy2 : y2 = 0 := by omega
    subst hx; subst hy2; simp at h2
  · refine bound14_of_unsat fun x ⟨_, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hx : x = 0 := by omega
    have hy2 : y2 = 0 := by omega
    subst hx; subst hy2; simp at h2
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; exact no_succ_eq_mul_of_ge (by omega) h2
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; exact no_succ_eq_mul_of_ge (by omega) h2
  · exact bound14_of_unsat fun _ ⟨_, y2, _, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨_, y2, _, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_witness 0 (by omega) ⟨9, 3, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, trivial⟩⟩
  · refine bound14_of_unsat fun _ ⟨y1, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    exact no_succ_eq_mul_of_ge (a := y1) (b := y2) (by omega) (by rw [h2, Nat.mul_comm])
  · exact bound14_of_unsat fun _ ⟨_, y2, _, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨_, y2, _, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · refine bound14_of_unsat fun x ⟨_, y2, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    exact no_succ_eq_mul_of_ge (a := x) (b := y2) (by omega) (by rw [h2, Nat.mul_comm])
  · exact bound14_of_unsat fun _ ⟨_, y2, _, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound14_of_unsat fun _ ⟨_, y2, _, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

theorem s14_exExNotExEq_3_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAt 3 8 3)))))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exExNotExEq_3_eq] at h
  simp only [s14_exExNotExEq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound14_of_unsat fun x ⟨y1, y2, hno⟩ => hno ⟨x * y2, by simp only [Formula.eval, Term.eval, extendEnv]; ac_rfl⟩
  · exact bound14_of_unsat fun _ ⟨y1, y2, hno⟩ => hno ⟨y2 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; ac_rfl⟩
  · exact bound14_of_unsat fun _ ⟨y1, y2, hno⟩ => hno ⟨y2 + y1, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_comm]⟩
  · exact bound14_of_unsat fun _ ⟨y1, y2, hno⟩ => hno ⟨y2 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; ac_rfl⟩

end RayoFOA
