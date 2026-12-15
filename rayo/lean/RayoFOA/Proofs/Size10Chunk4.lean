import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 10 — Chunk 4 (`[5634, 7511)`)

15 holdouts (`∃¬∃` and `∃(A ∧ B)`), each discharged with a 2-line proof.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0
private def x2 : Term 2 := .var 2
private def y1_2 : Term 2 := .var 1
private def y2_2 : Term 2 := .var 0

private def size10Chunk4Holdouts : List (Formula 0) :=
  [ -- 67..76: ∃y1. ¬(∃y2. ...)
    .ex (.not (.ex (.eq y1_2 (.add y1_2 (.mul y2_2 x2))))),
    .ex (.not (.ex (.eq x2 (.add x2 (.mul y2_2 y1_2))))),
    .ex (.not (.ex (.eq (.succ y2_2) (.add y1_2 (.succ x2))))),
    .ex (.not (.ex (.eq (.succ y2_2) (.add x2 (.succ y1_2))))),
    .ex (.not (.ex (.eq (.add y2_2 y1_2) (.add y1_2 x2)))),
    .ex (.not (.ex (.eq (.mul y2_2 y1_2) (.mul y1_2 x2)))),
    .ex (.not (.ex (.eq (.add y2_2 x2) (.add y1_2 x2)))),
    .ex (.not (.ex (.eq (.mul y2_2 x2) (.mul y1_2 x2)))),
    .ex (.not (.ex (.not (.eq (.succ y1_2) (.mul y2_2 x2))))),
    .ex (.not (.ex (.not (.eq (.succ x2) (.mul y2_2 y1_2))))),
    -- 77..81: ∃y1. (A ∧ B)
    .ex (.and (.eq .zero x1) (.eq x1 (.succ (.succ y1_1)))),
    .ex (.and (.eq y1_1 x1) (.ex (.eq .zero (.succ y2_2)))),
    .ex (.and (.eq y1_1 x1) (.ex (.eq y2_2 (.succ y2_2)))),
    .ex (.and (.eq x1 (.succ y1_1)) (.not (.eq .zero .zero))),
    .ex (.and (.not (.eq .zero .zero)) (.not (.eq y1_1 x1))) ]

set_option maxRecDepth 65536 in
private theorem size10_chunk4_eq_not :
    holdouts10 (wrapEx ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.isNot f then [] else [.not f])) = size10Chunk4Holdouts.take 10 := rfl

set_option maxRecDepth 65536 in
private theorem size10_chunk4_eq_and3 :
    holdouts10 (wrapEx (andsAt 1 8 3)) = (size10Chunk4Holdouts.drop 10).take 3 := rfl

set_option maxRecDepth 65536 in
private theorem size10_chunk4_eq_and4 :
    holdouts10 (wrapEx (andsAt 1 8 4)) = size10Chunk4Holdouts.drop 13 := rfl

theorem size10_chunk4_bound :
    ∀ φ, (φ ∈ holdouts10 (wrapEx ((enumPrunedFormulas 1 8).flatMap fun f =>
            if Formula.isNot f then [] else [.not f])) ∨
          φ ∈ holdouts10 (wrapEx (andsAt 1 8 3)) ∨
          φ ∈ holdouts10 (wrapEx (andsAt 1 8 4))) →
      ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  intro φ hφ_or m ⟨hm, _⟩
  have hφ : φ ∈ size10Chunk4Holdouts := by
    rw [size10_chunk4_eq_not, size10_chunk4_eq_and3, size10_chunk4_eq_and4] at hφ_or
    rcases hφ_or with h1 | h2 | h3
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
    · exact List.mem_of_mem_drop h3
  simp only [size10Chunk4Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · -- 67. ∃y1. ¬(∃y2. y1 = y1 + y2 * x) ⇒ Unsat (y2 = 0)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 68. ∃y1. ¬(∃y2. x = x + y2 * y1) ⇒ Unsat (y2 = 0)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 69. ∃y1. ¬(∃y2. S(y2) = y1 + S(x)) ⇒ Unsat (y2 = y1 + m)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨v1 + m, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 70. ∃y1. ¬(∃y2. S(y2) = x + S(y1)) ⇒ Unsat (y2 = m + y1)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨m + v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 71. ∃y1. ¬(∃y2. y2 + y1 = y1 + x) ⇒ Unsat (y2 = m)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨m, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 72. ∃y1. ¬(∃y2. y2 * y1 = y1 * x) ⇒ Unsat (y2 = m)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨m, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · -- 73. ∃y1. ¬(∃y2. y2 + x = y1 + x) ⇒ Unsat (y2 = v1)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 74. ∃y1. ¬(∃y2. y2 * x = y1 * x) ⇒ Unsat (y2 = v1)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 75. ∃y1. ¬(∃y2. ¬(S(y1) = y2 * x)) ⇒ Unsat (y2 = 0 gives S(v1) ≠ 0)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 76. ∃y1. ¬(∃y2. ¬(S(x) = y2 * y1)) ⇒ Unsat (y2 = 0 gives S(m) ≠ 0)
    exfalso; rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 77. ∃y1. (0 = x ∧ x = S(S(y1))) ⇒ Unsat
    exfalso; rcases hm with ⟨v1, h1, h2⟩
    simp [x1, y1_1, Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- 78. ∃y1. (y1 = x ∧ ∃y2. 0 = S(y2)) ⇒ Unsat
    exfalso; rcases hm with ⟨v1, _, ⟨v2, h2⟩⟩
    simp [y2_2, Formula.eval, Term.eval, extendEnv] at h2
  · -- 79. ∃y1. (y1 = x ∧ ∃y2. y2 = S(y2)) ⇒ Unsat
    exfalso; rcases hm with ⟨v1, _, ⟨v2, h2⟩⟩
    simp [y2_2, Formula.eval, Term.eval, extendEnv] at h2
  · -- 80. ∃y1. (x = S(y1) ∧ ¬(0 = 0)) ⇒ Unsat
    exfalso; rcases hm with ⟨v1, _, h2⟩
    simp [Formula.eval, Term.eval] at h2
  · -- 81. ∃y1. (¬(0 = 0) ∧ ¬(y1 = x)) ⇒ Unsat
    exfalso; rcases hm with ⟨v1, h1, _⟩
    simp [Formula.eval, Term.eval] at h1

end RayoFOA
