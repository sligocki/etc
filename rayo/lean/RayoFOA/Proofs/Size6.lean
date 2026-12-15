import RayoFOA.Deciders.Combined

/-!
# Proof that `Rayo_FOA(6) = 3`

Runs the combined deciders on all unpruned formulas of size 6 (`enumFormulas 0 6`),
leaving 10 holdouts, each discharged with an explicit 2-line proof.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1 : Term 1 := .var 0
private def x2 : Term 2 := .var 2
private def y2_outer : Term 2 := .var 1
private def y2_inner : Term 2 := .var 0

private def size6Holdouts : List (Formula 0) :=
  [ .not (.ex (.eq x1 (.succ y1))),
    .not (.ex (.eq (.succ y1) x1)),
    .not (.ex (.ex (.eq y2_inner x2))),
    .not (.ex (.ex (.eq y2_outer x2))),
    .not (.ex (.ex (.eq x2 y2_inner))),
    .not (.ex (.ex (.eq x2 y2_outer))),
    .ex (.not (.ex (.eq y2_inner x2))),
    .ex (.not (.ex (.eq y2_outer x2))),
    .ex (.not (.ex (.eq x2 y2_inner))),
    .ex (.not (.ex (.eq x2 y2_outer))) ]

set_option maxRecDepth 4096 in
private theorem holdouts_6_eq : holdoutsOf 3 (enumFormulas 0 6) = size6Holdouts := rfl

theorem rayoFOA_6 : IsRayoFOA 6 3 := by
  apply isRayoFOA_of_cover 6 3 (numeralFormula 3) (enumFormulas 0 6)
    (enumFormulas_isSoundCover 6)
    (numeralFormula_size 3)
    (numeralFormula_uniqueSol 3)
  rw [holdouts_6_eq]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [size6Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ¬(∃y. x = S(y)) ⇒ m = 0 ≤ 3
    cases m with
    | zero => omega
    | succ k =>
      exfalso; apply hm
      exact ⟨k, by simp [x1, y1, Formula.eval, Term.eval, extendEnv]⟩
  · -- ¬(∃y. S(y) = x) ⇒ m = 0 ≤ 3
    cases m with
    | zero => omega
    | succ k =>
      exfalso; apply hm
      exact ⟨k, by simp [x1, y1, Formula.eval, Term.eval, extendEnv]⟩
  · -- ¬(∃y1. ∃y2. y2 = x) ⇒ Unsat (choose y1 = 0, y2 = m)
    exfalso; apply hm
    exact ⟨0, m, by simp [x2, y2_inner, Formula.eval, Term.eval, extendEnv]⟩
  · -- ¬(∃y1. ∃y2. y1 = x) ⇒ Unsat (choose y1 = m, y2 = 0)
    exfalso; apply hm
    exact ⟨m, 0, by simp [x2, y2_outer, Formula.eval, Term.eval, extendEnv]⟩
  · -- ¬(∃y1. ∃y2. x = y2) ⇒ Unsat (choose y1 = 0, y2 = m)
    exfalso; apply hm
    exact ⟨0, m, by simp [x2, y2_inner, Formula.eval, Term.eval, extendEnv]⟩
  · -- ¬(∃y1. ∃y2. x = y1) ⇒ Unsat (choose y1 = m, y2 = 0)
    exfalso; apply hm
    exact ⟨m, 0, by simp [x2, y2_outer, Formula.eval, Term.eval, extendEnv]⟩
  · -- ∃y1. ¬(∃y2. y2 = x) ⇒ Unsat (for any y1, y2 = m satisfies y2 = x)
    exfalso
    rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨m, by simp [x2, y2_inner, Formula.eval, Term.eval, extendEnv]⟩
  · -- ∃y1. ¬(∃y2. y1 = x) ⇒ Sat at 0 (choose y1 = 1), so m = 0 ≤ 3
    have h0 : Sat (.ex (.not (.ex (.eq y2_outer x2)))) 0 := by
      refine ⟨1, ?_⟩
      rintro ⟨_, h⟩
      simp [x2, y2_outer, Formula.eval, Term.eval, extendEnv] at h
    have := huniq 0 h0
    omega
  · -- ∃y1. ¬(∃y2. x = y2) ⇒ Unsat (for any y1, y2 = m satisfies x = y2)
    exfalso
    rcases hm with ⟨v1, hv1⟩
    exact hv1 ⟨m, by simp [x2, y2_inner, Formula.eval, Term.eval, extendEnv]⟩
  · -- ∃y1. ¬(∃y2. x = y1) ⇒ Sat at 0 (choose y1 = 1), so m = 0 ≤ 3
    have h0 : Sat (.ex (.not (.ex (.eq x2 y2_outer)))) 0 := by
      refine ⟨1, ?_⟩
      rintro ⟨_, h⟩
      simp [x2, y2_outer, Formula.eval, Term.eval, extendEnv] at h
    have := huniq 0 h0
    omega

end RayoFOA
