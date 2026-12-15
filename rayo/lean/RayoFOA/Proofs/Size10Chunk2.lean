import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 10 — Chunk 2 (`¬∃` sub-slice)

9 holdouts, each discharged with a 2–3 line witness proof.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0
private def x2 : Term 2 := .var 2
private def y1_2 : Term 2 := .var 1
private def y2_2 : Term 2 := .var 0

private def size10Chunk2Holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.mul x1 x1) (.mul x1 (.succ y1_1)))),
    .not (.ex (.not (.eq (.add y1_1 x1) (.mul y1_1 y1_1)))),
    .not (.ex (.not (.ex (.eq y1_2 (.mul x2 (.succ y2_2)))))),
    .not (.ex (.not (.ex (.eq (.succ x2) (.add y2_2 y1_2))))),
    .not (.ex (.not (.ex (.not (.eq y1_2 (.mul y2_2 x2)))))),
    .not (.ex (.not (.ex (.not (.eq x2 (.mul y2_2 y1_2)))))),
    .not (.ex (.ex (.eq (.add y2_2 x2) (.mul y1_2 y1_2)))),
    .not (.ex (.ex (.eq (.add y1_2 x2) (.mul y2_2 y2_2)))),
    .not (.ex (.and (.eq y1_1 x1) (.ex (.eq y2_2 y1_2)))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem size10_chunk2_eq :
    holdouts10 (wrapNot ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.usesVarAt 0 f && !Formula.isSplittableAnd f then [.ex f] else [])) = size10Chunk2Holdouts := rfl

theorem size10_chunk2_bound :
    ∀ φ ∈ holdouts10 (wrapNot ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.usesVarAt 0 f && !Formula.isSplittableAnd f then [.ex f] else [])),
      ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  rw [size10_chunk2_eq]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [size10Chunk2Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. ¬(∃y1. x * x = x * S(y1)) ⇒ Unsat (y1 = m - 1 if m ≥ 1, y1 = 0 if m = 0)
    exfalso; apply hm
    cases m with
    | zero => exact ⟨0, by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
    | succ m' => exact ⟨m', by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
  · -- 2. ¬(∃y1. ¬(y1 + x = y1 * y1)) ⇒ Unsat (y1 = m + 2)
    exfalso; apply hm
    refine ⟨m + 2, ?_⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
    have hmul : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  · -- 3. ¬(∃y1. ¬(∃y2. y1 = x * S(y2))) ⇒ Unsat (if m = 0 take y1 = 1; if m ≥ 1 take y1 = 0)
    exfalso; apply hm
    cases m with
    | zero =>
      refine ⟨1, ?_⟩
      rintro ⟨y2, hy2⟩
      simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hy2
    | succ m' =>
      refine ⟨0, ?_⟩
      rintro ⟨y2, hy2⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hy2
      have hpos : 0 < (m' + 1) * (y2 + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos y2)
      omega
  · -- 4. ¬(∃y1. ¬(∃y2. S(x) = y2 + y1)) ⇒ Unsat (y1 = m + 2)
    exfalso; apply hm
    refine ⟨m + 2, ?_⟩
    rintro ⟨y2, hy2⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hy2; omega
  · -- 5. ¬(∃y1. ¬(∃y2. ¬(y1 = y2 * x))) ⇒ Sat at x = 0 and x = 1 (wait: if m = 0, y1 = 1 fails? No, y2 = 0 gives 1 ≠ 0! For all m, y2 = y1 + 1 gives y1 ≠ (y1+1)*m when m ≥ 1, and for m = 0 take y2 = 0 if y1 > 0, Wait: if m = 0, y1 = 0, y2 * 0 = 0!)
    -- So Sat at x = 1 and x = 2!
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.not (.eq y1_2 (.mul y2_2 x2))))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      apply hv1; refine ⟨v1 + 1, ?_⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
      have : (v1 + 1) * k ≥ (v1 + 1) * 1 := Nat.mul_le_mul_left _ hk
      omega
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 6. ¬(∃y1. ¬(∃y2. ¬(x = y2 * y1))) ⇒ Sat for all k ≥ 1 (take y2 = k + 1 if y1 ≥ 1, y2 = 0 if y1 = 0)
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.not (.eq x2 (.mul y2_2 y1_2))))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      apply hv1
      cases v1 with
      | zero => exact ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
      | succ v1' =>
        refine ⟨k + 1, ?_⟩
        simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
        have : (k + 1) * (v1' + 1) ≥ (k + 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 7. ¬(∃y1. ∃y2. y2 + x = y1 * y1) ⇒ Unsat (y1 = m, y2 = m * m - m)
    exfalso; apply hm
    refine ⟨m, m * m - m, ?_⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  · -- 8. ¬(∃y1. ∃y2. y1 + x = y2 * y2) ⇒ Unsat (y2 = m, y1 = m * m - m)
    exfalso; apply hm
    refine ⟨m * m - m, m, ?_⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  · -- 9. ¬(∃y1. (y1 = x ∧ ∃y2. y2 = y1)) ⇒ Unsat (y1 = m, y2 = m)
    exfalso; apply hm
    exact ⟨m, rfl, m, rfl⟩

end RayoFOA
