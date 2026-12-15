import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 10 — Chunk 2 (`[1878, 3756)`)

43 holdouts (`¬∃`, `¬∃¬∃`, `¬∃∃`), each discharged with a 2–4 line witness proof.
-/

namespace RayoFOA

private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0
private def x2 : Term 2 := .var 2
private def y1_2 : Term 2 := .var 1
private def y2_2 : Term 2 := .var 0

private def size10Chunk2Holdouts : List (Formula 0) :=
  [ -- 1..7: ¬∃ (1-var)
    .not (.ex (.eq (.succ y1_1) (.mul (.succ x1) (.succ x1)))),
    .not (.ex (.eq (.add y1_1 y1_1) (.mul x1 (.succ x1)))),
    .not (.ex (.eq (.add y1_1 x1) (.succ (.succ (.succ x1))))),
    .not (.ex (.eq (.add y1_1 x1) (.succ (.mul x1 x1)))),
    .not (.ex (.eq (.add y1_1 x1) (.mul x1 (.succ x1)))),
    .not (.ex (.eq (.mul x1 x1) (.mul x1 (.succ y1_1)))),
    .not (.ex (.not (.eq (.add y1_1 x1) (.mul y1_1 y1_1)))),
    -- 8..27: ¬∃¬∃
    .not (.ex (.not (.ex (.eq y1_2 (.succ (.add y2_2 x2)))))),
    .not (.ex (.not (.ex (.eq y1_2 (.succ (.mul y2_2 x2)))))),
    .not (.ex (.not (.ex (.eq y1_2 (.add y2_2 (.succ x2)))))),
    .not (.ex (.not (.ex (.eq y1_2 (.mul y2_2 (.succ x2)))))),
    .not (.ex (.not (.ex (.eq y1_2 (.add x2 (.succ y2_2)))))),
    .not (.ex (.not (.ex (.eq y1_2 (.mul x2 (.succ y2_2)))))),
    .not (.ex (.not (.ex (.eq x2 (.succ (.add y2_2 y1_2)))))),
    .not (.ex (.not (.ex (.eq x2 (.succ (.mul y2_2 y1_2)))))),
    .not (.ex (.not (.ex (.eq x2 (.add y2_2 (.succ y1_2)))))),
    .not (.ex (.not (.ex (.eq x2 (.mul y2_2 (.succ y1_2)))))),
    .not (.ex (.not (.ex (.eq x2 (.add y1_2 (.succ y2_2)))))),
    .not (.ex (.not (.ex (.eq x2 (.mul y1_2 (.succ y2_2)))))),
    .not (.ex (.not (.ex (.eq (.succ y2_2) (.add y1_2 x2))))),
    .not (.ex (.not (.ex (.eq (.succ y2_2) (.mul y1_2 x2))))),
    .not (.ex (.not (.ex (.eq (.succ y1_2) (.add y2_2 x2))))),
    .not (.ex (.not (.ex (.eq (.succ y1_2) (.mul y2_2 x2))))),
    .not (.ex (.not (.ex (.eq (.succ x2) (.add y2_2 y1_2))))),
    .not (.ex (.not (.ex (.eq (.succ x2) (.mul y2_2 y1_2))))),
    .not (.ex (.not (.ex (.not (.eq y1_2 (.mul y2_2 x2)))))),
    .not (.ex (.not (.ex (.not (.eq x2 (.mul y2_2 y1_2)))))),
    -- 28..38: ¬∃∃
    .not (.ex (.ex (.eq x2 (.mul y2_2 (.succ (.succ y1_2)))))),
    .not (.ex (.ex (.eq x2 (.mul y2_2 (.add y2_2 y1_2))))),
    .not (.ex (.ex (.eq x2 (.mul y2_2 (.add y1_2 y1_2))))),
    .not (.ex (.ex (.eq x2 (.mul y1_2 (.succ (.succ y2_2)))))),
    .not (.ex (.ex (.eq x2 (.mul y1_2 (.add y2_2 y2_2))))),
    .not (.ex (.ex (.eq x2 (.mul y1_2 (.add y2_2 y1_2))))),
    .not (.ex (.ex (.eq (.succ (.succ x2)) (.mul y2_2 y1_2)))),
    .not (.ex (.ex (.eq (.add y2_2 y1_2) (.mul x2 x2)))),
    .not (.ex (.ex (.eq (.add y2_2 x2) (.mul y1_2 y1_2)))),
    .not (.ex (.ex (.eq (.add y1_2 x2) (.mul y2_2 y2_2)))),
    .not (.ex (.ex (.and (.eq .zero x2) (.eq y2_2 y1_2)))),
    -- 39..43: ¬∃(A ∧ ∃)
    .not (.ex (.and (.eq .zero y1_1) (.ex (.eq y2_2 x2)))),
    .not (.ex (.and (.eq .zero x1) (.ex (.eq y2_2 y1_2)))),
    .not (.ex (.and (.eq y1_1 x1) (.ex (.eq .zero y2_2)))),
    .not (.ex (.and (.eq y1_1 x1) (.ex (.eq y2_2 y1_2)))),
    .not (.ex (.and (.eq y1_1 x1) (.ex (.eq y2_2 x2)))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem size10_chunk2_eq :
    holdouts10 (wrapNot ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.usesVarAt 0 f then [.ex f] else [])) = size10Chunk2Holdouts := rfl

private theorem mul_succ_even (m : Nat) : ∃ k : Nat, k + k = m * (m + 1) := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + n + 1, ?_⟩
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

theorem size10_chunk2_bound :
    ∀ φ ∈ holdouts10 (wrapNot ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.usesVarAt 0 f then [.ex f] else [])),
      ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  rw [size10_chunk2_eq]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [size10Chunk2Holdouts, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · -- 1. ¬(∃y1. S(y1) = S(x) * S(x)) ⇒ Unsat (y1 = m * (m + 2))
    exfalso; apply hm
    refine ⟨m * (m + 2), ?_⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
    rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
  · -- 2. ¬(∃y1. y1 + y1 = x * S(x)) ⇒ Unsat
    exfalso; apply hm
    obtain ⟨k, hk⟩ := mul_succ_even m
    exact ⟨k, by simpa [x1, y1_1, Formula.eval, Term.eval, extendEnv] using hk⟩
  · -- 3. ¬(∃y1. y1 + x = S(S(S(x)))) ⇒ Unsat (y1 = 3)
    exfalso; apply hm
    exact ⟨3, by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 4. ¬(∃y1. y1 + x = S(x * x)) ⇒ Unsat
    exfalso; apply hm
    cases m with
    | zero => exact ⟨1, by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
    | succ k =>
      refine ⟨(k + 1) * k + 1, ?_⟩
      simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
      rw [Nat.mul_succ]; omega
  · -- 5. ¬(∃y1. y1 + x = x * S(x)) ⇒ Unsat (y1 = m * m)
    exfalso; apply hm
    refine ⟨m * m, ?_⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
    rw [Nat.mul_succ]
  · -- 6. ¬(∃y1. x * x = x * S(y1)) ⇒ m = 0 ≤ 7
    cases m with
    | zero => omega
    | succ k =>
      exfalso; apply hm
      exact ⟨k, by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
  · -- 7. ¬(∃y1. ¬(y1 + x = y1 * y1)) ⇒ Unsat (y1 = m + 2 gives (m+2)^2 > 2m+2)
    exfalso; apply hm
    refine ⟨m + 2, ?_⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
    have hsq : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  · -- 8. ¬(∃y1. ¬(∃y2. y1 = S(y2 + x))) ⇒ Unsat (y1 = 0)
    exfalso; apply hm; refine ⟨0, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 9. ¬(∃y1. ¬(∃y2. y1 = S(y2 * x))) ⇒ Unsat (y1 = 0)
    exfalso; apply hm; refine ⟨0, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 10. ¬(∃y1. ¬(∃y2. y1 = y2 + S(x))) ⇒ Unsat (y1 = 0)
    exfalso; apply hm; refine ⟨0, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 11. ¬(∃y1. ¬(∃y2. y1 = y2 * S(x))) ⇒ Sat at x = 0 ≤ 7
    have h0 : Sat (.not (.ex (.not (.ex (.eq y1_2 (.mul y2_2 (.succ x2))))))) 0 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 0 h0; omega
  · -- 12. ¬(∃y1. ¬(∃y2. y1 = x + S(y2))) ⇒ Unsat (y1 = 0)
    exfalso; apply hm; refine ⟨0, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 13. ¬(∃y1. ¬(∃y2. y1 = x * S(y2))) ⇒ Unsat (y1 = 0 when m > 0; wait if m = 0 then y1 = 1!)
    cases m with
    | zero => omega
    | succ k =>
      exfalso; apply hm; refine ⟨0, ?_⟩
      rintro ⟨v2, hv2⟩
      simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 14. ¬(∃y1. ¬(∃y2. x = S(y2 + y1))) ⇒ Unsat (y1 = m)
    exfalso; apply hm; refine ⟨m, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2; omega
  · -- 15. ¬(∃y1. ¬(∃y2. x = S(y2 * y1))) ⇒ Sat at x = 1 ≤ 7 (choose y2 = 0)
    have h1 : Sat (.not (.ex (.not (.ex (.eq x2 (.succ (.mul y2_2 y1_2))))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 1 h1; omega
  · -- 16. ¬(∃y1. ¬(∃y2. x = y2 + S(y1))) ⇒ Unsat (y1 = m)
    exfalso; apply hm; refine ⟨m, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2; omega
  · -- 17. ¬(∃y1. ¬(∃y2. x = y2 * S(y1))) ⇒ Sat at x = 0 ≤ 7
    have h0 : Sat (.not (.ex (.not (.ex (.eq x2 (.mul y2_2 (.succ y1_2))))))) 0 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 0 h0; omega
  · -- 18. ¬(∃y1. ¬(∃y2. x = y1 + S(y2))) ⇒ Unsat (y1 = m)
    exfalso; apply hm; refine ⟨m, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 19. ¬(∃y1. ¬(∃y2. x = y1 * S(y2))) ⇒ Unsat (y1 = m + 1)
    exfalso; apply hm; refine ⟨m + 1, ?_⟩
    rintro ⟨v2, hv2⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
    have : (m + 1) * (v2 + 1) ≥ (m + 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  · -- 20. ¬(∃y1. ¬(∃y2. S(y2) = y1 + x)) ⇒ Sat at x = 1, 2 (multiple!)
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.eq (.succ y2_2) (.add y1_2 x2)))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      exact hv1 ⟨v1 + k - 1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 21. ¬(∃y1. ¬(∃y2. S(y2) = y1 * x)) ⇒ Unsat (y1 = 0)
    exfalso; apply hm; refine ⟨0, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 22. ¬(∃y1. ¬(∃y2. S(y1) = y2 + x)) ⇒ Sat at x = 0, 1 (multiple!)
    have h0 : Sat (.not (.ex (.not (.ex (.eq (.succ y1_2) (.add y2_2 x2)))))) 0 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1 + 1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    have h1 : Sat (.not (.ex (.not (.ex (.eq (.succ y1_2) (.add y2_2 x2)))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    have e0 := huniq 0 h0; have e1 := huniq 1 h1; omega
  · -- 23. ¬(∃y1. ¬(∃y2. S(y1) = y2 * x)) ⇒ Sat at x = 1 ≤ 7
    have h1 : Sat (.not (.ex (.not (.ex (.eq (.succ y1_2) (.mul y2_2 x2)))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1 + 1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 1 h1; omega
  · -- 24. ¬(∃y1. ¬(∃y2. S(x) = y2 + y1)) ⇒ Unsat (y1 = m + 2)
    exfalso; apply hm; refine ⟨m + 2, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2; omega
  · -- 25. ¬(∃y1. ¬(∃y2. S(x) = y2 * y1)) ⇒ Unsat (y1 = 0)
    exfalso; apply hm; refine ⟨0, ?_⟩
    rintro ⟨v2, hv2⟩; simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv2
  · -- 26. ¬(∃y1. ¬(∃y2. ¬(y1 = y2 * x))) ⇒ Sat at x = 1, 2 (multiple!)
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.not (.eq y1_2 (.mul y2_2 x2))))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      exact hv1 ⟨v1 + 1, by
        simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
        have : (v1 + 1) * k ≥ (v1 + 1) * 1 := Nat.mul_le_mul_left _ hk
        omega⟩
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 27. ¬(∃y1. ¬(∃y2. ¬(x = y2 * y1))) ⇒ Sat at x = 1, 2 (multiple!)
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.not (.eq x2 (.mul y2_2 y1_2))))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      exact hv1 ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 28. ¬(∃y1. ∃y2. x = y2 * S(S(y1))) ⇒ Sat at x = 1 ≤ 7
    have h1 : Sat (.not (.ex (.ex (.eq x2 (.mul y2_2 (.succ (.succ y1_2))))))) 1 := by
      rintro ⟨v1, v2, hv⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv
      have := Nat.eq_one_of_mul_eq_one_left hv.symm; omega
    have := huniq 1 h1; omega
  · -- 29. ¬(∃y1. ∃y2. x = y2 * (y2 + y1)) ⇒ Unsat (y2 = 0 if m = 0, else y2 = 1, y1 = m - 1)
    exfalso; apply hm
    cases m with
    | zero => exact ⟨0, 0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact ⟨k, 1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 30. ¬(∃y1. ∃y2. x = y2 * (y1 + y1)) ⇒ Sat at x = 1 ≤ 7
    have h1 : Sat (.not (.ex (.ex (.eq x2 (.mul y2_2 (.add y1_2 y1_2)))))) 1 := by
      rintro ⟨v1, v2, hv⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv
      have := Nat.eq_one_of_mul_eq_one_left hv.symm; omega
    have := huniq 1 h1; omega
  · -- 31. ¬(∃y1. ∃y2. x = y1 * S(S(y2))) ⇒ Sat at x = 1 ≤ 7
    have h1 : Sat (.not (.ex (.ex (.eq x2 (.mul y1_2 (.succ (.succ y2_2))))))) 1 := by
      rintro ⟨v1, v2, hv⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv
      have := Nat.eq_one_of_mul_eq_one_left hv.symm; omega
    have := huniq 1 h1; omega
  · -- 32. ¬(∃y1. ∃y2. x = y1 * (y2 + y2)) ⇒ Sat at x = 1 ≤ 7
    have h1 : Sat (.not (.ex (.ex (.eq x2 (.mul y1_2 (.add y2_2 y2_2)))))) 1 := by
      rintro ⟨v1, v2, hv⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hv
      have := Nat.eq_one_of_mul_eq_one_left hv.symm; omega
    have := huniq 1 h1; omega
  · -- 33. ¬(∃y1. ∃y2. x = y1 * (y2 + y1)) ⇒ Unsat (y1 = 0 if m = 0, else y1 = 1, y2 = m - 1)
    exfalso; apply hm
    cases m with
    | zero => exact ⟨0, 0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    | succ k => exact ⟨1, k, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 34. ¬(∃y1. ∃y2. S(S(x)) = y2 * y1) ⇒ Unsat (y1 = m + 2, y2 = 1)
    exfalso; apply hm
    exact ⟨m + 2, 1, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 35. ¬(∃y1. ∃y2. y2 + y1 = x * x) ⇒ Unsat (y1 = m * m, y2 = 0)
    exfalso; apply hm
    exact ⟨m * m, 0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 36. ¬(∃y1. ∃y2. y2 + x = y1 * y1) ⇒ Unsat (y1 = m, y2 = m * (m - 1))
    exfalso; apply hm
    cases m with
    | zero => exact ⟨0, 0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    | succ k =>
      refine ⟨k + 1, (k + 1) * k, ?_⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
      rw [Nat.mul_succ]
  · -- 37. ¬(∃y1. ∃y2. y1 + x = y2 * y2) ⇒ Unsat (y2 = m, y1 = m * (m - 1))
    exfalso; apply hm
    cases m with
    | zero => exact ⟨0, 0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
    | succ k =>
      refine ⟨(k + 1) * k, k + 1, ?_⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
      rw [Nat.mul_succ]
  · -- 38. ¬(∃y1. ∃y2. 0 = x ∧ y2 = y1) ⇒ Sat at x = 1, 2 (multiple!)
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.ex (.and (.eq .zero x2) (.eq y2_2 y1_2))))) k := by
      intro k hk; rintro ⟨_, _, h0, _⟩
      simp [x2, Formula.eval, Term.eval, extendEnv] at h0; omega
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 39. ¬(∃y1. 0 = y1 ∧ ∃y2. y2 = x) ⇒ Unsat (y1 = 0, y2 = m)
    exfalso; apply hm
    exact ⟨0, rfl, m, by simp [x2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 40. ¬(∃y1. 0 = x ∧ ∃y2. y2 = y1) ⇒ Sat at x = 1, 2 (multiple!)
    have hsat : ∀ k ≥ 1, Sat (.not (.ex (.and (.eq .zero x1) (.ex (.eq y2_2 y1_2))))) k := by
      intro k hk; rintro ⟨_, h0, _⟩
      simp [x1, Formula.eval, Term.eval, extendEnv] at h0; omega
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · -- 41. ¬(∃y1. y1 = x ∧ ∃y2. 0 = y2) ⇒ Unsat (y1 = m, y2 = 0)
    exfalso; apply hm
    exact ⟨m, rfl, 0, by simp [y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 42. ¬(∃y1. y1 = x ∧ ∃y2. y2 = y1) ⇒ Unsat (y1 = m, y2 = m)
    exfalso; apply hm
    exact ⟨m, rfl, m, by simp [y1_2, y2_2, Formula.eval, Term.eval, extendEnv]⟩
  · -- 43. ¬(∃y1. y1 = x ∧ ∃y2. y2 = x) ⇒ Unsat (y1 = m, y2 = m)
    exfalso; apply hm
    exact ⟨m, rfl, m, by simp [x2, y2_2, Formula.eval, Term.eval, extendEnv]⟩

end RayoFOA
