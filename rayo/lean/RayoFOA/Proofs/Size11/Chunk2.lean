import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size11.Chunk1

/-!
# Size 11 — Chunk 2 (`not_ex_eqs_3`, `not_ex_nots`, `not_ex_ands_3`, `not_ex_ands_4`)

39 holdouts, each discharged by a short witness or domination (`≤ 9`) proof.
-/

namespace RayoFOA

private def s11_c2_eq3_list : List (Formula 0) :=
  [ (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.succ (.succ (.var 1))))))),
    (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.add (.var 1) (.add (.var 1) (.var 1)))))),
    (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.add (.var 1) (.var 1)))))),
    (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 1) (.var 1)))))),
    (.not (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 0) (.add (.var 0) (.var 1)))))),
    (.not (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 1) (.add (.var 0) (.var 0)))))),
    (.not (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 1) (.mul (.var 0) (.var 1)))))) ]

private def s11_c2_not_list : List (Formula 0) :=
  [ (.not (.ex (.not (.eq (.mul (.var 0) (.var 0)) (.mul (.var 0) (.succ (.var 1))))))),
    (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 0) (.add (.var 0) (.var 2)))))))),
    (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 0) (.mul (.var 0) (.var 2)))))))),
    (.not (.ex (.not (.ex (.eq (.var 1) (.add (.var 2) (.mul (.var 0) (.var 0)))))))),
    (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 0)))))))),
    (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 2) (.add (.var 0) (.var 2)))))))),
    (.not (.ex (.not (.ex (.eq (.var 1) (.add (.var 2) (.mul (.var 0) (.var 2)))))))),
    (.not (.ex (.not (.ex (.eq (.var 2) (.succ (.succ (.mul (.var 0) (.var 1))))))))),
    (.not (.ex (.not (.ex (.eq (.succ (.succ (.var 0))) (.add (.var 1) (.var 2))))))),
    (.not (.ex (.not (.ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.var 2))))))),
    (.not (.ex (.not (.ex (.eq (.succ (.succ (.var 2))) (.add (.var 0) (.var 1))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 2))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 1))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 1))))))),
    (.not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 1)) (.mul (.var 0) (.var 2))))))),
    (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 0))))))),
    (.not (.ex (.not (.ex (.not (.eq (.var 1) (.succ (.mul (.var 0) (.var 2))))))))),
    (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.succ (.var 0))))))))),
    (.not (.ex (.not (.ex (.not (.eq (.var 2) (.succ (.mul (.var 0) (.var 1))))))))),
    (.not (.ex (.not (.ex (.not (.eq (.var 2) (.mul (.var 1) (.succ (.var 0))))))))),
    (.not (.ex (.not (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.var 2))))))),
    (.not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.eq (.var 0) (.var 1))))))) ]

private def s11_c2_and3_list : List (Formula 0) :=
  [ (.not (.ex (.and (.eq (.var 0) (.var 1)) (.not (.ex (.eq (.var 0) (.var 1))))))),
    (.not (.ex (.and (.eq (.var 0) (.var 1)) (.ex (.eq (.var 0) (.succ (.var 1))))))),
    (.not (.ex (.and (.eq (.var 0) (.var 1)) (.ex (.eq (.var 1) (.succ (.var 0))))))),
    (.not (.ex (.and (.eq (.var 0) (.var 1)) (.ex (.not (.eq (.var 0) (.var 1))))))) ]

private def s11_c2_and4_list : List (Formula 0) :=
  [ (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.ex (.eq (.var 0) (.var 1)))))),
    (.not (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.ex (.eq (.var 0) (.var 1)))))),
    (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.ex (.eq (.var 0) (.var 1)))))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem s11_c2_eq3_rfl :
    holdouts11 (wrapNotGen (wrapExGen (eqsAt 1 8 3))) = s11_c2_eq3_list := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
private theorem s11_c2_not_rfl :
    holdouts11 (wrapNotGen (wrapExGen (wrapNotGen (enumPrunedFormulas 1 8)))) = s11_c2_not_list := rfl

set_option maxRecDepth 65536 in
private theorem s11_c2_and3_rfl :
    holdouts11 (wrapNotGen (wrapExGen (andsAt 1 8 3))) = s11_c2_and3_list := rfl

set_option maxRecDepth 65536 in
private theorem s11_c2_and4_rfl :
    holdouts11 (wrapNotGen (wrapExGen (andsAt 1 8 4))) = s11_c2_and4_list := rfl

private theorem mul_sub_self_even (m : Nat) : ∃ y : Nat, m * m = y + (y + m) := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y + n, ?_⟩
    rw [Nat.succ_mul, Nat.mul_succ]; omega

theorem s11_chunk2_eq3_bound :
    ∀ φ ∈ holdouts11 (wrapNotGen (wrapExGen (eqsAt 1 8 3))), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c2_eq3_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s11_c2_eq3_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; exact hm ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exfalso; exact hm ⟨3, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exfalso; exact hm ⟨m + m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exfalso; exact hm ⟨m * m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exfalso; obtain ⟨y, hy⟩ := mul_sub_self_even m
    exact hm ⟨y, by simpa [Formula.eval, Term.eval, extendEnv] using hy⟩
  · exfalso; obtain ⟨y, hy⟩ := mul_sub_self_even m
    exact hm ⟨y, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exfalso; cases m with
    | zero => exact hm ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ m' =>
      refine hm ⟨m', ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      rw [Nat.succ_mul]; omega

theorem s11_chunk2_not_bound :
    ∀ φ ∈ holdouts11 (wrapNotGen (wrapExGen (wrapNotGen (enumPrunedFormulas 1 8)))),
      ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c2_not_rfl]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [s11_c2_not_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · -- 1. ¬∃y1. ¬(y1*y1 = y1*S(x)) ⇒ Unsat (y1 = m + 2)
    exfalso; apply hm; refine ⟨m + 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have hmul : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.mul_add]; omega
    omega
  · -- 2. ¬∃y1. ¬∃y2. y1 = y2*(y2+x) ⇒ y1 = 1 gives m = 0 ≤ 9
    have h1 : ∃ y2, 1 = y2 * (y2 + m) := by
      match Classical.em (∃ y2, 1 = y2 * (y2 + m)) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨1, h⟩ hm
    obtain ⟨y2, hy2⟩ := h1
    have := Nat.eq_one_of_mul_eq_one_right hy2.symm
    have := Nat.eq_one_of_mul_eq_one_left hy2.symm
    omega
  · -- 3. ¬∃y1. ¬∃y2. y1 = y2*(y2*x) ⇒ y1 = 1 gives m = 1 ≤ 9
    have h1 : ∃ y2, 1 = y2 * (y2 * m) := by
      match Classical.em (∃ y2, 1 = y2 * (y2 * m)) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨1, h⟩ hm
    obtain ⟨y2, hy2⟩ := h1
    have h2 := Nat.eq_one_of_mul_eq_one_left hy2.symm
    have := Nat.eq_one_of_mul_eq_one_left h2
    omega
  · -- 4. ¬∃y1. ¬∃y2. y1 = x + y2*y2 ⇒ y1 = 0 gives m = 0 ≤ 9
    have h0 : ∃ y2, 0 = m + y2 * y2 := by
      match Classical.em (∃ y2, 0 = m + y2 * y2) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨0, h⟩ hm
    obtain ⟨y2, hy2⟩ := h0; omega
  · -- 5. ¬∃y1. ¬∃y2. y1 = x*(y2*y2) ⇒ y1 = 1 gives m = 1 ≤ 9
    have h1 : ∃ y2, 1 = m * (y2 * y2) := by
      match Classical.em (∃ y2, 1 = m * (y2 * y2)) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨1, h⟩ hm
    obtain ⟨y2, hy2⟩ := h1
    have := Nat.eq_one_of_mul_eq_one_right hy2.symm; omega
  · -- 6. ¬∃y1. ¬∃y2. y1 = x*(y2+x) ⇒ y1 = 1 gives m = 1 ≤ 9
    have h1 : ∃ y2, 1 = m * (y2 + m) := by
      match Classical.em (∃ y2, 1 = m * (y2 + m)) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨1, h⟩ hm
    obtain ⟨y2, hy2⟩ := h1
    have := Nat.eq_one_of_mul_eq_one_right hy2.symm; omega
  · -- 7. ¬∃y1. ¬∃y2. y1 = x + y2*x ⇒ y1 = 0 gives m = 0 ≤ 9
    have h0 : ∃ y2, 0 = m + y2 * m := by
      match Classical.em (∃ y2, 0 = m + y2 * m) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨0, h⟩ hm
    obtain ⟨y2, hy2⟩ := h0; omega
  · -- 8. ¬∃y1. ¬∃y2. x = S(S(y2*y1)) ⇒ y1 = 0 gives m = 2 ≤ 9
    have h0 : ∃ y2, m = y2 * 0 + 1 + 1 := by
      match Classical.em (∃ y2, m = y2 * 0 + 1 + 1) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨0, h⟩ hm
    obtain ⟨y2, hy2⟩ := h0; simp at hy2; omega
  · -- 9. ¬∃y1. ¬∃y2. S(S(y2)) = y1 + x ⇒ Sat at x = 2 ≤ 9
    have h2 : Sat (.not (.ex (.not (.ex (.eq (.succ (.succ (.var 0))) (.add (.var 1) (.var 2))))))) 2 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 2 h2; omega
  · -- 10. ¬∃y1. ¬∃y2. S(S(y1)) = y2*x ⇒ y1 = 0 gives 2 = y2*m, so m ≤ 2 ≤ 9
    have h0 : ∃ y2, 2 = y2 * m := by
      match Classical.em (∃ y2, 2 = y2 * m) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨0, h⟩ hm
    obtain ⟨y2, hy2⟩ := h0
    cases y2 with
    | zero => simp at hy2
    | succ y2' =>
      have : 1 * m ≤ (y2' + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
  · -- 11. ¬∃y1. ¬∃y2. S(S(x)) = y2 + y1 ⇒ Unsat (y1 = m + 3)
    exfalso; apply hm; refine ⟨m + 3, ?_⟩
    rintro ⟨y2, hy2⟩; simp [Formula.eval, Term.eval, extendEnv] at hy2; omega
  · -- 12. ¬∃y1. ¬∃y2. y2 + y1 = y2*x ⇒ Sat at x = 2 ≤ 9
    have h2 : Sat (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))))) 2 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
    have := huniq 2 h2; omega
  · -- 13. ¬∃y1. ¬∃y2. y2 + y1 = x + x ⇒ Unsat (y1 = m + m + 1)
    exfalso; apply hm; refine ⟨m + m + 1, ?_⟩
    rintro ⟨y2, hy2⟩; simp [Formula.eval, Term.eval, extendEnv] at hy2; omega
  · -- 14. ¬∃y1. ¬∃y2. y2 + y1 = x * x ⇒ Unsat (y1 = m * m + 1)
    exfalso; apply hm; refine ⟨m * m + 1, ?_⟩
    rintro ⟨y2, hy2⟩; simp [Formula.eval, Term.eval, extendEnv] at hy2; omega
  · -- 15. ¬∃y1. ¬∃y2. y2 + x = y1 + y1 ⇒ y1 = 0 gives m = 0 ≤ 9
    have h0 : ∃ y2, y2 + m = 0 + 0 := by
      match Classical.em (∃ y2, y2 + m = 0 + 0) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨0, h⟩ hm
    obtain ⟨y2, hy2⟩ := h0; omega
  · -- 16. ¬∃y1. ¬∃y2. y2 + x = y1 * y1 ⇒ y1 = 0 gives m = 0 ≤ 9
    have h0 : ∃ y2, y2 + m = 0 * 0 := by
      match Classical.em (∃ y2, y2 + m = 0 * 0) with
      | Or.inl h => exact h
      | Or.inr h => exact absurd ⟨0, h⟩ hm
    obtain ⟨y2, hy2⟩ := h0; omega
  · -- 17. ¬∃y1. ¬∃y2. y2 * x = y1 * y1 ⇒ Sat at x = 1 ≤ 9
    have h1 : Sat (.not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1))))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1 * v1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 1 h1; omega
  · -- 18. ¬∃y1. ¬∃y2. y1 + y1 = y2 * x ⇒ Sat at x = 1 ≤ 9
    have h1 : Sat (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 1)) (.mul (.var 0) (.var 2))))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1 + v1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 1 h1; omega
  · -- 19. ¬∃y1. ¬∃y2. y1 + x = y2 * y2 ⇒ Unsat (y1 = m*m + m + 2 ⇒ y1 + m = (m+1)² + 1)
    exfalso; apply hm; refine ⟨m * m + m + 2, ?_⟩
    rintro ⟨y2, hy2⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hsq : (m + 1) * (m + 1) + 1 = y2 * y2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hlt : m + 1 < y2 := by
      match Nat.lt_or_ge (m + 1) y2 with
      | Or.inl hlt => exact hlt
      | Or.inr hle => have := Nat.mul_le_mul hle hle; omega
    have hge : (m + 2) * (m + 2) ≤ y2 * y2 := Nat.mul_le_mul hlt hlt
    have hexp : (m + 2) * (m + 2) = (m + 1) * (m + 1) + 2 * (m + 1) + 1 := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  · -- 20. ¬∃y1. ¬∃y2. ¬(y1 = S(y2 * x)) ⇒ Sat at x = 1 ≤ 9
    have h1 : Sat (.not (.ex (.not (.ex (.not (.eq (.var 1) (.succ (.mul (.var 0) (.var 2))))))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 1 h1; omega
  · -- 21. ¬∃y1. ¬∃y2. ¬(y1 = x * S(y2)) ⇒ Sat at x = 1 ≤ 9
    have h1 : Sat (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.succ (.var 0))))))))) 1 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨v1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 1 h1; omega
  · -- 22. ¬∃y1. ¬∃y2. ¬(x = S(y2 * y1)) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.not (.ex (.not (.eq (.var 2) (.succ (.mul (.var 0) (.var 1))))))))) 0 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    have := huniq 0 h0; omega
  · -- 23. ¬∃y1. ¬∃y2. ¬(x = y1 * S(y2)) ⇒ Sat at x = 1 ≤ 9
    have h1 : Sat (.not (.ex (.not (.ex (.not (.eq (.var 2) (.mul (.var 1) (.succ (.var 0))))))))) 1 := by
      rintro ⟨v1, hv1⟩
      cases v1 with
      | zero => exact hv1 ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ v1' => exact hv1 ⟨1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
    have := huniq 1 h1; omega
  · -- 24. ¬∃y1. ¬∃y2. (y2 = y1 ∧ y2 = x) ⇒ Unsat (y1 = m + 1)
    exfalso; apply hm; refine ⟨m + 1, ?_⟩
    rintro ⟨y2, h1, h2⟩; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- 25. ¬∃y1. ¬(0 = x ∧ ∃y2. y2 = y1) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.eq (.var 0) (.var 1))))))) 0 := by
      rintro ⟨v1, hv1⟩; exact hv1 ⟨rfl, v1, rfl⟩
    have := huniq 0 h0; omega

theorem s11_chunk2_and3_bound :
    ∀ φ ∈ holdouts11 (wrapNotGen (wrapExGen (andsAt 1 8 3))), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c2_and3_rfl]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [s11_c2_and3_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · -- 1. ¬∃y1. (y1 = x ∧ ¬∃y2. y2 = y1) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.and (.eq (.var 0) (.var 1)) (.not (.ex (.eq (.var 0) (.var 1))))))) 0 := by
      rintro ⟨v1, _, hv1⟩; exact hv1 ⟨v1, rfl⟩
    have := huniq 0 h0; omega
  · -- 2. ¬∃y1. (y1 = x ∧ ∃y2. y2 = S(y1)) ⇒ Unsat (y1 = m, y2 = m + 1)
    exfalso; exact hm ⟨m, rfl, m + 1, rfl⟩
  · -- 3. ¬∃y1. (y1 = x ∧ ∃y2. y1 = S(y2)) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.and (.eq (.var 0) (.var 1)) (.ex (.eq (.var 1) (.succ (.var 0))))))) 0 := by
      rintro ⟨v1, h1, v2, h2⟩; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
    have := huniq 0 h0; omega
  · -- 4. ¬∃y1. (y1 = x ∧ ∃y2. ¬(y2 = y1)) ⇒ Unsat (y1 = m, y2 = m + 1)
    exfalso; exact hm ⟨m, rfl, m + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩

theorem s11_chunk2_and4_bound :
    ∀ φ ∈ holdouts11 (wrapNotGen (wrapExGen (andsAt 1 8 4))), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c2_and4_rfl]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [s11_c2_and4_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · -- 1. ¬∃y1. (y1 = S(x) ∧ ∃y2. y2 = y1) ⇒ Unsat (y1 = m + 1, y2 = m + 1)
    exfalso; exact hm ⟨m + 1, rfl, m + 1, rfl⟩
  · -- 2. ¬∃y1. (x = S(y1) ∧ ∃y2. y2 = y1) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.ex (.eq (.var 0) (.var 1)))))) 0 := by
      rintro ⟨v1, h1, _⟩; simp [Formula.eval, Term.eval, extendEnv] at h1
    have := huniq 0 h0; omega
  · -- 3. ¬∃y1. (¬(y1 = x) ∧ ∃y2. y2 = y1) ⇒ Unsat (y1 = m + 1, y2 = m + 1)
    exfalso; exact hm ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv], m + 1, rfl⟩

end RayoFOA
