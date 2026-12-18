import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size11.Chunk1

/-!
# Size 11 — Chunk 3 (`not_ex_exs`, 30 holdouts)

Each `¬(∃y1. ∃y2. ...)` holdout is discharged in 1–3 lines by exhibiting
a `(y1, y2)` witness (proving Unsat) or showing `Sat φ 0` (so `m = 0 ≤ 9`).
-/

namespace RayoFOA

private def s11_c3_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.var 0) (.add (.var 1) (.var 2))))))),
    (.not (.ex (.ex (.eq (.succ (.var 1)) (.mul (.var 1) (.add (.var 0) (.var 2))))))),
    (.not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 2))))))),
    (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 2))))))),
    (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.var 1))))))),
    (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.succ (.mul (.var 1) (.var 1))))))),
    (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.succ (.var 1))))))),
    (.not (.ex (.ex (.eq (.add (.var 1) (.var 1)) (.succ (.add (.var 0) (.var 2))))))),
    (.not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.succ (.add (.var 0) (.var 2))))))),
    (.not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.mul (.var 2) (.succ (.var 0))))))),
    (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.mul (.var 0) (.var 0))))))),
    (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.succ (.var 0))))))),
    (.not (.ex (.ex (.not (.eq .zero (.mul (.var 0) (.mul (.var 1) (.var 2)))))))),
    (.not (.ex (.ex (.not (.eq .zero (.mul (.var 1) (.mul (.var 0) (.var 2)))))))),
    (.not (.ex (.ex (.not (.eq .zero (.mul (.var 2) (.add (.var 0) (.var 1)))))))),
    (.not (.ex (.ex (.not (.eq .zero (.mul (.var 2) (.mul (.var 0) (.var 1)))))))),
    (.not (.ex (.ex (.not (.eq (.var 0) (.add (.var 0) (.mul (.var 1) (.var 2)))))))),
    (.not (.ex (.ex (.not (.eq (.var 1) (.add (.var 1) (.mul (.var 0) (.var 2)))))))),
    (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))),
    (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))),
    (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1)))))))),
    (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))),
    (.not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))))),
    (.not (.ex (.ex (.ex (.eq (.var 3) (.mul (.var 0) (.add (.var 1) (.var 2)))))))),
    (.not (.ex (.ex (.ex (.eq (.var 3) (.mul (.var 1) (.add (.var 0) (.var 2)))))))),
    (.not (.ex (.ex (.ex (.eq (.var 3) (.mul (.var 2) (.add (.var 0) (.var 1)))))))),
    (.not (.ex (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 0) (.succ (.var 2))))))),
    (.not (.ex (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 2) (.succ (.var 0))))))),
    (.not (.ex (.ex (.and (.eq (.var 0) (.var 1)) (.not (.eq (.var 0) (.var 2))))))),
    (.not (.ex (.ex (.and (.eq (.var 0) (.var 2)) (.eq (.var 0) (.succ (.var 1))))))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
private theorem s11_c3_rfl :
    holdouts11 (wrapNotGen (wrapExGen (wrapExGen (enumPrunedFormulas 2 8)))) = s11_c3_list := rfl

theorem s11_chunk3_bound :
    ∀ φ ∈ holdouts11 (wrapNotGen (wrapExGen (wrapExGen (enumPrunedFormulas 2 8)))),
      ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c3_rfl]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [s11_c3_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. ¬∃y1 y2. S(y2) = y2 * (y1 + x) ⇒ Sat at x = 3 ≤ 9 (or Unsat for m ≤ 2; wait: if m ≥ 3, y2 = 0 fails, y2 ≥ 1 ⇒ y2*(y1+m) ≥ 3*y2 > y2+1! So Sat at x = 3 ≤ 9!)
    have h3 : Sat (.not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.var 0) (.add (.var 1) (.var 2))))))) 3 := by
      rintro ⟨y1, y2, hy⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      cases y2 with
      | zero => simp at hy
      | succ y2' =>
        have : (y2' + 1) * 3 ≤ (y2' + 1) * (y1 + 3) := Nat.mul_le_mul_left _ (by omega)
        omega
    have := huniq 3 h3; omega
  · -- 2. ¬∃y1 y2. S(y1) = y1 * (y2 + x) ⇒ Sat at x = 3 ≤ 9
    have h3 : Sat (.not (.ex (.ex (.eq (.succ (.var 1)) (.mul (.var 1) (.add (.var 0) (.var 2))))))) 3 := by
      rintro ⟨y1, y2, hy⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      cases y1 with
      | zero => simp at hy
      | succ y1' =>
        have : (y1' + 1) * 3 ≤ (y1' + 1) * (y2 + 3) := Nat.mul_le_mul_left _ (by omega)
        omega
    have := huniq 3 h3; omega
  · -- 3. ¬∃y1 y2. y2 + y2 = S(y1 + x) ⇒ Unsat (y1 = m + 1, y2 = m + 1)
    exfalso; exact hm ⟨m + 1, m + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 4. ¬∃y1 y2. y2 * y2 = S(y1 + x) ⇒ Unsat (y2 = m + 1, y1 = (m + 1)*(m + 1) - m - 1)
    exfalso; refine hm ⟨m * m + m, m + 1, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  · -- 5. ¬∃y1 y2. y2 * y2 = x * S(y1) ⇒ Unsat (y1 = m - 1 if m ≥ 1, y2 = m; if m = 0, y1 = 0, y2 = 0)
    exfalso; cases m with
    | zero => exact hm ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ m' => exact hm ⟨m', m' + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 6. ¬∃y1 y2. y2 + x = S(y1 * y1) ⇒ Unsat (y1 = m, y2 = m * m + 1 - m)
    exfalso; refine hm ⟨m, m * m + 1 - m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have := Nat.le_mul_self m; omega
  · -- 7. ¬∃y1 y2. y2 + x = y1 * S(y1) ⇒ Unsat (y1 = m, y2 = m * m)
    exfalso; refine hm ⟨m, m * m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_succ]
  · -- 8. ¬∃y1 y2. y1 + y1 = S(y2 + x) ⇒ Unsat (y1 = m + 1, y2 = m + 1)
    exfalso; exact hm ⟨m + 1, m + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 9. ¬∃y1 y2. y1 * y1 = S(y2 + x) ⇒ Unsat (y1 = m + 1, y2 = m * m + m)
    exfalso; refine hm ⟨m + 1, m * m + m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  · -- 10. ¬∃y1 y2. y1 * y1 = x * S(y2) ⇒ Unsat
    exfalso; cases m with
    | zero => exact hm ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | succ m' => exact hm ⟨m' + 1, m', by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 11. ¬∃y1 y2. y1 + x = S(y2 * y2) ⇒ Unsat (y2 = m, y1 = m*m + 1 - m)
    exfalso; refine hm ⟨m * m + 1 - m, m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have := Nat.le_mul_self m; omega
  · -- 12. ¬∃y1 y2. y1 + x = y2 * S(y2) ⇒ Unsat (y2 = m, y1 = m*m)
    exfalso; refine hm ⟨m * m, m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_succ]
  · -- 13..23: ¬∃y1 y2. ¬(...) ⇒ Sat at x = 0 ≤ 9!
    have h0 : Sat (.not (.ex (.ex (.not (.eq .zero (.mul (.var 0) (.mul (.var 1) (.var 2)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq .zero (.mul (.var 1) (.mul (.var 0) (.var 2)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq .zero (.mul (.var 2) (.add (.var 0) (.var 1)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq .zero (.mul (.var 2) (.mul (.var 0) (.var 1)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.var 0) (.add (.var 0) (.mul (.var 1) (.var 2)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.var 1) (.add (.var 1) (.mul (.var 0) (.var 2)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · have h0 : Sat (.not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))))) 0 := by
      rintro ⟨y1, y2, hy⟩; exact hy (by simp [Formula.eval, Term.eval, extendEnv])
    have := huniq 0 h0; omega
  · -- 24..26: ¬∃y1 y2 y3. x = y_a * (y_b + y_c) ⇒ Unsat (y_a = m, y_b = 1, y_c = 0)
    exfalso; exact hm ⟨1, 0, m, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exfalso; exact hm ⟨1, m, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exfalso; exact hm ⟨m, 1, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 27. ¬∃y1 y2. (y2 = y1 ∧ y2 = S(x)) ⇒ Unsat (y1 = m + 1, y2 = m + 1)
    exfalso; exact hm ⟨m + 1, m + 1, rfl, rfl⟩
  · -- 28. ¬∃y1 y2. (y2 = y1 ∧ x = S(y2)) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.ex (.and (.eq (.var 0) (.var 1)) (.eq (.var 2) (.succ (.var 0))))))) 0 := by
      rintro ⟨y1, y2, _, h2⟩; simp [Formula.eval, Term.eval, extendEnv] at h2
    have := huniq 0 h0; omega
  · -- 29. ¬∃y1 y2. (y2 = y1 ∧ ¬(y2 = x)) ⇒ Unsat (y1 = m + 1, y2 = m + 1)
    exfalso; exact hm ⟨m + 1, m + 1, rfl, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 30. ¬∃y1 y2. (y2 = x ∧ y2 = S(y1)) ⇒ Sat at x = 0 ≤ 9
    have h0 : Sat (.not (.ex (.ex (.and (.eq (.var 0) (.var 2)) (.eq (.var 0) (.succ (.var 1))))))) 0 := by
      rintro ⟨y1, y2, h1, h2⟩; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
    have := huniq 0 h0; omega

end RayoFOA
