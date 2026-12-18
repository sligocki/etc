import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size11.Chunk1

/-!
# Size 11 — Chunk 5 (`ex_not_exs`, 39 holdouts)

Each `∃y1. ¬(∃y2. ...)` holdout is discharged in 1–3 lines (either `Sat φ 0` /
`Sat φ 1` / `Sat φ 2` so `m ≤ 9`, or Unsat by direct witness).
-/

namespace RayoFOA

private def s11_c5_list : List (Formula 0) :=
  [ (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.var 2)))))))),
    (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 1) (.succ (.var 2))))))),
    (.ex (.not (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 2) (.succ (.var 1))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 0) (.add (.var 1) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.add (.var 1) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 0) (.mul (.var 1) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 1) (.add (.var 0) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 1) (.mul (.var 0) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 3)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 3) (.add (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 3) (.add (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 3) (.mul (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 0) (.add (.var 1) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 0) (.add (.var 1) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 0) (.mul (.var 1) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 1) (.add (.var 0) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 1) (.add (.var 0) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 1) (.mul (.var 0) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 2) (.add (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 2) (.add (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 2) (.mul (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 3)) (.add (.var 1) (.var 2))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))),
    (.ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 3))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))))),
    (.ex (.not (.ex (.ex (.eq (.add (.var 2) (.var 3)) (.mul (.var 0) (.var 1))))))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
private theorem s11_c5_rfl :
    holdouts11 (wrapExGen (wrapNotGen (wrapExGen (enumPrunedFormulas 2 8)))) = s11_c5_list := rfl

theorem s11_chunk5_bound :
    ∀ φ ∈ holdouts11 (wrapExGen (wrapNotGen (wrapExGen (enumPrunedFormulas 2 8)))),
      ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c5_rfl]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [s11_c5_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. ∃y1. ¬∃y2. y2 + y1 = S(S(S(x))) ⇒ Sat at x = 0 (y1 = 4)
    have h0 : Sat (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.var 2)))))))) 0 :=
      ⟨4, by rintro ⟨y2, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 0 h0; omega
  · -- 2. ∃y1. ¬∃y2. y2 + y1 = y1 * S(x) ⇒ Unsat (y2 = y1 * m)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨y1 * m, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_succ]⟩
  · -- 3. ∃y1. ¬∃y2. y2 + x = x * S(y1) ⇒ Unsat (y2 = m * y1)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨m * y1, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_succ]⟩
  · -- 4. ∃y1. ¬∃y2 y3. y1 = y3 + (y2 + x) ⇒ Sat at x = 1 (y1 = 0)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 0) (.add (.var 1) (.var 3)))))))) 1 :=
      ⟨0, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 1 h1; omega
  · -- 5. ∃y1. ¬∃y2 y3. y1 = y3 * (y2 + x) ⇒ Sat at x = 2 (y1 = 1)
    have h2 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.add (.var 1) (.var 3)))))))) 2 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_left hy.symm; omega⟩
    have := huniq 2 h2; omega
  · -- 6. ∃y1. ¬∃y2 y3. y1 = y3 + (y2 * x) ⇒ Unsat (y2 = 0, y3 = y1)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨0, y1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 7. ∃y1. ¬∃y2 y3. y1 = y3 * (y2 * x) ⇒ Sat at x = 2 (y1 = 1)
    have h2 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))))))) 2 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have h := Nat.eq_one_of_mul_eq_one_left hy.symm
             have := Nat.eq_one_of_mul_eq_one_left h; omega⟩
    have := huniq 2 h2; omega
  · -- 8. ∃y1. ¬∃y2 y3. y1 = y2 + (y3 + x) ⇒ Sat at x = 1 (y1 = 0)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 1) (.add (.var 0) (.var 3)))))))) 1 :=
      ⟨0, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 1 h1; omega
  · -- 9. ∃y1. ¬∃y2 y3. y1 = y2 * (y3 + x) ⇒ Sat at x = 2 (y1 = 1)
    have h2 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 3)))))))) 2 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_left hy.symm; omega⟩
    have := huniq 2 h2; omega
  · -- 10. ∃y1. ¬∃y2 y3. y1 = y2 + (y3 * x) ⇒ Unsat (y2 = y1, y3 = 0)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨y1, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 11. ∃y1. ¬∃y2 y3. y1 = y2 * (y3 * x) ⇒ Sat at x = 2 (y1 = 1)
    have h2 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 3)))))))) 2 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have h := Nat.eq_one_of_mul_eq_one_left hy.symm
             have := Nat.eq_one_of_mul_eq_one_left h; omega⟩
    have := huniq 2 h2; omega
  · -- 12. ∃y1. ¬∃y2 y3. y1 = x + (y3 + y2) ⇒ Sat at x = 1 (y1 = 0)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 3) (.add (.var 0) (.var 1)))))))) 1 :=
      ⟨0, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega⟩
    have := huniq 1 h1; omega
  · -- 13. ∃y1. ¬∃y2 y3. y1 = x * (y3 + y2) ⇒ Sat at x = 2 (y1 = 1)
    have h2 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 3) (.add (.var 0) (.var 1)))))))) 2 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_right hy.symm; omega⟩
    have := huniq 2 h2; omega
  · -- 14. ∃y1. ¬∃y2 y3. y1 = x + (y3 * y2) ⇒ Sat at x = 1 (y1 = 0)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.add (.var 3) (.mul (.var 0) (.var 1)))))))) 1 :=
      ⟨0, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega⟩
    have := huniq 1 h1; omega
  · -- 15. ∃y1. ¬∃y2 y3. y1 = x * (y3 * y2) ⇒ Sat at x = 2 (y1 = 1)
    have h2 : Sat (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 1)))))))) 2 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_right hy.symm; omega⟩
    have := huniq 2 h2; omega
  · -- 16. ∃y1. ¬∃y2 y3. x = y3 + (y2 + y1) ⇒ Sat at x = 0 (y1 = 1)
    have h0 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 0) (.add (.var 1) (.var 2)))))))) 0 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 0 h0; omega
  · -- 17. ∃y1. ¬∃y2 y3. x = y3 * (y2 + y1) ⇒ Sat at x = 1 (y1 = 2)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 0) (.add (.var 1) (.var 2)))))))) 1 :=
      ⟨2, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_left hy.symm; omega⟩
    have := huniq 1 h1; omega
  · -- 18. ∃y1. ¬∃y2 y3. x = y3 + (y2 * y1) ⇒ Unsat (y2 = 0, y3 = m)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨0, m, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 19. ∃y1. ¬∃y2 y3. x = y3 * (y2 * y1) ⇒ Sat at x = 1 (y1 = 2)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))) 1 :=
      ⟨2, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have h := Nat.eq_one_of_mul_eq_one_left hy.symm
             have := Nat.eq_one_of_mul_eq_one_left h; omega⟩
    have := huniq 1 h1; omega
  · -- 20. ∃y1. ¬∃y2 y3. x = y2 + (y3 + y1) ⇒ Sat at x = 0 (y1 = 1)
    have h0 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 1) (.add (.var 0) (.var 2)))))))) 0 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 0 h0; omega
  · -- 21. ∃y1. ¬∃y2 y3. x = y2 * (y3 + y1) ⇒ Sat at x = 1 (y1 = 2)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 1) (.add (.var 0) (.var 2)))))))) 1 :=
      ⟨2, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_left hy.symm; omega⟩
    have := huniq 1 h1; omega
  · -- 22. ∃y1. ¬∃y2 y3. x = y2 + (y3 * y1) ⇒ Unsat (y2 = m, y3 = 0)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨m, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 23. ∃y1. ¬∃y2 y3. x = y2 * (y3 * y1) ⇒ Sat at x = 1 (y1 = 2)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))) 1 :=
      ⟨2, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have h := Nat.eq_one_of_mul_eq_one_left hy.symm
             have := Nat.eq_one_of_mul_eq_one_left h; omega⟩
    have := huniq 1 h1; omega
  · -- 24. ∃y1. ¬∃y2 y3. x = y1 + (y3 + y2) ⇒ Sat at x = 0 (y1 = 1)
    have h0 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 2) (.add (.var 0) (.var 1)))))))) 0 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega⟩
    have := huniq 0 h0; omega
  · -- 25. ∃y1. ¬∃y2 y3. x = y1 * (y3 + y2) ⇒ Sat at x = 1 (y1 = 2)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 2) (.add (.var 0) (.var 1)))))))) 1 :=
      ⟨2, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_right hy.symm; omega⟩
    have := huniq 1 h1; omega
  · -- 26. ∃y1. ¬∃y2 y3. x = y1 + (y3 * y2) ⇒ Sat at x = 0 (y1 = 1)
    have h0 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.add (.var 2) (.mul (.var 0) (.var 1)))))))) 0 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy; omega⟩
    have := huniq 0 h0; omega
  · -- 27. ∃y1. ¬∃y2 y3. x = y1 * (y3 * y2) ⇒ Sat at x = 1 (y1 = 2)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))) 1 :=
      ⟨2, by rintro ⟨y2, y3, hy⟩; simp only [Formula.eval, Term.eval, extendEnv] at hy
             have := Nat.eq_one_of_mul_eq_one_right hy.symm; omega⟩
    have := huniq 1 h1; omega
  · -- 28. ∃y1. ¬∃y2 y3. y3 + y2 = y1 + x ⇒ Unsat (y2 = m, y3 = y1)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨m, y1, rfl⟩
  · -- 29. ∃y1. ¬∃y2 y3. y3 + y2 = y1 * x ⇒ Unsat (y2 = 0, y3 = y1 * m)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨0, y1 * m, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 30. ∃y1. ¬∃y2 y3. y3 * y2 = y1 * x ⇒ Unsat (y2 = m, y3 = y1)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨m, y1, rfl⟩
  · -- 31. ∃y1. ¬∃y2 y3. y3 + y1 = y2 + x ⇒ Unsat (y2 = y1, y3 = m)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨y1, m, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 32. ∃y1. ¬∃y2 y3. y3 + y1 = y2 * x ⇒ Sat at x = 0 (y1 = 1)
    have h0 : Sat (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))) 0 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 0 h0; omega
  · -- 33. ∃y1. ¬∃y2 y3. y3 * y1 = y2 * x ⇒ Unsat (y2 = 0, y3 = 0)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 34. ∃y1. ¬∃y2 y3. y3 + x = y2 + y1 ⇒ Unsat (y2 = m, y3 = y1)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨m, y1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
  · -- 35. ∃y1. ¬∃y2 y3. y3 + x = y2 * y1 ⇒ Unsat (y2 = m, y3 = m * y1 - m? No: if y1 = 0, Sat at x = 1!)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))) 1 :=
      ⟨0, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 1 h1; omega
  · -- 36. ∃y1. ¬∃y2 y3. y3 * x = y2 * y1 ⇒ Unsat (y2 = 0, y3 = 0)
    exfalso; obtain ⟨y1, hy1⟩ := hm; exact hy1 ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · -- 37. ∃y1. ¬∃y2 y3. y2 + y1 = y3 * x ⇒ Sat at x = 0 (y1 = 1)
    have h0 : Sat (.ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 3))))))) 0 :=
      ⟨1, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 0 h0; omega
  · -- 38. ∃y1. ¬∃y2 y3. y2 + x = y3 * y1 ⇒ Sat at x = 1 (y1 = 0)
    have h1 : Sat (.ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))))) 1 :=
      ⟨0, by rintro ⟨y2, y3, hy⟩; simp [Formula.eval, Term.eval, extendEnv] at hy⟩
    have := huniq 1 h1; omega
  · -- 39. ∃y1. ¬∃y2 y3. y1 + x = y3 * y2 ⇒ Unsat (y2 = 1, y3 = y1 + m)
    exfalso; obtain ⟨y1, hy1⟩ := hm
    exact hy1 ⟨1, y1 + m, by simp [Formula.eval, Term.eval, extendEnv]⟩

end RayoFOA
