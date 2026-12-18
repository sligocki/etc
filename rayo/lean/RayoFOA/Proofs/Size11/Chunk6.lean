import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size11.Chunk1

/-!
# Size 11 — Chunk 6 (`ex_not_ands_4`, `ex_ex_eqs_1`, `ex_ands_4`, `ands_4`)

13 holdouts across 4 small sub-slices.
-/

namespace RayoFOA

private def s11_c6_exNotAnd4_list : List (Formula 0) :=
  [ (.ex (.not (.and (.ex (.eq (.var 0) (.var 1))) (.ex (.eq (.var 0) (.var 2)))))) ]

private def s11_c6_exExEq1_list : List (Formula 0) :=
  [ (.ex (.ex (.eq (.var 1) (.succ (.succ (.succ (.succ (.add (.var 0) (.var 2))))))))),
    (.ex (.ex (.eq (.var 1) (.succ (.succ (.succ (.succ (.mul (.var 0) (.var 2))))))))),
    (.ex (.ex (.eq (.var 1) (.mul (.succ (.succ (.var 0))) (.succ (.succ (.var 2))))))) ]

private def s11_c6_exAnd4_list : List (Formula 0) :=
  [ (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.var 1) (.succ (.succ (.var 0)))))),
    (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.var 1) (.mul (.var 0) (.var 0))))),
    (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.succ (.var 0)) (.succ (.var 1))))),
    (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 1) (.succ (.var 0)))))),
    (.ex (.and (.not (.eq .zero (.var 0))) (.eq (.var 1) (.add (.var 0) (.var 1))))),
    (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.succ (.var 0)) (.succ (.var 1))))) ]

private def s11_c6_and4_list : List (Formula 0) :=
  [ (.and (.not (.eq .zero (.var 0))) (.not (.ex (.eq (.var 1) (.succ (.var 0)))))),
    (.and (.not (.eq .zero (.var 0))) (.ex (.eq .zero (.add (.var 0) (.var 1))))),
    (.and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1))))) ]

set_option maxRecDepth 65536 in
private theorem s11_c6_exNotAnd4_rfl :
    holdouts11 (wrapExGen (wrapNotGen (andsAt 1 8 4))) = s11_c6_exNotAnd4_list := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem s11_c6_exExEq1_rfl :
    holdouts11 (wrapExGen (wrapExGen (eqsAt 2 8 1))) = s11_c6_exExEq1_list := rfl

set_option maxRecDepth 65536 in
private theorem s11_c6_exAnd4_rfl :
    holdouts11 (wrapExGen (andsAt 1 9 4)) = s11_c6_exAnd4_list := rfl

set_option maxRecDepth 65536 in
private theorem s11_c6_and4_rfl :
    holdouts11 (andsAt 0 10 4) = s11_c6_and4_list := rfl

theorem s11_chunk6_exNotAnd4_bound :
    ∀ φ ∈ holdouts11 (wrapExGen (wrapNotGen (andsAt 1 8 4))), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c6_exNotAnd4_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s11_c6_exNotAnd4_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  subst hφ
  exfalso; obtain ⟨y1, hy1⟩ := hm
  exact hy1 ⟨⟨y1, rfl⟩, ⟨m, rfl⟩⟩

theorem s11_chunk6_exExEq1_bound :
    ∀ φ ∈ holdouts11 (wrapExGen (wrapExGen (eqsAt 2 8 1))), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c6_exExEq1_rfl]
  intro φ hφ m ⟨_, huniq⟩
  simp only [s11_c6_exExEq1_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · have e0 := huniq 0 ⟨4, 0, rfl⟩; omega
  · have e0 := huniq 0 ⟨4, 0, rfl⟩; omega
  · have e0 := huniq 0 ⟨4, 0, rfl⟩; omega

theorem s11_chunk6_exAnd4_bound :
    ∀ φ ∈ holdouts11 (wrapExGen (andsAt 1 9 4)), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c6_exAnd4_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s11_c6_exAnd4_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; obtain ⟨y, h1, h2⟩ := hm; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exfalso; obtain ⟨y, h1, h2⟩ := hm
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hsq : y * y = y + 1 := by omega
    cases y with
    | zero => simp at hsq
    | succ y' =>
      cases y' with
      | zero => simp at hsq
      | succ y'' =>
        have : (y'' + 1 + 1) * (y'' + 1 + 1) ≥ 2 * (y'' + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
  · exfalso; obtain ⟨y, h1, h2⟩ := hm; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exfalso; obtain ⟨y, h1, h2⟩ := hm; exact h2 h1
  · exfalso; obtain ⟨y, h1, h2⟩ := hm; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exfalso; obtain ⟨y, h1, h2⟩ := hm; simp [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

theorem s11_chunk6_and4_bound :
    ∀ φ ∈ holdouts11 (andsAt 0 10 4), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c6_and4_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s11_c6_and4_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exfalso; rcases hm with ⟨h1, h2⟩
    cases m with
    | zero => exact h1 rfl
    | succ m' => exact h2 ⟨m', rfl⟩
  · exfalso; rcases hm with ⟨h1, y, hy⟩
    simp [Formula.eval, Term.eval, extendEnv] at h1 hy; omega
  · exfalso; rcases hm with ⟨h1, y, hy⟩
    simp [Formula.eval, Term.eval, extendEnv] at h1 hy; omega

end RayoFOA
