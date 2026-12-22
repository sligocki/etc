import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 8: `ex(ex(not(...)))`

Uses a fast, memory-light pipeline `dsFast8` (omitting `evalDecider 10 18`,
which is exponential on 4-variable formulas) with `Elab.async false` and
source-level LHS splitting. All 8 holdouts (in `exExNot_ex_eq_3`) are
discharged via `y3 = B` identities. 0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast8 : List Decider :=
  [ pnfDecider
  , higherLinearElimDecider
  , evalDecider 2 3
  , polyQFDecider
  , univInstDecider
  , innerExTautDecider
  , conjDecider 18
  , conjSubstDecider
  , conjSubst2Decider
  , unitSuccDecider
  , bivModDecider
  , multiVarModDecider
  , higherDecider
  , higherExtDecider
  , exNotExDecider
  , paramWitnessDecider
  , exExPosDecider
  , exExPosXSplitDecider
  , polyPosDecider
  , evalExactDecider 3 12 18
  ]

private def holdoutsFast8 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast8 .both 18 l

private theorem holdoutsFast8_append (l1 l2 : List (Formula 0)) :
    holdoutsFast8 (l1 ++ l2) = holdoutsFast8 l1 ++ holdoutsFast8 l2 := by
  simp [holdoutsFast8, holdoutsPipelineSafe, List.filter_append]

private theorem s13WrapEx_append8 {d : Nat} (l1 l2 : List (Formula (d + 1))) :
    s13WrapEx (l1 ++ l2) = s13WrapEx l1 ++ s13WrapEx l2 := by
  simp [s13WrapEx, List.flatMap_append]

private theorem s13WrapNot_append8 {d : Nat} (l1 l2 : List (Formula d)) :
    s13WrapNot (l1 ++ l2) = s13WrapNot l1 ++ s13WrapNot l2 := by
  simp [s13WrapNot, List.flatMap_append]

private theorem bound13_of_fast8_nil {l : List (Formula 0)}
    (h : holdoutsFast8 l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast8 .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast8 .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast8 l := by
        simp only [holdoutsFast8, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast8 .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private def s13EqsLhs2_9 (a : Term 2) : List (Formula 2) :=
  (enumPrunedTerms 2 8).flatMap fun b =>
    if 1 < 8 || a.cmp b == .lt then [.eq a b] else []

private theorem s13_exExNot_eq_1_zero :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsLhs2_9 .zero)))) = [] := by decide +kernel
private theorem s13_exExNot_eq_1_v0 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsLhs2_9 (.var 0))))) = [] := by decide +kernel
private theorem s13_exExNot_eq_1_v1 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsLhs2_9 (.var 1))))) = [] := by decide +kernel
private theorem s13_exExNot_eq_1_v2 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsLhs2_9 (.var 2))))) = [] := by decide +kernel

private theorem enumPrunedTerms_2_1_8 :
    enumPrunedTerms 2 1 = [.zero, .var 0, .var 1, .var 2] := rfl

private theorem s13_exExNot_eq_1_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 1)))) = [] := by
  have heq : s13EqsAt 2 9 1 =
      s13EqsLhs2_9 .zero ++ (s13EqsLhs2_9 (.var 0) ++ (s13EqsLhs2_9 (.var 1) ++ s13EqsLhs2_9 (.var 2))) := by
    simp only [s13EqsAt, enumPrunedTerms_2_1_8, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs2_9]
  rw [heq]
  simp only [s13WrapNot_append8, s13WrapEx_append8, holdoutsFast8_append,
    s13_exExNot_eq_1_zero, s13_exExNot_eq_1_v0, s13_exExNot_eq_1_v1, s13_exExNot_eq_1_v2,
    List.append_nil]

theorem s13_exExNot_eq_1_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 1))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_eq_1_fast hl hu hp

private theorem s13_exExNot_eq_2_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 2)))) = [] := by decide +kernel
private theorem s13_exExNot_eq_3_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 3)))) = [] := by decide +kernel
private theorem s13_exExNot_eq_4_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 4)))) = [] := by decide +kernel

theorem s13_exExNot_eq_2_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 2))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_eq_2_fast hl hu hp

theorem s13_exExNot_eq_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 3))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_eq_3_fast hl hu hp

theorem s13_exExNot_eq_4_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 9 4))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_eq_4_fast hl hu hp

private def s13EqsLhs3_8 (a : Term 3) : List (Formula 3) :=
  (enumPrunedTerms 3 7).flatMap fun b =>
    if 1 < 7 || a.cmp b == .lt then [.eq a b] else []

private theorem s13_exExNot_ex_eq_1_zero :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs3_8 .zero))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_eq_1_v0 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs3_8 (.var 0)))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_eq_1_v1 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs3_8 (.var 1)))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_eq_1_v2 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs3_8 (.var 2)))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_eq_1_v3 :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs3_8 (.var 3)))))) = [] := by decide +kernel

private theorem enumPrunedTerms_3_1_8 :
    enumPrunedTerms 3 1 = [.zero, .var 0, .var 1, .var 2, .var 3] := rfl

private theorem s13_exExNot_ex_eq_1_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 1))))) = [] := by
  have heq : s13EqsAt 3 8 1 =
      s13EqsLhs3_8 .zero ++ (s13EqsLhs3_8 (.var 0) ++ (s13EqsLhs3_8 (.var 1) ++
      (s13EqsLhs3_8 (.var 2) ++ s13EqsLhs3_8 (.var 3)))) := by
    simp only [s13EqsAt, enumPrunedTerms_3_1_8, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs3_8]
  rw [heq]
  simp only [s13WrapEx_append8, s13WrapNot_append8, holdoutsFast8_append,
    s13_exExNot_ex_eq_1_zero, s13_exExNot_ex_eq_1_v0, s13_exExNot_ex_eq_1_v1,
    s13_exExNot_ex_eq_1_v2, s13_exExNot_ex_eq_1_v3, List.append_nil]

theorem s13_exExNot_ex_eq_1_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 1)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_eq_1_fast hl hu hp

private theorem s13_exExNot_ex_eq_2_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 2))))) = [] := by decide +kernel

theorem s13_exExNot_ex_eq_2_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 2)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_eq_2_fast hl hu hp

private def s13_exExNot_ex_eq_3_list : List (Formula 0) :=
  [ .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.add (.var 2) (.var 3)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 2) (.var 3)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 1) (.var 3)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 3) (.mul (.var 1) (.var 2)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 1) (.var 2)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 3) (.add (.var 1) (.var 2)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 3) (.mul (.var 1) (.var 2)))))))
  ]

private theorem s13_exExNot_ex_eq_3_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 3))))) =
      s13_exExNot_ex_eq_3_list := by decide +kernel

theorem s13_exExNot_ex_eq_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 3)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  by_cases hc : (runPipeline dsFast8 .both 18 φ).bounds .both 18 = true
  · have hv := runPipeline_sound dsFast8 .both 18 φ
    simp only [Verdict.bounds, Bool.and_eq_true] at hc
    exact ⟨fun m hm => Verdict.boundsRayo_sound hv hc.1 m hm,
           fun m hm => Verdict.boundsMayo_sound hv hc.2 m hm⟩
  · have h : φ ∈ holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 3))))) := by
      simp only [holdoutsFast8, holdoutsPipelineSafe, List.mem_filter]
      exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
    rw [s13_exExNot_ex_eq_3_fast] at h
    simp only [s13_exExNot_ex_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨y1 + m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨y1 * m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨y1 * m, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_assoc, Nat.mul_comm m y2]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨m * y1, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_assoc, Nat.mul_comm y1 y2]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨m * y2, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_assoc, Nat.mul_comm y2 y1]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨y2 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_assoc]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨y2 + y1, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
    · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
        hno ⟨y2 * y1, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩

private theorem s13_exExNot_ex_eq_4_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 4))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_not_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (enumPrunedFormulas 3 8)))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_ex_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (enumPrunedFormulas 4 8)))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_and_3_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 3 8 3))))) = [] := by decide +kernel
private theorem s13_exExNot_ex_and_4_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 3 8 4))))) = [] := by decide +kernel
private theorem s13_exExNot_and_3_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13AndsAt 2 9 3)))) = [] := by decide +kernel
private theorem s13_exExNot_and_4_fast :
    holdoutsFast8 (s13WrapEx (s13WrapEx (s13WrapNot (s13AndsAt 2 9 4)))) = [] := by decide +kernel

theorem s13_exExNot_ex_eq_4_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 3 8 4)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_eq_4_fast hl hu hp

theorem s13_exExNot_ex_not_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (enumPrunedFormulas 3 8))))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_not_fast hl hu hp

theorem s13_exExNot_ex_ex_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (enumPrunedFormulas 4 8))))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_ex_fast hl hu hp

theorem s13_exExNot_ex_and_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 3 8 3)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_and_3_fast hl hu hp

theorem s13_exExNot_ex_and_4_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 3 8 4)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_ex_and_4_fast hl hu hp

theorem s13_exExNot_and_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13AndsAt 2 9 3))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_and_3_fast hl hu hp

theorem s13_exExNot_and_4_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapNot (s13AndsAt 2 9 4))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast8_nil s13_exExNot_and_4_fast hl hu hp

end RayoFOA
