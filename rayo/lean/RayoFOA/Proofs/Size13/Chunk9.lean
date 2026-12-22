import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 9: `ex(ex(ex(...)))`

Uses a fast, memory-light pipeline `dsFast9` (omitting `evalDecider 10 18`,
which is exponential on 4+ variable formulas) with `Elab.async false` and
source-level LHS splitting. 0 holdouts, 0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast9 : List Decider :=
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

private def holdoutsFast9 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast9 .both 18 l

private theorem holdoutsFast9_append (l1 l2 : List (Formula 0)) :
    holdoutsFast9 (l1 ++ l2) = holdoutsFast9 l1 ++ holdoutsFast9 l2 := by
  simp [holdoutsFast9, holdoutsPipelineSafe, List.filter_append]

private theorem s13WrapEx_append9 {d : Nat} (l1 l2 : List (Formula (d + 1))) :
    s13WrapEx (l1 ++ l2) = s13WrapEx l1 ++ s13WrapEx l2 := by
  simp [s13WrapEx, List.flatMap_append]

private theorem bound13_of_fast9_nil {l : List (Formula 0)}
    (h : holdoutsFast9 l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast9 .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast9 .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast9 l := by
        simp only [holdoutsFast9, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast9 .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private def s13EqsLhs3 (a : Term 3) : List (Formula 3) :=
  (enumPrunedTerms 3 8).flatMap fun b =>
    if 1 < 8 || a.cmp b == .lt then [.eq a b] else []

private theorem s13_exExEx_eq_1_zero :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsLhs3 .zero)))) = [] := by decide +kernel
private theorem s13_exExEx_eq_1_v0 :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsLhs3 (.var 0))))) = [] := by decide +kernel
private theorem s13_exExEx_eq_1_v1 :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsLhs3 (.var 1))))) = [] := by decide +kernel
private theorem s13_exExEx_eq_1_v2 :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsLhs3 (.var 2))))) = [] := by decide +kernel
private theorem s13_exExEx_eq_1_v3 :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsLhs3 (.var 3))))) = [] := by decide +kernel

private theorem enumPrunedTerms_3_1 :
    enumPrunedTerms 3 1 = [.zero, .var 0, .var 1, .var 2, .var 3] := rfl

private theorem s13_exExEx_eq_1_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 1)))) = [] := by
  have heq : s13EqsAt 3 9 1 =
      s13EqsLhs3 .zero ++ (s13EqsLhs3 (.var 0) ++ (s13EqsLhs3 (.var 1) ++
      (s13EqsLhs3 (.var 2) ++ s13EqsLhs3 (.var 3)))) := by
    simp only [s13EqsAt, enumPrunedTerms_3_1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs3]
  rw [heq]
  simp only [s13WrapEx_append9, holdoutsFast9_append,
    s13_exExEx_eq_1_zero, s13_exExEx_eq_1_v0, s13_exExEx_eq_1_v1,
    s13_exExEx_eq_1_v2, s13_exExEx_eq_1_v3, List.append_nil]

private theorem s13_exExEx_eq_2_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 2)))) = [] := by decide +kernel
private theorem s13_exExEx_eq_3_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 3)))) = [] := by decide +kernel
private theorem s13_exExEx_eq_4_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 4)))) = [] := by decide +kernel
private theorem s13_exExEx_not_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13WrapNot (enumPrunedFormulas 3 9))))) = [] := by decide +kernel
private theorem s13_exExEx_ex_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13WrapEx (enumPrunedFormulas 4 9))))) = [] := by decide +kernel
private theorem s13_exExEx_and_3_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13AndsAt 3 9 3)))) = [] := by decide +kernel
private theorem s13_exExEx_and_4_fast :
    holdoutsFast9 (s13WrapEx (s13WrapEx (s13WrapEx (s13AndsAt 3 9 4)))) = [] := by decide +kernel

theorem s13_exExEx_eq_1_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 1))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_eq_1_fast hl hu hp

theorem s13_exExEx_eq_2_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 2))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_eq_2_fast hl hu hp

theorem s13_exExEx_eq_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 3))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_eq_3_fast hl hu hp

theorem s13_exExEx_eq_4_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13EqsAt 3 9 4))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_eq_4_fast hl hu hp

theorem s13_exExEx_not_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13WrapNot (enumPrunedFormulas 3 9)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_not_fast hl hu hp

theorem s13_exExEx_ex_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13WrapEx (enumPrunedFormulas 4 9)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_ex_fast hl hu hp

theorem s13_exExEx_and_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13AndsAt 3 9 3))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_and_3_fast hl hu hp

theorem s13_exExEx_and_4_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapEx (s13WrapEx (s13AndsAt 3 9 4))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  bound13_of_fast9_nil s13_exExEx_and_4_fast hl hu hp

end RayoFOA
