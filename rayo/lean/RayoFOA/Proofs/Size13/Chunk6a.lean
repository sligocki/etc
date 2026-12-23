import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 6a: `ex(not(ex(eq)))` and `ex(not(ex(and)))`

Uses fast pipeline `dsFast6a` (omitting `evalDecider 10 18`) with
`Elab.async false` and source-level LHS splitting for `sa = 1`.
All 13 holdouts (9 in `eq` + 4 in `and`) are discharged cleanly. 0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast6a : List Decider :=
  [ pnfDecider, higherLinearElimDecider, notExParamExtDecider, notExAndWitnessDecider
  , notExExModAndOvershootDecider, freeVarDecider, evalDecider 2 3, polyQFDecider
  , univInstDecider, innerExTautDecider, conjDecider 18, conjSubstDecider, conjSubst2Decider
  , diophDecider 18, unitSuccDecider, bivModDecider, multiVarModDecider, notExAddBoundDecider 18
  , exBivBoundDecider 18, higherDecider, higherExtDecider, forallExUnsatDecider
  , forallExBoundDecider 18, exNotExDecider, paramWitnessDecider, notExExParamWitnessDecider
  , notExNotExParamDecider, notExExDom2Decider, notExExGridDecider 3, forallExDom2Decider
  , forallExDiv2DomDecider, exForallEqBoundDecider 18, exForallEq2Decider, exNotExExDomDecider
  , exNotExExGridDomDecider, exExPosDecider, exExPosXSplitDecider, polyPosDecider
  , evalExactDecider 3 12 18 ]

private def holdoutsFast6a (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast6a .both 18 l

private theorem holdoutsFast6a_append (l1 l2 : List (Formula 0)) :
    holdoutsFast6a (l1 ++ l2) = holdoutsFast6a l1 ++ holdoutsFast6a l2 := by
  simp [holdoutsFast6a, holdoutsPipelineSafe, List.filter_append]

private theorem s13WrapEx_append6a {d : Nat} (l1 l2 : List (Formula (d + 1))) :
    s13WrapEx (l1 ++ l2) = s13WrapEx l1 ++ s13WrapEx l2 := by
  simp [s13WrapEx, List.flatMap_append]

private theorem s13WrapNot_append6a {d : Nat} (l1 l2 : List (Formula d)) :
    s13WrapNot (l1 ++ l2) = s13WrapNot l1 ++ s13WrapNot l2 := by
  simp [s13WrapNot, List.flatMap_append]

private theorem bound13_of_fast6a_nil {l : List (Formula 0)}
    (h : holdoutsFast6a l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast6a .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast6a .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast6a l := by
        simp only [holdoutsFast6a, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast6a .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private theorem bound13_of_fast6a_list {l res : List (Formula 0)}
    (h : holdoutsFast6a l = res) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hres : φ ∈ res → (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18)) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  by_cases hc : (runPipeline dsFast6a .both 18 φ).bounds .both 18 = true
  · have hv := runPipeline_sound dsFast6a .both 18 φ
    simp only [Verdict.bounds, Bool.and_eq_true] at hc
    exact ⟨fun m hm => Verdict.boundsRayo_sound hv hc.1 m hm,
           fun m hm => Verdict.boundsMayo_sound hv hc.2 m hm⟩
  · have hmem : φ ∈ holdoutsFast6a l := by
      simp only [holdoutsFast6a, holdoutsPipelineSafe, List.mem_filter]
      exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
    rw [h] at hmem
    exact hres hmem

private theorem even_mul_succ (k : Nat) : ∃ t, t + t = k * (k + 1) := by
  by_cases h : k % 2 = 0
  · refine ⟨(k / 2) * (k + 1), ?_⟩
    have hk : k / 2 + k / 2 = k := by omega
    rw [← Nat.add_mul, hk]
  · refine ⟨k * ((k + 1) / 2), ?_⟩
    have hk : (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
    rw [← Nat.mul_add, hk]

private theorem even_mul_mul_succ (a k : Nat) : ∃ t, t + t = a * (k * (k + 1)) := by
  obtain ⟨t, ht⟩ := even_mul_succ k
  exact ⟨a * t, by rw [← Nat.mul_add, ht]⟩

private def s13EqsLhs2_9_6a (a : Term 2) : List (Formula 2) :=
  (enumPrunedTerms 2 8).flatMap fun b =>
    if 1 < 8 || a.cmp b == .lt then [.eq a b] else []

private theorem s13_exNotEx_eq_1_zero :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs2_9_6a .zero)))) = [] := by decide +kernel
private theorem s13_exNotEx_eq_1_v0 :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs2_9_6a (.var 0))))) = [] := by decide +kernel
private theorem s13_exNotEx_eq_1_v1 :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs2_9_6a (.var 1))))) = [] := by decide +kernel
private theorem s13_exNotEx_eq_1_v2 :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsLhs2_9_6a (.var 2))))) = [] := by decide +kernel

private theorem enumPrunedTerms_2_1_6a :
    enumPrunedTerms 2 1 = [.zero, .var 0, .var 1, .var 2] := rfl

private theorem s13_exNotEx_eq_1_fast :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 9 1)))) = [] := by
  have heq : s13EqsAt 2 9 1 =
      s13EqsLhs2_9_6a .zero ++ (s13EqsLhs2_9_6a (.var 0) ++ (s13EqsLhs2_9_6a (.var 1) ++ s13EqsLhs2_9_6a (.var 2))) := by
    simp only [s13EqsAt, enumPrunedTerms_2_1_6a, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs2_9_6a]
  rw [heq]
  simp only [s13WrapEx_append6a, s13WrapNot_append6a, holdoutsFast6a_append,
    s13_exNotEx_eq_1_zero, s13_exNotEx_eq_1_v0, s13_exNotEx_eq_1_v1, s13_exNotEx_eq_1_v2,
    List.append_nil]

private theorem s13_exNotEx_eq_2_fast :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 9 2)))) = [] := by decide +kernel

private def s13_exNotEx_eq_3_list : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.succ (.var 1)))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.succ (.var 2)))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 2) (.mul (.var 1) (.succ (.var 1)))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 2) (.mul (.var 1) (.succ (.var 2)))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.succ (.var 2)) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.mul (.var 1) (.var 2))))))))
  ]

private theorem s13_exNotEx_eq_3_fast :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 9 3)))) =
      s13_exNotEx_eq_3_list := by decide +kernel

private def s13_exNotEx_eq_4_list : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.mul (.var 1) (.succ (.var 0))) (.mul (.var 1) (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.var 2) (.add (.var 1) (.var 2))))))
  ]

private theorem s13_exNotEx_eq_4_fast :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 9 4)))) =
      s13_exNotEx_eq_4_list := by decide +kernel

private theorem s13_exNotEx_and_3_fast :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 2 9 3)))) = [] := by decide +kernel

private def s13_exNotEx_and_4_list : List (Formula 0) :=
  [ .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.succ (.var 2)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 2) (.succ (.var 0)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.not (.eq (.var 0) (.succ (.var 1)))))))
  , .ex (.not (.ex (.and (.not (.eq (.var 0) (.var 2))) (.not (.eq (.var 1) (.succ (.var 0)))))))
  ]

private theorem s13_exNotEx_and_4_fast :
    holdoutsFast6a (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 2 9 4)))) =
      s13_exNotEx_and_4_list := by decide +kernel

theorem s13_exNotEx_eq_bound_fast (sa : Nat) (hsa : sa < 9 / 2 + 1) (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 9 sa))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  match sa with
  | 0 => have h0 : s13EqsAt 2 9 0 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 1 => exact bound13_of_fast6a_nil s13_exNotEx_eq_1_fast hl hu hp
  | 2 => exact bound13_of_fast6a_nil s13_exNotEx_eq_2_fast hl hu hp
  | 3 =>
    refine bound13_of_fast6a_list s13_exNotEx_eq_3_fast hl hu hp fun h => ?_
    simp only [s13_exNotEx_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        obtain ⟨t, ht⟩ := even_mul_mul_succ m y1
        exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_left_comm]⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        obtain ⟨t, ht⟩ := even_mul_mul_succ y1 m
        exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; exact ht⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        obtain ⟨t, ht⟩ := even_mul_mul_succ m y1
        exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; exact ht⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        obtain ⟨t, ht⟩ := even_mul_mul_succ y1 m
        exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_left_comm]⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        obtain ⟨t, ht⟩ := even_mul_mul_succ m y1
        exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_comm (y1 + 1), Nat.mul_left_comm, ← Nat.mul_assoc]⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        obtain ⟨t, ht⟩ := even_mul_mul_succ y1 m
        exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_comm (m + 1), Nat.mul_assoc, Nat.mul_comm m (m + 1)]⟩
    · exact bound13_of_witness 0 (by omega) ⟨4, fun ⟨y2, hy2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  | 4 =>
    refine bound13_of_fast6a_list s13_exNotEx_eq_4_fast hl hu hp fun h => ?_
    simp only [s13_exNotEx_eq_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        cases y1 with
        | zero => exact hno ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
        | succ y1' => exact hno ⟨y1' + m, by simp only [Formula.eval, Term.eval, extendEnv]; congr 1; omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        cases m with
        | zero => exact hno ⟨0, by simp [Formula.eval, Term.eval, extendEnv]⟩
        | succ m' => exact hno ⟨y1 + m', by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.add_assoc]⟩
  | _ + 5 => omega

theorem s13_exNotEx_and_bound_fast (sa : Nat) (hsa : sa < 9 / 2 + 1) (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 2 9 sa))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  match sa with
  | 0 => have h0 : s13AndsAt 2 9 0 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 1 => have h0 : s13AndsAt 2 9 1 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 2 => have h0 : s13AndsAt 2 9 2 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 3 => exact bound13_of_fast6a_nil s13_exNotEx_and_3_fast hl hu hp
  | 4 =>
    refine bound13_of_fast6a_list s13_exNotEx_and_4_fast hl hu hp fun h => ?_
    simp only [s13_exNotEx_and_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  | _ + 5 => omega

end RayoFOA
