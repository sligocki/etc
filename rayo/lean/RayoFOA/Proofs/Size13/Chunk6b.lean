import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 6b: `ex(not(ex(not(...))))` and `ex(not(ex(ex(...))))`

Uses fast pipeline `dsFast6b` (omitting `evalDecider 10 18`) with
`Elab.async false` and inner-constructor sub-slicing.
All 38 holdouts (14 in `not` + 24 in `ex`) are discharged cleanly. 0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast6b : List Decider :=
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

private def holdoutsFast6b (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast6b .both 18 l

private theorem holdoutsFast6b_append (l1 l2 : List (Formula 0)) :
    holdoutsFast6b (l1 ++ l2) = holdoutsFast6b l1 ++ holdoutsFast6b l2 := by
  simp [holdoutsFast6b, holdoutsPipelineSafe, List.filter_append]

private theorem s13WrapEx_append6b {d : Nat} (l1 l2 : List (Formula (d + 1))) :
    s13WrapEx (l1 ++ l2) = s13WrapEx l1 ++ s13WrapEx l2 := by
  simp [s13WrapEx, List.flatMap_append]

private theorem s13WrapNot_append6b {d : Nat} (l1 l2 : List (Formula d)) :
    s13WrapNot (l1 ++ l2) = s13WrapNot l1 ++ s13WrapNot l2 := by
  simp [s13WrapNot, List.flatMap_append]

private theorem bound13_of_fast6b_nil {l : List (Formula 0)}
    (h : holdoutsFast6b l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast6b .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast6b .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast6b l := by
        simp only [holdoutsFast6b, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast6b .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private theorem bound13_of_fast6b_list {l res : List (Formula 0)}
    (h : holdoutsFast6b l = res) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hres : φ ∈ res → (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18)) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  by_cases hc : (runPipeline dsFast6b .both 18 φ).bounds .both 18 = true
  · have hv := runPipeline_sound dsFast6b .both 18 φ
    simp only [Verdict.bounds, Bool.and_eq_true] at hc
    exact ⟨fun m hm => Verdict.boundsRayo_sound hv hc.1 m hm,
           fun m hm => Verdict.boundsMayo_sound hv hc.2 m hm⟩
  · have hmem : φ ∈ holdoutsFast6b l := by
      simp only [holdoutsFast6b, holdoutsPipelineSafe, List.mem_filter]
      exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
    rw [h] at hmem
    exact hres hmem

private theorem mem_s13WrapNot6b {d : Nat} {l : List (Formula d)} {f : Formula d}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ s13WrapNot l := by
  simp only [s13WrapNot, List.mem_flatMap]; exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_s13WrapEx6b {d : Nat} {l : List (Formula (d + 1))} {f : Formula (d + 1)}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) :
    Formula.ex f ∈ s13WrapEx l := by
  simp only [s13WrapEx, List.mem_flatMap]; exact ⟨f, hf, by simp [huse]⟩

private theorem of_mem_s13WrapNot6b {d : Nat} {l : List (Formula d)} {φ : Formula d}
    (h : φ ∈ s13WrapNot l) : ∃ f ∈ l, f.isNot = false ∧ φ = .not f := by
  simp only [s13WrapNot, List.mem_flatMap] at h
  rcases h with ⟨f, hf, hrf⟩
  split at hrf
  · simp at hrf
  · rename_i hnot
    simp only [List.mem_singleton] at hrf
    exact ⟨f, hf, by cases hn : f.isNot with | false => rfl | true => exact absurd hn hnot, hrf⟩

private theorem of_mem_s13WrapEx6b {d : Nat} {l : List (Formula (d + 1))} {φ : Formula d}
    (h : φ ∈ s13WrapEx l) : ∃ f ∈ l, (f.usesVarAt 0 && !f.isSplittableAnd) = true ∧ φ = .ex f := by
  simp only [s13WrapEx, List.mem_flatMap] at h
  rcases h with ⟨f, hf, hrf⟩
  split at hrf
  · rename_i huse; simp only [List.mem_singleton] at hrf; exact ⟨f, hf, huse, hrf⟩
  · simp at hrf

private theorem enumPrunedTerms_zero6b (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero6b (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one6b (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two6b (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

private theorem ex_not_mul_succ (a : Nat) : ∃ y2 : Nat, ¬∃ y3 : Nat, y2 = a * (y3 + 1) := by
  cases a with
  | zero => exact ⟨1, fun ⟨y3, h⟩ => by simp at h⟩
  | succ a' => exact ⟨0, fun ⟨y3, h⟩ => by simp at h⟩

/-! ## `ex(not(ex(not(...))))` (14 holdouts) -/

private theorem s13_exNotEx_not_eq_1_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 2 8 1))))) = [] := by decide +kernel
private theorem s13_exNotEx_not_eq_2_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 2 8 2))))) = [] := by decide +kernel

private def s13_exNotEx_not_eq_3_list : List (Formula 0) :=
  [ .ex (.not (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 0) (.var 2)))))))
  , .ex (.not (.ex (.not (.eq (.mul (.var 0) (.var 2)) (.mul (.var 0) (.add (.var 0) (.var 1)))))))
  ]

private theorem s13_exNotEx_not_eq_3_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 2 8 3))))) =
      s13_exNotEx_not_eq_3_list := by decide +kernel
private theorem s13_exNotEx_not_eq_4_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 2 8 4))))) = [] := by decide +kernel

private def s13_exNotEx_not_ex_list : List (Formula 0) :=
  [ .ex (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 2) (.mul (.var 3) (.succ (.var 0)))))))))
  , .ex (.not (.ex (.not (.ex (.eq (.var 1) (.mul (.var 3) (.mul (.var 2) (.succ (.var 0)))))))))
  , .ex (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.mul (.var 0) (.add (.var 1) (.var 3))))))))
  , .ex (.not (.ex (.not (.ex (.eq (.succ (.var 2)) (.mul (.var 3) (.add (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.not (.ex (.eq (.succ (.var 3)) (.mul (.var 0) (.add (.var 1) (.var 2))))))))
  , .ex (.not (.ex (.not (.ex (.eq (.succ (.var 3)) (.mul (.var 2) (.add (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.add (.var 2) (.var 3)))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3)))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))))))))
  , .ex (.not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 3) (.mul (.var 0) (.var 2)))))))))
  ]

private theorem s13_exNotEx_not_ex_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (enumPrunedFormulas 3 8)))))) =
      s13_exNotEx_not_ex_list := by decide +kernel

private def s13_exNotEx_not_and_3_list : List (Formula 0) :=
  [ .ex (.not (.ex (.not (.and (.eq (.var 1) (.var 2)) (.eq (.var 0) (.mul (.var 0) (.var 0)))))))
  , .ex (.not (.ex (.not (.and (.eq (.var 1) (.var 2)) (.ex (.not (.eq (.var 0) (.var 1))))))))
  ]

private theorem s13_exNotEx_not_and_3_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 2 8 3))))) =
      s13_exNotEx_not_and_3_list := by decide +kernel
private theorem s13_exNotEx_not_and_4_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 2 8 4))))) = [] := by decide +kernel

theorem s13_exNotEx_not_bound_fast (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (enumPrunedFormulas 2 9)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  obtain ⟨f1, hf1, huse1, hφ1⟩ := of_mem_s13WrapEx6b hl
  obtain ⟨f2, hf2, hnot1, hφ2⟩ := of_mem_s13WrapNot6b hf1
  obtain ⟨f3, hf3, huse2, hφ3⟩ := of_mem_s13WrapEx6b hf2
  obtain ⟨g, hg, hnot3, hφ4⟩ := of_mem_s13WrapNot6b hf3
  have hφ_eq : φ = (((g.not).ex).not).ex := by rw [hφ1, hφ2, hφ3, hφ4]
  rw [hφ2, hφ3, hφ4] at huse1
  rw [hφ3, hφ4] at hnot1
  rw [hφ4] at huse2
  rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
  simp only [List.mem_append] at hg
  rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
  · simp at htaut
  · simp only [List.mem_flatMap, List.mem_range] at hg_eq
    rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hrg⟩
    have hg_sa : g ∈ s13EqsAt 2 8 sa := by simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hrg⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapNot6b hg_sa hnot3) huse2) hnot1) huse1
    match sa with
    | 0 => simp [enumPrunedTerms_zero6b] at ha
    | 1 => exact bound13_of_fast6b_nil s13_exNotEx_not_eq_1_fast hmem hu hp
    | 2 => exact bound13_of_fast6b_nil s13_exNotEx_not_eq_2_fast hmem hu hp
    | 3 =>
      refine bound13_of_fast6b_list s13_exNotEx_not_eq_3_fast hmem hu hp fun h => ?_
      simp only [s13_exNotEx_not_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + 1, by
          simp only [Formula.eval, Term.eval, extendEnv]
          have : (y1 + 1) * y1 < (y1 + 1) * (y1 + 1 + m) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨m + 1, by
          simp only [Formula.eval, Term.eval, extendEnv]
          have : (m + 1) * m < (m + 1) * (m + 1 + y1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega⟩
    | 4 => exact bound13_of_fast6b_nil s13_exNotEx_not_eq_4_fast hmem hu hp
    | _ + 5 => omega
  · simp only [List.mem_flatMap] at hg_not
    rcases hg_not with ⟨j, _, hrj⟩
    split at hrj
    · simp at hrj
    · simp only [List.mem_singleton] at hrj; subst hrj; simp [Formula.isNot] at hnot3
  · have hg_ex' : g ∈ s13WrapEx (enumPrunedFormulas 3 8) := hg_ex
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapNot6b hg_ex' hnot3) huse2) hnot1) huse1
    refine bound13_of_fast6b_list s13_exNotEx_not_ex_fast hmem hu hp fun h => ?_
    simp only [s13_exNotEx_not_ex_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ =>
        let ⟨y2, hy2⟩ := ex_not_mul_succ (y1 * m)
        hno ⟨y2, fun ⟨y3, hy3⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at hy3
          exact hy2 ⟨y3, by rw [Nat.mul_assoc]; exact hy3⟩⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ =>
        let ⟨y2, hy2⟩ := ex_not_mul_succ (m * y1)
        hno ⟨y2, fun ⟨y3, hy3⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at hy3
          exact hy2 ⟨y3, by rw [Nat.mul_assoc]; exact hy3⟩⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + 2, fun ⟨y3, hy3⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy3
        cases y3 with
        | zero => simp at hy3
        | succ y3' => have : 1 * (y1 + 2 + m) ≤ (y3' + 1) * (y1 + 2 + m) := Nat.mul_le_mul_right _ (by omega); omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + 2, fun ⟨y3, hy3⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy3
        cases m with
        | zero => simp at hy3
        | succ m' => have : 1 * (y3 + (y1 + 2)) ≤ (m' + 1) * (y3 + (y1 + 2)) := Nat.mul_le_mul_right _ (by omega); omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨m + 2, fun ⟨y3, hy3⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy3
        cases y3 with
        | zero => simp at hy3
        | succ y3' => have : 1 * (m + 2 + y1) ≤ (y3' + 1) * (m + 2 + y1) := Nat.mul_le_mul_right _ (by omega); omega⟩
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨m + 2, fun ⟨y3, hy3⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy3
        cases y1 with
        | zero => simp at hy3
        | succ y1' => have : 1 * (y3 + (m + 2)) ≤ (y1' + 1) * (y3 + (m + 2)) := Nat.mul_le_mul_right _ (by omega); omega⟩
    · exact bound13_of_witness 1 (by omega) ⟨0, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
    · exact bound13_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
    · exact bound13_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
    · exact bound13_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · simp only [List.mem_flatMap, List.mem_range] at hg_and
    rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
    have hg_sa : g ∈ s13AndsAt 2 8 sa := by simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapNot6b hg_sa hnot3) huse2) hnot1) huse1
    match sa with
    | 0 => simp [enumPrunedFormulas_zero6b] at ha
    | 1 => simp [enumPrunedFormulas_one6b] at ha
    | 2 => simp [enumPrunedFormulas_two6b] at ha
    | 3 =>
      refine bound13_of_fast6b_list s13_exNotEx_not_and_3_fast hmem hu hp fun h => ?_
      simp only [s13_exNotEx_not_and_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨2, fun ⟨_, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h2⟩
      · exact bound13_of_witness 0 (by omega) ⟨0, fun ⟨y2, hno⟩ => hno ⟨rfl, ⟨y2 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩⟩
    | 4 => exact bound13_of_fast6b_nil s13_exNotEx_not_and_4_fast hmem hu hp
    | _ + 5 => omega

/-! ## `ex(not(ex(ex(...))))` (24 holdouts) -/

private def s13EqsLhs3_8_6b (a : Term 3) : List (Formula 3) :=
  (enumPrunedTerms 3 7).flatMap fun b =>
    if 1 < 7 || a.cmp b == .lt then [.eq a b] else []

private theorem s13_exNotEx_ex_eq_1_zero :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs3_8_6b .zero))))) = [] := by decide +kernel
private theorem s13_exNotEx_ex_eq_1_v0 :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs3_8_6b (.var 0)))))) = [] := by decide +kernel
private theorem s13_exNotEx_ex_eq_1_v1 :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs3_8_6b (.var 1)))))) = [] := by decide +kernel
private theorem s13_exNotEx_ex_eq_1_v2 :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs3_8_6b (.var 2)))))) = [] := by decide +kernel
private theorem s13_exNotEx_ex_eq_1_v3 :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs3_8_6b (.var 3)))))) = [] := by decide +kernel

private theorem enumPrunedTerms_3_1_6b :
    enumPrunedTerms 3 1 = [.zero, .var 0, .var 1, .var 2, .var 3] := rfl

private theorem s13_exNotEx_ex_eq_1_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 3 8 1))))) = [] := by
  have heq : s13EqsAt 3 8 1 =
      s13EqsLhs3_8_6b .zero ++ (s13EqsLhs3_8_6b (.var 0) ++ (s13EqsLhs3_8_6b (.var 1) ++
      (s13EqsLhs3_8_6b (.var 2) ++ s13EqsLhs3_8_6b (.var 3)))) := by
    simp only [s13EqsAt, enumPrunedTerms_3_1_6b, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs3_8_6b]
  rw [heq]
  simp only [s13WrapEx_append6b, s13WrapNot_append6b, holdoutsFast6b_append,
    s13_exNotEx_ex_eq_1_zero, s13_exNotEx_ex_eq_1_v0, s13_exNotEx_ex_eq_1_v1,
    s13_exNotEx_ex_eq_1_v2, s13_exNotEx_ex_eq_1_v3, List.append_nil]

private theorem s13_exNotEx_ex_eq_2_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 3 8 2))))) = [] := by decide +kernel

private def s13_exNotEx_ex_eq_3_list : List (Formula 0) :=
  [ .ex (.not (.ex (.ex (.eq (.succ (.succ (.var 0))) (.add (.var 2) (.add (.var 1) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.succ (.succ (.var 0))) (.add (.var 3) (.add (.var 1) (.var 2)))))))
  , .ex (.not (.ex (.ex (.eq (.succ (.succ (.var 2))) (.mul (.var 0) (.add (.var 1) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.add (.var 1) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.add (.var 1) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 3) (.add (.var 1) (.var 2)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 3) (.add (.var 1) (.var 2)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 0) (.add (.var 1) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.add (.var 3) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 0) (.var 3)) (.add (.var 2) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.add (.var 3) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 1) (.var 3)) (.add (.var 2) (.mul (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 2) (.var 2)) (.mul (.var 0) (.add (.var 1) (.var 3)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 2) (.var 3)) (.mul (.var 0) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.add (.var 2) (.var 3)) (.mul (.var 1) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 2) (.var 3)) (.mul (.var 0) (.add (.var 0) (.var 1)))))))
  , .ex (.not (.ex (.ex (.eq (.mul (.var 2) (.var 3)) (.mul (.var 1) (.add (.var 0) (.var 1)))))))
  ]

private theorem s13_exNotEx_ex_eq_3_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 3 8 3))))) =
      s13_exNotEx_ex_eq_3_list := by decide +kernel
private theorem s13_exNotEx_ex_eq_4_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 3 8 4))))) = [] := by decide +kernel

private def s13_exNotEx_ex_not_list : List (Formula 0) :=
  [ .ex (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.succ (.var 3)))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.succ (.var 3)) (.mul (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.succ (.var 2)) (.add (.var 3) (.mul (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.succ (.var 3)) (.add (.var 2) (.mul (.var 0) (.var 1))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 2) (.succ (.var 3))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 3) (.succ (.var 2))))))))
  , .ex (.not (.ex (.ex (.not (.eq (.add (.var 2) (.var 3)) (.succ (.mul (.var 0) (.var 1))))))))
  ]

private theorem s13_exNotEx_ex_not_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (enumPrunedFormulas 3 8)))))) =
      s13_exNotEx_ex_not_list := by decide +kernel
private theorem s13_exNotEx_ex_ex_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapEx (enumPrunedFormulas 4 8)))))) = [] := by decide +kernel
private theorem s13_exNotEx_ex_and_3_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13AndsAt 3 8 3))))) = [] := by decide +kernel
private theorem s13_exNotEx_ex_and_4_fast :
    holdoutsFast6b (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (s13AndsAt 3 8 4))))) = [] := by decide +kernel

theorem s13_exNotEx_ex_bound_fast (φ : Formula 0)
    (hl : φ ∈ s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (enumPrunedFormulas 3 9)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  obtain ⟨f1, hf1, huse1, hφ1⟩ := of_mem_s13WrapEx6b hl
  obtain ⟨f2, hf2, hnot1, hφ2⟩ := of_mem_s13WrapNot6b hf1
  obtain ⟨f3, hf3, huse2, hφ3⟩ := of_mem_s13WrapEx6b hf2
  obtain ⟨g, hg, huse3, hφ4⟩ := of_mem_s13WrapEx6b hf3
  have hφ_eq : φ = (((g.ex).ex).not).ex := by rw [hφ1, hφ2, hφ3, hφ4]
  rw [hφ2, hφ3, hφ4] at huse1
  rw [hφ3, hφ4] at hnot1
  rw [hφ4] at huse2
  rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
  simp only [List.mem_append] at hg
  rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
  · simp at htaut
  · simp only [List.mem_flatMap, List.mem_range] at hg_eq
    rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hrg⟩
    have hg_sa : g ∈ s13EqsAt 3 8 sa := by simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hrg⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapEx6b hg_sa huse3) huse2) hnot1) huse1
    match sa with
    | 0 => simp [enumPrunedTerms_zero6b] at ha
    | 1 => exact bound13_of_fast6b_nil s13_exNotEx_ex_eq_1_fast hmem hu hp
    | 2 => exact bound13_of_fast6b_nil s13_exNotEx_ex_eq_2_fast hmem hu hp
    | 3 =>
      refine bound13_of_fast6b_list s13_exNotEx_ex_eq_3_fast hmem hu hp fun h => ?_
      simp only [s13_exNotEx_ex_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨2, y1 + m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨2, y1 + m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_witness 3 (by omega) ⟨0, fun ⟨y2, y3, h⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at h
          cases y3 with
          | zero => simp at h
          | succ y3' => have : 1 * (y2 + 3) ≤ (y3' + 1) * (y2 + 3) := Nat.mul_le_mul_right _ (by omega); omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨(y1 + m) * (y1 + m) - (y1 + m), y1 + m, by
          simp only [Formula.eval, Term.eval, extendEnv]
          have : y1 + m ≤ (y1 + m) * (y1 + m) := Nat.le_mul_self _
          omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          cases y1 with
          | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
          | succ y1' =>
            refine hno ⟨(y1' + 1) * ((m + 1) * (m + 1)) - m, (y1' + 1) * (m + 1), ?_⟩
            simp only [Formula.eval, Term.eval, extendEnv]
            have hle : m ≤ (y1' + 1) * ((m + 1) * (m + 1)) := by
              have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
              have h2 : 1 * (m + 1) ≤ (y1' + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul (by omega) h1
              omega
            rw [Nat.sub_add_cancel hle]
            rw [Nat.mul_assoc, Nat.mul_left_comm (m + 1) (y1' + 1) (m + 1), ← Nat.mul_assoc, Nat.mul_assoc]
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨(y1 + m) * (y1 + m) - (y1 + m), y1 + m, by
          simp only [Formula.eval, Term.eval, extendEnv]
          have : y1 + m ≤ (y1 + m) * (y1 + m) := Nat.le_mul_self _
          omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          cases m with
          | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
          | succ m' =>
            refine hno ⟨(m' + 1) * ((y1 + 1) * (y1 + 1)) - y1, (m' + 1) * (y1 + 1), ?_⟩
            simp only [Formula.eval, Term.eval, extendEnv]
            have hle : y1 ≤ (m' + 1) * ((y1 + 1) * (y1 + 1)) := by
              have h1 : y1 + 1 ≤ (y1 + 1) * (y1 + 1) := Nat.le_mul_self _
              have h2 : 1 * (y1 + 1) ≤ (m' + 1) * ((y1 + 1) * (y1 + 1)) := Nat.mul_le_mul (by omega) h1
              omega
            rw [Nat.sub_add_cancel hle]
            rw [Nat.mul_assoc, Nat.mul_left_comm (y1 + 1) (m' + 1) (y1 + 1), ← Nat.mul_assoc, Nat.mul_assoc]
      · exact bound13_of_witness 3 (by omega) ⟨1, fun ⟨y2, y3, h⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at h
          cases y3 with
          | zero => simp at h
          | succ y3' => have : (y3' + 1) * 3 ≤ (y3' + 1) * (y2 + 3) := Nat.mul_le_mul_left _ (by omega); omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          by_cases hle : m ≤ y1
          · exact hno ⟨2, y1 - m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
          · exact hno ⟨0, m - y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          by_cases hle : y1 ≤ m
          · exact hno ⟨2, m - y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
          · exact hno ⟨0, y1 - m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          by_cases hle : m ≤ y1
          · exact hno ⟨y1 - m, 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
          · exact hno ⟨m - y1, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          by_cases hle : y1 ≤ m
          · exact hno ⟨m - y1, 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
          · exact hno ⟨y1 - m, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_witness 3 (by omega) ⟨1, fun ⟨y2, y3, h⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at h
          cases y3 with
          | zero => simp at h
          | succ y3' => have : 1 * (y2 + 3) ≤ (y3' + 1) * (y2 + 3) := Nat.mul_le_mul_right _ (by omega); omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          cases hsum : y1 + m with
          | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hsum]⟩
          | succ s => exact hno ⟨s, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          cases hsum : y1 + m with
          | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hsum]⟩
          | succ s => exact hno ⟨1, s, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          cases hmul : y1 * m with
          | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hmul]⟩
          | succ s => exact hno ⟨s, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
          cases hmul : y1 * m with
          | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hmul]⟩
          | succ s => exact hno ⟨1, s, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    | 4 => exact bound13_of_fast6b_nil s13_exNotEx_ex_eq_4_fast hmem hu hp
    | _ + 5 => omega
  · have hg_not' : g ∈ s13WrapNot (enumPrunedFormulas 3 8) := hg_not
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapEx6b hg_not' huse3) huse2) hnot1) huse1
    refine bound13_of_fast6b_list s13_exNotEx_ex_not_fast hmem hu hp fun h => ?_
    simp only [s13_exNotEx_ex_not_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : y1 = 0 * (0 * (m + 1)) := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : y1 = 1 * (1 * (m + 1)) := Classical.byContradiction fun hn => hno ⟨1, 1, hn⟩
        omega
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : y1 = (m + 1) * (0 * 0) := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : y1 = (m + 1) * (1 * 1) := Classical.byContradiction fun hn => hno ⟨1, 1, hn⟩
        omega
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : y1 + 1 = m + 0 * 0 := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : y1 + 1 = m + 1 * 1 := Classical.byContradiction fun hn => hno ⟨1, 1, hn⟩
        omega
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : m + 1 = y1 + 0 * 0 := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : m + 1 = y1 + 1 * 1 := Classical.byContradiction fun hn => hno ⟨1, 1, hn⟩
        omega
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : 0 * 0 = y1 * (m + 1) := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : 1 * 1 = y1 * (m + 1) := Classical.byContradiction fun hn => hno ⟨1, 1, hn⟩
        omega
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : 0 * 0 = m * (y1 + 1) := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : 1 * 1 = m * (y1 + 1) := Classical.byContradiction fun hn => hno ⟨1, 1, hn⟩
        omega
    · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
        have h0 : y1 + m = 0 * 0 + 1 := Classical.byContradiction fun hn => hno ⟨0, 0, hn⟩
        have h1 : y1 + m = 2 * 1 + 1 := Classical.byContradiction fun hn => hno ⟨1, 2, hn⟩
        omega
  · have hg_ex' : g ∈ s13WrapEx (enumPrunedFormulas 4 8) := hg_ex
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapEx6b hg_ex' huse3) huse2) hnot1) huse1
    exact bound13_of_fast6b_nil s13_exNotEx_ex_ex_fast hmem hu hp
  · simp only [List.mem_flatMap, List.mem_range] at hg_and
    rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
    have hg_sa : g ∈ s13AndsAt 3 8 sa := by simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapEx6b (mem_s13WrapNot6b (mem_s13WrapEx6b (mem_s13WrapEx6b hg_sa huse3) huse2) hnot1) huse1
    match sa with
    | 0 => simp [enumPrunedFormulas_zero6b] at ha
    | 1 => simp [enumPrunedFormulas_one6b] at ha
    | 2 => simp [enumPrunedFormulas_two6b] at ha
    | 3 => exact bound13_of_fast6b_nil s13_exNotEx_ex_and_3_fast hmem hu hp
    | 4 => exact bound13_of_fast6b_nil s13_exNotEx_ex_and_4_fast hmem hu hp
    | _ + 5 => omega

end RayoFOA
