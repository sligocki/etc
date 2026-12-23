import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 3c: `not(ex(ex(not(...))))`

Uses fast pipeline `dsFast3c` (omitting `evalDecider 10 18`) with
`Elab.async false` and inner-constructor sub-slicing.
All 28 holdouts (4 in `eq sa=3` + 24 in `ex`) are discharged cleanly. 0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast3c : List Decider :=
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

private def holdoutsFast3c (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast3c .both 18 l

private theorem bound13_of_fast3c_nil {l : List (Formula 0)}
    (h : holdoutsFast3c l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast3c .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast3c .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast3c l := by
        simp only [holdoutsFast3c, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast3c .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private theorem bound13_of_fast3c_list {l res : List (Formula 0)}
    (h : holdoutsFast3c l = res) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hres : φ ∈ res → (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18)) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  by_cases hc : (runPipeline dsFast3c .both 18 φ).bounds .both 18 = true
  · have hv := runPipeline_sound dsFast3c .both 18 φ
    simp only [Verdict.bounds, Bool.and_eq_true] at hc
    exact ⟨fun m hm => Verdict.boundsRayo_sound hv hc.1 m hm,
           fun m hm => Verdict.boundsMayo_sound hv hc.2 m hm⟩
  · have hmem : φ ∈ holdoutsFast3c l := by
      simp only [holdoutsFast3c, holdoutsPipelineSafe, List.mem_filter]
      exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
    rw [h] at hmem
    exact hres hmem

private theorem s13_notExEx_not_eq_1_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 8 1))))) = [] := by decide +kernel
private theorem s13_notExEx_not_eq_2_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 8 2))))) = [] := by decide +kernel

private def s13_notExEx_not_eq_3_list : List (Formula 0) :=
  [ .not (.ex (.ex (.not (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.mul (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.not (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))
  ]

private theorem s13_notExEx_not_eq_3_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 8 3))))) =
      s13_notExEx_not_eq_3_list := by decide +kernel

private theorem s13_notExEx_not_eq_4_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13EqsAt 2 8 4))))) = [] := by decide +kernel

private def s13_notExEx_not_ex_list : List (Formula 0) :=
  [ .not (.ex (.ex (.not (.ex (.eq (.var 1) (.add (.var 3) (.mul (.var 0) (.succ (.var 2)))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.succ (.var 1)) (.add (.var 0) (.add (.var 2) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.succ (.var 1)) (.add (.var 2) (.add (.var 0) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.succ (.var 1)) (.add (.var 2) (.mul (.var 0) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.succ (.var 1)) (.add (.var 3) (.add (.var 0) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.succ (.var 1)) (.mul (.var 3) (.add (.var 0) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.succ (.var 3)) (.add (.var 0) (.mul (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.add (.var 2) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.mul (.var 2) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 3) (.succ (.var 0))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.mul (.var 1) (.var 2)) (.mul (.var 3) (.succ (.var 0))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 1) (.var 3)) (.succ (.mul (.var 0) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 1) (.var 3)) (.mul (.var 0) (.succ (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.add (.var 2) (.var 3)))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.var 1) (.add (.var 0) (.mul (.var 2) (.var 3)))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 3) (.add (.var 0) (.var 2)))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.add (.var 0) (.var 3)) (.add (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.add (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.not (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 3))))))))
  , .not (.ex (.ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.eq (.var 2) (.var 3))))))))
  ]

private theorem s13_notExEx_not_ex_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13WrapEx (enumPrunedFormulas 3 8)))))) =
      s13_notExEx_not_ex_list := by decide +kernel

private theorem s13_notExEx_not_and_3_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13AndsAt 2 8 3))))) = [] := by decide +kernel
private theorem s13_notExEx_not_and_4_fast :
    holdoutsFast3c (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (s13AndsAt 2 8 4))))) = [] := by decide +kernel

private theorem mem_s13WrapNot3c {d : Nat} {l : List (Formula d)} {f : Formula d}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ s13WrapNot l := by
  simp only [s13WrapNot, List.mem_flatMap]; exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_s13WrapEx3c {d : Nat} {l : List (Formula (d + 1))} {f : Formula (d + 1)}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) :
    Formula.ex f ∈ s13WrapEx l := by
  simp only [s13WrapEx, List.mem_flatMap]; exact ⟨f, hf, by simp [huse]⟩

private theorem of_mem_s13WrapNot3c {d : Nat} {l : List (Formula d)} {φ : Formula d}
    (h : φ ∈ s13WrapNot l) : ∃ f ∈ l, f.isNot = false ∧ φ = .not f := by
  simp only [s13WrapNot, List.mem_flatMap] at h
  rcases h with ⟨f, hf, hrf⟩
  split at hrf
  · simp at hrf
  · rename_i hnot
    simp only [List.mem_singleton] at hrf
    exact ⟨f, hf, by cases hn : f.isNot with | false => rfl | true => exact absurd hn hnot, hrf⟩

private theorem of_mem_s13WrapEx3c {d : Nat} {l : List (Formula (d + 1))} {φ : Formula d}
    (h : φ ∈ s13WrapEx l) : ∃ f ∈ l, (f.usesVarAt 0 && !f.isSplittableAnd) = true ∧ φ = .ex f := by
  simp only [s13WrapEx, List.mem_flatMap] at h
  rcases h with ⟨f, hf, hrf⟩
  split at hrf
  · rename_i huse; simp only [List.mem_singleton] at hrf; exact ⟨f, hf, huse, hrf⟩
  · simp at hrf

private theorem enumPrunedTerms_zero3c (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero3c (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one3c (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two3c (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

theorem s13_notExEx_not_bound_fast (φ : Formula 0)
    (hl : φ ∈ s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (enumPrunedFormulas 2 9)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  obtain ⟨f1, hf1, hnot1, hφ1⟩ := of_mem_s13WrapNot3c hl
  obtain ⟨f2, hf2, huse1, hφ2⟩ := of_mem_s13WrapEx3c hf1
  obtain ⟨f3, hf3, huse2, hφ3⟩ := of_mem_s13WrapEx3c hf2
  obtain ⟨g, hg, hnot3, hφ4⟩ := of_mem_s13WrapNot3c hf3
  have hφ_eq : φ = (((g.not).ex).ex).not := by rw [hφ1, hφ2, hφ3, hφ4]
  rw [hφ2, hφ3, hφ4] at hnot1
  rw [hφ3, hφ4] at huse1
  rw [hφ4] at huse2
  rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
  simp only [List.mem_append] at hg
  rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
  · simp at htaut
  · simp only [List.mem_flatMap, List.mem_range] at hg_eq
    rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hrg⟩
    have hg_sa : g ∈ s13EqsAt 2 8 sa := by simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hrg⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3c (mem_s13WrapEx3c (mem_s13WrapEx3c (mem_s13WrapNot3c hg_sa hnot3) huse2) huse1) hnot1
    match sa with
    | 0 => simp [enumPrunedTerms_zero3c] at ha
    | 1 => exact bound13_of_fast3c_nil s13_notExEx_not_eq_1_fast hmem hu hp
    | 2 => exact bound13_of_fast3c_nil s13_notExEx_not_eq_2_fast hmem hu hp
    | 3 =>
      refine bound13_of_fast3c_list s13_notExEx_not_eq_3_fast hmem hu hp fun h => ?_
      simp only [s13_notExEx_not_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; omega)
      · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; omega)
      · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_comm]; simp)
      · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_comm]; simp)
    | 4 => exact bound13_of_fast3c_nil s13_notExEx_not_eq_4_fast hmem hu hp
    | _ + 5 => omega
  · simp only [List.mem_flatMap] at hg_not
    rcases hg_not with ⟨j, _, hrj⟩
    split at hrj
    · simp at hrj
    · simp only [List.mem_singleton] at hrj; subst hrj; simp [Formula.isNot] at hnot3
  · have hg_ex' : g ∈ s13WrapEx (enumPrunedFormulas 3 8) := hg_ex
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3c (mem_s13WrapEx3c (mem_s13WrapEx3c (mem_s13WrapNot3c hg_ex' hnot3) huse2) huse1) hnot1
    refine bound13_of_fast3c_list s13_notExEx_not_ex_fast hmem hu hp fun h => ?_
    simp only [s13_notExEx_not_ex_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m hall => by
        have h0 : ∃ y3, 0 = m + y3 * (0 + 1) := Classical.byContradiction fun hn => hall ⟨0, 0, hn⟩
        obtain ⟨y3, hy3⟩ := h0
        have hm0 : m = 0 := by omega
        subst hm0
        exact hall ⟨1, 1, fun ⟨y3', hy3'⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3'; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨2, 0, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨2, 0, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨2, 0, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨2, 0, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => by
        have h0 : ∃ y3, 0 + 1 = m * (y3 + 0) := Classical.byContradiction fun hn => hall ⟨0, 0, hn⟩
        obtain ⟨y3, hy3⟩ := h0
        have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right hy3.symm
        subst hm1
        exact hall ⟨2, 0, fun ⟨y3', hy3'⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3'; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨m + 2, 1, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨0, m + 2, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨0, 2, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => by
        have h0 : ∃ y3, 0 + 0 = m * (y3 + 1) := Classical.byContradiction fun hn => hall ⟨0, 0, hn⟩
        obtain ⟨y3, hy3⟩ := h0
        have hm0 : m = 0 := by rcases Nat.mul_eq_zero.mp hy3.symm with h | h <;> omega
        subst hm0
        exact hall ⟨1, 0, fun ⟨y3', hy3'⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3'; omega⟩
    · exact bound13_of_unsat fun m hall => by
        have h0 : ∃ y3, 0 * 0 = m * (y3 + 1) := Classical.byContradiction fun hn => hall ⟨0, 0, hn⟩
        obtain ⟨y3, hy3⟩ := h0
        have hm0 : m = 0 := by rcases Nat.mul_eq_zero.mp hy3.symm with h | h <;> omega
        subst hm0
        exact hall ⟨1, 1, fun ⟨y3', hy3'⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3'; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨0, 2, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨1, m + 1, fun ⟨y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, by
        simp only [Formula.eval, Term.eval, extendEnv]
        have : (y2 + 1) * 1 ≤ (y2 + 1) * (y1 + 1) := Nat.mul_le_mul_left _ (by omega); omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
  · simp only [List.mem_flatMap, List.mem_range] at hg_and
    rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
    have hg_sa : g ∈ s13AndsAt 2 8 sa := by simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3c (mem_s13WrapEx3c (mem_s13WrapEx3c (mem_s13WrapNot3c hg_sa hnot3) huse2) huse1) hnot1
    match sa with
    | 0 => simp [enumPrunedFormulas_zero3c] at ha
    | 1 => simp [enumPrunedFormulas_one3c] at ha
    | 2 => simp [enumPrunedFormulas_two3c] at ha
    | 3 => exact bound13_of_fast3c_nil s13_notExEx_not_and_3_fast hmem hu hp
    | 4 => exact bound13_of_fast3c_nil s13_notExEx_not_and_4_fast hmem hu hp
    | _ + 5 => omega

end RayoFOA
