import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 3a: `not(ex(not(and)))` and `not(ex(not(ex(...))))`

Uses fast pipeline `dsFast3a` (omitting `evalDecider 10 18`) with
`Elab.async false` and inner-constructor sub-slicing so peak RAM stays low.
All 35 holdouts (6 in `notExNot_and` + 29 in `notExNot_ex`) are discharged.
0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast3a : List Decider :=
  [ pnfDecider, higherLinearElimDecider, forallExOvershootAndModDecider, forallExNeqWitnessDecider
  , notExParamExtDecider, notExAndWitnessDecider, notExExModAndOvershootDecider
  , freeVarDecider, evalDecider 2 3, polyQFDecider, univInstDecider, innerExTautDecider
  , conjDecider 18, conjSubstDecider, conjSubst2Decider, unitSuccDecider, bivModDecider
  , multiVarModDecider, notExAddBoundDecider 18, higherDecider, higherExtDecider
  , forallExUnsatDecider, forallExBoundDecider 18, exNotExDecider, paramWitnessDecider
  , notExExParamWitnessDecider, notExNotExParamDecider, notExExDom2Decider, notExExGridDecider 3
  , forallExDom2Decider, forallExDiv2DomDecider, exForallEqBoundDecider 18, exForallEq2Decider
  , exNotExExDomDecider, exNotExExGridDomDecider, exExPosDecider, exExPosXSplitDecider
  , polyPosDecider, evalExactDecider 3 12 18 ]

private def holdoutsFast3a (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast3a .both 18 l

private theorem bound13_of_fast3a_nil {l : List (Formula 0)}
    (h : holdoutsFast3a l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast3a .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast3a .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast3a l := by
        simp only [holdoutsFast3a, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast3a .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private theorem bound13_of_fast3a_list {l res : List (Formula 0)}
    (h : holdoutsFast3a l = res) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hres : φ ∈ res → (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18)) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  by_cases hc : (runPipeline dsFast3a .both 18 φ).bounds .both 18 = true
  · have hv := runPipeline_sound dsFast3a .both 18 φ
    simp only [Verdict.bounds, Bool.and_eq_true] at hc
    exact ⟨fun m hm => Verdict.boundsRayo_sound hv hc.1 m hm,
           fun m hm => Verdict.boundsMayo_sound hv hc.2 m hm⟩
  · have hmem : φ ∈ holdoutsFast3a l := by
      simp only [holdoutsFast3a, holdoutsPipelineSafe, List.mem_filter]
      exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
    rw [h] at hmem
    exact hres hmem

private theorem sq_ne_consec (a b : Nat) (h : b * b = (a + 1) * (a + 2)) : False := by
  by_cases hle : b ≤ a + 1
  · have : b * b ≤ (a + 1) * (a + 1) := Nat.mul_le_mul hle hle
    have : (a + 1) * (a + 1) < (a + 1) * (a + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · have hge : a + 2 ≤ b := by omega
    have : (a + 2) * (a + 2) ≤ b * b := Nat.mul_le_mul hge hge
    have : (a + 1) * (a + 2) < (a + 2) * (a + 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

/-! ## `not(ex(not(and)))` (`sa = 3, 4`) -/

private def s13_notExNot_and_3_list : List (Formula 0) :=
  [ .not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.eq (.var 1) (.add (.var 0) (.var 0)))))))
  , .not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.eq (.var 1) (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.eq (.var 1) (.mul (.var 0) (.var 2)))))))
  ]

private theorem s13_notExNot_and_3_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 1 9 3)))) =
      s13_notExNot_and_3_list := by decide +kernel

theorem s13_notExNot_and_3_bound (φ : Formula 0)
    (hl : φ ∈ s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 1 9 3))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  refine bound13_of_fast3a_list s13_notExNot_and_3_fast hl hu hp fun h => ?_
  simp only [s13_notExNot_and_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno =>
      hno ⟨1, fun ⟨_, y2, hy2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy2; omega⟩
  · exact bound13_of_unsat fun m hno => hno ⟨2, fun ⟨_, y2, hy2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy2
      match y2 with
      | 0 | 1 => simp at hy2
      | y' + 2 => have : 2 * 2 ≤ (y' + 2) * (y' + 2) := Nat.mul_le_mul (by omega) (by omega); omega⟩
  · exact bound13_of_unsat fun m hno =>
      hno ⟨1, fun ⟨h0, y2, hy2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h0 hy2; rw [← h0] at hy2; omega⟩

private def s13_notExNot_and_4_list : List (Formula 0) :=
  [ .not (.ex (.not (.and (.eq (.var 1) (.succ .zero)) (.ex (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.var 1))) (.not (.eq (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.not (.and (.not (.eq .zero (.var 1))) (.ex (.not (.eq (.var 0) (.var 1)))))))
  ]

private theorem s13_notExNot_and_4_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 1 9 4)))) =
      s13_notExNot_and_4_list := by decide +kernel

theorem s13_notExNot_and_4_bound_fast (φ : Formula 0)
    (hl : φ ∈ s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 1 9 4))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  refine bound13_of_fast3a_list s13_notExNot_and_4_fast hl hu hp fun h => ?_
  simp only [s13_notExNot_and_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound13_of_witness 1 (by omega) fun ⟨y, hno⟩ =>
      hno ⟨rfl, ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, fun ⟨h0, _⟩ => h0 rfl⟩
      | succ m' => exact hno ⟨m', fun ⟨_, h1⟩ => h1 rfl⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y, hno⟩ =>
      hno ⟨by simp [Formula.eval, Term.eval, extendEnv], ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩

/-! ## `not(ex(not(ex(...))))` (29 holdouts across inner `eq`, `not`, `ex`, `and`) -/

private theorem s13_notExNot_ex_eq_1_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 8 1))))) = [] := by decide +kernel
private theorem s13_notExNot_ex_eq_2_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 8 2))))) = [] := by decide +kernel

private def s13_notExNot_ex_eq_3_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.var 1) (.succ (.var 2))))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.succ (.var 2))))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 1) (.mul (.var 1) (.var 2)))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.var 2)))))))
  , .not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.succ (.succ (.succ (.var 0)))))))))
  ]

private theorem s13_notExNot_ex_eq_3_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 8 3))))) =
      s13_notExNot_ex_eq_3_list := by decide +kernel

private def s13_notExNot_ex_eq_4_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.eq (.succ (.succ (.succ (.var 0)))) (.mul (.var 2) (.succ (.var 1)))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.succ (.var 0))) (.mul (.var 1) (.succ (.var 2)))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.succ (.var 1))) (.mul (.var 1) (.succ (.var 2)))))))
  ]

private theorem s13_notExNot_ex_eq_4_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13EqsAt 2 8 4))))) =
      s13_notExNot_ex_eq_4_list := by decide +kernel

private def s13_notExNot_ex_not_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.not (.ex (.eq (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.var 2) (.add (.var 0) (.mul (.var 1) (.var 3)))))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 3)))))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.var 2) (.mul (.var 3) (.add (.var 0) (.var 1)))))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.var 3) (.mul (.var 2) (.add (.var 0) (.var 1)))))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))))
  , .not (.ex (.not (.ex (.not (.ex (.eq (.add (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))))))
  , .not (.ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.succ (.var 2))))))))
  , .not (.ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.not (.eq (.var 1) (.var 2))))))))
  ]

private theorem s13_notExNot_ex_not_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapNot (enumPrunedFormulas 2 8)))))) =
      s13_notExNot_ex_not_list := by decide +kernel

private def s13_notExNot_ex_ex_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 3) (.succ (.add (.var 0) (.var 1)))))))))
  , .not (.ex (.not (.ex (.ex (.eq (.var 2) (.mul (.var 3) (.succ (.mul (.var 0) (.var 1)))))))))
  , .not (.ex (.not (.ex (.ex (.eq (.succ (.var 3)) (.add (.var 0) (.add (.var 1) (.var 2))))))))
  , .not (.ex (.not (.ex (.ex (.eq (.succ (.var 3)) (.mul (.var 0) (.add (.var 1) (.var 2))))))))
  , .not (.ex (.not (.ex (.ex (.eq (.succ (.var 3)) (.add (.var 2) (.add (.var 0) (.var 1))))))))
  , .not (.ex (.not (.ex (.ex (.eq (.succ (.var 3)) (.add (.var 2) (.mul (.var 0) (.var 1))))))))
  , .not (.ex (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3)))))))))
  , .not (.ex (.not (.ex (.ex (.not (.eq (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 1)))))))))
  ]

private theorem s13_notExNot_ex_ex_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13WrapEx (enumPrunedFormulas 3 8)))))) =
      s13_notExNot_ex_ex_list := by decide +kernel

private theorem s13_notExNot_ex_and_3_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 2 8 3))))) = [] := by decide +kernel

private def s13_notExNot_ex_and_4_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.eq (.var 0) (.succ (.var 2)))))))
  , .not (.ex (.not (.ex (.and (.eq (.var 0) (.succ (.var 1))) (.eq (.var 2) (.succ (.var 0)))))))
  , .not (.ex (.not (.ex (.and (.eq (.var 2) (.succ (.var 0))) (.not (.eq (.var 0) (.var 1)))))))
  , .not (.ex (.not (.ex (.and (.not (.eq (.var 0) (.var 1))) (.not (.eq (.var 0) (.var 2)))))))
  ]

private theorem s13_notExNot_ex_and_4_fast :
    holdoutsFast3a (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (s13AndsAt 2 8 4))))) =
      s13_notExNot_ex_and_4_list := by decide +kernel

private theorem mem_s13WrapNot3a {d : Nat} {l : List (Formula d)} {f : Formula d}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ s13WrapNot l := by
  simp only [s13WrapNot, List.mem_flatMap]; exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_s13WrapEx3a {d : Nat} {l : List (Formula (d + 1))} {f : Formula (d + 1)}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) :
    Formula.ex f ∈ s13WrapEx l := by
  simp only [s13WrapEx, List.mem_flatMap]; exact ⟨f, hf, by simp [huse]⟩

private theorem enumPrunedTerms_zero3a (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero3a (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one3a (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two3a (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

private theorem of_mem_s13WrapNot3a {d : Nat} {l : List (Formula d)} {φ : Formula d}
    (h : φ ∈ s13WrapNot l) : ∃ f ∈ l, f.isNot = false ∧ φ = .not f := by
  simp only [s13WrapNot, List.mem_flatMap] at h
  rcases h with ⟨f, hf, hrf⟩
  split at hrf
  · simp at hrf
  · rename_i hnot
    simp only [List.mem_singleton] at hrf
    exact ⟨f, hf, by cases hn : f.isNot with | false => rfl | true => exact absurd hn hnot, hrf⟩

private theorem of_mem_s13WrapEx3a {d : Nat} {l : List (Formula (d + 1))} {φ : Formula d}
    (h : φ ∈ s13WrapEx l) : ∃ f ∈ l, (f.usesVarAt 0 && !f.isSplittableAnd) = true ∧ φ = .ex f := by
  simp only [s13WrapEx, List.mem_flatMap] at h
  rcases h with ⟨f, hf, hrf⟩
  split at hrf
  · rename_i huse
    simp only [List.mem_singleton] at hrf
    exact ⟨f, hf, huse, hrf⟩
  · simp at hrf

theorem s13_notExNot_ex_bound_fast (φ : Formula 0)
    (hl : φ ∈ s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (enumPrunedFormulas 2 9)))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  obtain ⟨f1, hf1, hnot1', hφ1⟩ := of_mem_s13WrapNot3a hl
  obtain ⟨f2, hf2, huse1, hφ2⟩ := of_mem_s13WrapEx3a hf1
  obtain ⟨f3, hf3, hnot3', hφ3⟩ := of_mem_s13WrapNot3a hf2
  obtain ⟨g, hg, huse2, hφ4⟩ := of_mem_s13WrapEx3a hf3
  have hφ_eq : φ = (((g.ex).not).ex).not := by rw [hφ1, hφ2, hφ3, hφ4]
  rw [hφ2, hφ3, hφ4] at hnot1'
  rw [hφ3, hφ4] at huse1
  rw [hφ4] at hnot3'
  rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
  simp only [List.mem_append] at hg
  rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
  · simp at htaut
  · simp only [List.mem_flatMap, List.mem_range] at hg_eq
    rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hrg⟩
    have hg_sa : g ∈ s13EqsAt 2 8 sa := by simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hrg⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3a (mem_s13WrapEx3a (mem_s13WrapNot3a (mem_s13WrapEx3a hg_sa huse2) hnot3') huse1) hnot1'
    match sa with
    | 0 => simp [enumPrunedTerms_zero3a] at ha
    | 1 => exact bound13_of_fast3a_nil s13_notExNot_ex_eq_1_fast hmem hu hp
    | 2 => exact bound13_of_fast3a_nil s13_notExNot_ex_eq_2_fast hmem hu hp
    | 3 =>
      refine bound13_of_fast3a_list s13_notExNot_ex_eq_3_fast hmem hu hp fun h => ?_
      simp only [s13_notExNot_ex_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact bound13_of_unsat fun m hall => by
          have h1 : ∃ a, a * a = 1 * (m + 1) + 1 := Classical.byContradiction fun hn => hall ⟨1, hn⟩
          have h4 : ∃ b, b * b = 4 * (m + 1) + 1 := Classical.byContradiction fun hn => hall ⟨4, hn⟩
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h4
          have hsq : b * b + 3 = (2 * a) * (2 * a) := by
            have : (2 * a) * (2 * a) = 4 * (a * a) := by rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
            omega
          by_cases hle : b + 1 ≤ 2 * a
          · match h2a : 2 * a - b with
            | 0 => omega
            | 1 =>
              have : 2 * a = b + 1 := by omega
              rw [this] at hsq
              simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hsq
              have hb1 : b = 1 := by omega
              have ha1 : a = 1 := by omega
              rw [ha1] at ha; omega
            | d + 2 =>
              have : b + 2 ≤ 2 * a := by omega
              have : (b + 2) * (b + 2) ≤ (2 * a) * (2 * a) := Nat.mul_le_mul this this
              simp only [Nat.add_mul, Nat.mul_add] at this
              omega
          · have : 2 * a ≤ b := by omega
            have : (2 * a) * (2 * a) ≤ b * b := Nat.mul_le_mul this this
            omega
      · exact bound13_of_unsat fun m hall => by
          have h3 : ∃ b, b * b = (m + 3) * (m + 2) := Classical.byContradiction fun hn => hall ⟨m + 3, hn⟩
          obtain ⟨b, hb⟩ := h3
          exact sq_ne_consec (m + 1) b (by rw [hb, Nat.mul_comm])
      · exact bound13_of_unsat fun m hall => by
          have h2 : ∃ b, b * b = (m + 2) + (m + 2) * m := Classical.byContradiction fun hn => hall ⟨m + 2, hn⟩
          obtain ⟨b, hb⟩ := h2
          exact sq_ne_consec m b (by rw [hb]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega)
      · exact bound13_of_unsat fun m hall => by
          have h2 : ∃ b, b * b = (m + 1 + 1) * (m + 1) := Classical.byContradiction fun hn => hall ⟨m + 1, hn⟩
          obtain ⟨b, hb⟩ := h2
          exact sq_ne_consec m b (by rw [hb, Nat.mul_comm])
      · exact bound13_of_witness 4 (by omega) fun ⟨y1, hno⟩ =>
          hno ⟨y1, by simp [Formula.eval, Term.eval, extendEnv]⟩
    | 4 =>
      refine bound13_of_fast3a_list s13_notExNot_ex_eq_4_fast hmem hu hp fun h => ?_
      simp only [s13_notExNot_ex_eq_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact bound13_of_witness 3 (by omega) fun ⟨y1, hno⟩ =>
          hno ⟨3 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact bound13_of_unsat fun m hall => by
          have h1 : ∃ a, a * (a + 1) = 1 * (m + 1) := Classical.byContradiction fun hn => hall ⟨1, hn⟩
          have h4 : ∃ b, b * (b + 1) = 4 * (m + 1) := Classical.byContradiction fun hn => hall ⟨4, hn⟩
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h4
          have ha_pos : 1 ≤ a := by cases a with | zero => simp at ha | succ _ => omega
          have h4a : 4 * (a * (a + 1)) = 4 * (a * a) + 4 * a := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
          have hlow : (2 * a) * (2 * a + 1) < b * (b + 1) := by
            have hsq : (2 * a) * (2 * a) = 4 * (a * a) := by rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
            rw [Nat.mul_add, Nat.mul_one, hsq]; omega
          have hhi : b * (b + 1) < (2 * a + 1) * (2 * a + 2) := by
            have hsq : (2 * a) * (2 * a) = 4 * (a * a) := by rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
            have : (2 * a + 1) * (2 * a + 2) = 4 * (a * a) + 6 * a + 2 := by
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
            omega
          by_cases hle : b ≤ 2 * a
          · have : b * (b + 1) ≤ (2 * a) * (2 * a + 1) := Nat.mul_le_mul hle (by omega)
            omega
          · have : 2 * a + 1 ≤ b := by omega
            have : (2 * a + 1) * (2 * a + 2) ≤ b * (b + 1) := Nat.mul_le_mul this (by omega)
            omega
      · exact bound13_of_unsat fun m hall => by
          have h2 : ∃ b, b * (m + 2 + 1) = (m + 2) * (m + 1) := Classical.byContradiction fun hn => hall ⟨m + 2, hn⟩
          obtain ⟨b, hb⟩ := h2
          have hmod : ((m + 2) * (m + 1)) % (m + 3) = 0 := by rw [← hb]; exact Nat.mul_mod_left b (m + 3)
          have heq : (m + 2) * (m + 1) = (m + 3) * m + 2 := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
          rw [heq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
    | _ + 5 => omega
  · have hg_not' : g ∈ s13WrapNot (enumPrunedFormulas 2 8) := hg_not
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3a (mem_s13WrapEx3a (mem_s13WrapNot3a (mem_s13WrapEx3a hg_not' huse2) hnot3') huse1) hnot1'
    refine bound13_of_fast3a_list s13_notExNot_ex_not_fast hmem hu hp fun h => ?_
    simp only [s13_notExNot_ex_not_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, fun ⟨y3, hy3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, fun ⟨y3, hy3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, fun ⟨y3, hy3⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at hy3
          have : (y1 + 1) * 1 ≤ (y1 + 1) * (y3 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, fun ⟨y3, hy3⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy3; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨2, fun ⟨y3, hy3⟩ => by
          simp only [Formula.eval, Term.eval, extendEnv] at hy3
          cases y1 with
          | zero => simp at hy3
          | succ y1' =>
            have : 1 * 2 ≤ (y1' + 1) * (y3 + 2) := Nat.mul_le_mul (by omega) (by omega)
            omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨0, fun ⟨y2, hno⟩ => hno ⟨y2 * m, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
    · exact bound13_of_unsat fun m hall => hall ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + m, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
  · have hg_ex' : g ∈ s13WrapEx (enumPrunedFormulas 3 8) := hg_ex
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3a (mem_s13WrapEx3a (mem_s13WrapNot3a (mem_s13WrapEx3a hg_ex' huse2) hnot3') huse1) hnot1'
    refine bound13_of_fast3a_list s13_notExNot_ex_ex_fast hmem hu hp fun h => ?_
    simp only [s13_notExNot_ex_ex_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m hall => by
        cases m with
        | zero => exact hall ⟨1, fun ⟨y2, y3, h⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h⟩
        | succ m' => exact hall ⟨0, fun ⟨y2, y3, h⟩ => by
            simp only [Formula.eval, Term.eval, extendEnv] at h
            rcases Nat.mul_eq_zero.mp h.symm with h1 | h2 <;> omega⟩
    · exact bound13_of_unsat fun m hall => by
        cases m with
        | zero => exact hall ⟨1, fun ⟨y2, y3, h⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h⟩
        | succ m' => exact hall ⟨0, fun ⟨y2, y3, h⟩ => by
            simp only [Formula.eval, Term.eval, extendEnv] at h
            rcases Nat.mul_eq_zero.mp h.symm with h1 | h2 <;> omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨m + 2, fun ⟨y2, y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨m + 2, fun ⟨y2, y3, h⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h
        cases y3 with
        | zero => simp at h
        | succ y3' =>
          have : 1 * (y2 + (m + 2)) ≤ (y3' + 1) * (y2 + (m + 2)) := Nat.mul_le_mul_right _ (by omega)
          omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨m + 2, fun ⟨y2, y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_unsat fun m hall => hall ⟨m + 2, fun ⟨y2, y3, h⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
        hno ⟨y1 + 1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · simp only [List.mem_flatMap, List.mem_range] at hg_and
    rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
    have hg_sa : g ∈ s13AndsAt 2 8 sa := by simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
    have hmem : φ ∈ _ := hφ_eq ▸ mem_s13WrapNot3a (mem_s13WrapEx3a (mem_s13WrapNot3a (mem_s13WrapEx3a hg_sa huse2) hnot3') huse1) hnot1'
    match sa with
    | 0 => simp [enumPrunedFormulas_zero3a] at ha
    | 1 => simp [enumPrunedFormulas_one3a] at ha
    | 2 => simp [enumPrunedFormulas_two3a] at ha
    | 3 => exact bound13_of_fast3a_nil s13_notExNot_ex_and_3_fast hmem hu hp
    | 4 =>
      refine bound13_of_fast3a_list s13_notExNot_ex_and_4_fast hmem hu hp fun h => ?_
      simp only [s13_notExNot_ex_and_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact bound13_of_unsat fun m hall => hall ⟨m + 1, fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
      · exact bound13_of_unsat fun m hall => hall ⟨m, fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
      · exact bound13_of_unsat fun m hall => by
          cases m with
          | zero => exact hall ⟨0, fun ⟨y2, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
          | succ m' => exact hall ⟨m', fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
      · exact bound13_of_witness 0 (by omega) fun ⟨y1, hno⟩ =>
          hno ⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    | _ + 5 => omega

end RayoFOA
