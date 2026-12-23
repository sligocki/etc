import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 3b: `not(ex(ex(eq)))` and `not(ex(ex(and)))`

Uses fast pipeline `dsFast3b` (omitting `evalDecider 10 18`) with
`Elab.async false` and source-level LHS splitting for `sa = 1`.
All 37 holdouts (22 in `notExEx_eq` + 15 in `notExEx_and`) are discharged.
0 `sorry`.
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def dsFast3b : List Decider :=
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

private def holdoutsFast3b (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe dsFast3b .both 18 l

private theorem holdoutsFast3b_append (l1 l2 : List (Formula 0)) :
    holdoutsFast3b (l1 ++ l2) = holdoutsFast3b l1 ++ holdoutsFast3b l2 := by
  simp [holdoutsFast3b, holdoutsPipelineSafe, List.filter_append]

private theorem s13WrapEx_append3b {d : Nat} (l1 l2 : List (Formula (d + 1))) :
    s13WrapEx (l1 ++ l2) = s13WrapEx l1 ++ s13WrapEx l2 := by
  simp [s13WrapEx, List.flatMap_append]

private theorem s13WrapNot_append3b {d : Nat} (l1 l2 : List (Formula d)) :
    s13WrapNot (l1 ++ l2) = s13WrapNot l1 ++ s13WrapNot l2 := by
  simp [s13WrapNot, List.flatMap_append]

private theorem bound13_of_fast3b_nil {l : List (Formula 0)}
    (h : holdoutsFast3b l = []) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  have hb : (runPipeline dsFast3b .both 18 φ).bounds .both 18 = true := by
    by_cases hc : (runPipeline dsFast3b .both 18 φ).bounds .both 18 = true
    · exact hc
    · exfalso
      have hmem : φ ∈ holdoutsFast3b l := by
        simp only [holdoutsFast3b, holdoutsPipelineSafe, List.mem_filter]
        exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
      rw [h] at hmem; cases hmem
  have hv := runPipeline_sound dsFast3b .both 18 φ
  simp only [Verdict.bounds, Bool.and_eq_true] at hb
  exact ⟨fun m hm => Verdict.boundsRayo_sound hv hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound hv hb.2 m hm⟩

private theorem bound13_of_fast3b_list {l res : List (Formula 0)}
    (h : holdoutsFast3b l = res) {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hres : φ ∈ res → (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18)) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  by_cases hc : (runPipeline dsFast3b .both 18 φ).bounds .both 18 = true
  · have hv := runPipeline_sound dsFast3b .both 18 φ
    simp only [Verdict.bounds, Bool.and_eq_true] at hc
    exact ⟨fun m hm => Verdict.boundsRayo_sound hv hc.1 m hm,
           fun m hm => Verdict.boundsMayo_sound hv hc.2 m hm⟩
  · have hmem : φ ∈ holdoutsFast3b l := by
      simp only [holdoutsFast3b, holdoutsPipelineSafe, List.mem_filter]
      exact ⟨⟨⟨hl, hu⟩, hp⟩, by simp [hc]⟩
    rw [h] at hmem
    exact hres hmem

private theorem sq_ne_succ_mul_succ3b (v k : Nat) : v * v ≠ v * (k + 1) + 1 := by
  intro h
  cases v with
  | zero => simp at h
  | succ v' =>
    cases v' with
    | zero => simp at h
    | succ v'' =>
      have h1 : (v'' + 2) * (v'' + 2) % (v'' + 2) = 0 := Nat.mul_mod_right _ _
      rw [h, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h1
      omega

private theorem sq_ne_succ_mul_pos3b (v k : Nat) : v * v ≠ (v + 1) * (k + 1) := by
  intro h
  cases v with
  | zero => simp at h
  | succ v' =>
    have h1 : (v' + 1) * (v' + 1) % (v' + 2) = 1 := by
      have : (v' + 1) * (v' + 1) = (v' + 2) * v' + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h, Nat.mul_mod_right] at h1
    omega

private theorem sq_ne_consec3b (a b : Nat) (h : b * b = (a + 1) * (a + 2)) : False := by
  by_cases hle : b ≤ a + 1
  · have : b * b ≤ (a + 1) * (a + 1) := Nat.mul_le_mul hle hle
    have : (a + 1) * (a + 1) < (a + 1) * (a + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · have hge : a + 2 ≤ b := by omega
    have : (a + 2) * (a + 2) ≤ b * b := Nat.mul_le_mul hge hge
    have : (a + 1) * (a + 2) < (a + 2) * (a + 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

/-! ## `not(ex(ex(eq)))` (22 holdouts) -/

private def s13EqsLhs2_9_3b (a : Term 2) : List (Formula 2) :=
  (enumPrunedTerms 2 8).flatMap fun b =>
    if 1 < 8 || a.cmp b == .lt then [.eq a b] else []

private def s13_notExEx_eq_1_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.var 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 1))))))) ]

private theorem s13_notExEx_eq_1_zero :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs2_9_3b .zero)))) = [] := by decide +kernel
private theorem s13_notExEx_eq_1_v0 :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs2_9_3b (.var 0))))) = [] := by decide +kernel
private theorem s13_notExEx_eq_1_v1 :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs2_9_3b (.var 1))))) = [] := by decide +kernel
private theorem s13_notExEx_eq_1_v2 :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsLhs2_9_3b (.var 2))))) =
      s13_notExEx_eq_1_list := by decide +kernel

private theorem enumPrunedTerms_2_1_3b :
    enumPrunedTerms 2 1 = [.zero, .var 0, .var 1, .var 2] := rfl

private theorem s13_notExEx_eq_1_fast :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 2 9 1)))) = s13_notExEx_eq_1_list := by
  have heq : s13EqsAt 2 9 1 =
      s13EqsLhs2_9_3b .zero ++ (s13EqsLhs2_9_3b (.var 0) ++ (s13EqsLhs2_9_3b (.var 1) ++ s13EqsLhs2_9_3b (.var 2))) := by
    simp only [s13EqsAt, enumPrunedTerms_2_1_3b, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs2_9_3b]
  rw [heq]
  simp only [s13WrapEx_append3b, s13WrapNot_append3b, holdoutsFast3b_append,
    s13_notExEx_eq_1_zero, s13_notExEx_eq_1_v0, s13_notExEx_eq_1_v1, s13_notExEx_eq_1_v2,
    List.nil_append]

private theorem s13_notExEx_eq_2_fast :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 2 9 2)))) = [] := by decide +kernel

private def s13_notExEx_eq_3_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.succ (.add (.var 1) (.var 2))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.var 0) (.add (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.succ (.var 1)) (.succ (.var 2)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.succ (.var 1))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.add (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 0) (.succ (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 2) (.succ (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 0)) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.succ (.add (.var 2) (.add (.var 0) (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.mul (.var 2) (.succ (.add (.var 0) (.var 1)))))))
  ]

private theorem s13_notExEx_eq_3_fast :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 2 9 3)))) =
      s13_notExEx_eq_3_list := by decide +kernel

private def s13_notExEx_eq_4_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.succ (.succ (.succ (.var 0)))) (.mul (.var 0) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 0) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.add (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 1) (.var 1))) (.add (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.var 1) (.add (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.var 1) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.var 1) (.add (.var 1) (.var 2))))))
  ]

private theorem s13_notExEx_eq_4_fast :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 2 9 4)))) =
      s13_notExEx_eq_4_list := by decide +kernel

theorem s13_notExEx_eq_bound_fast (sa : Nat) (hsa : sa < 9 / 2 + 1) (φ : Formula 0)
    (hl : φ ∈ s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 2 9 sa))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  match sa with
  | 0 =>
    have h0 : s13EqsAt 2 9 0 = [] := rfl
    simp [h0, s13WrapEx, s13WrapNot] at hl
  | 1 =>
    refine bound13_of_fast3b_list s13_notExEx_eq_1_fast hl hu hp fun h => ?_
    simp only [s13_notExEx_eq_1_list, List.mem_cons, List.not_mem_nil, or_false] at h; subst h
    exact bound13_of_witness 5 (by omega) fun ⟨y1, y2, h⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      match y2, y1 with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => simp at h
      | y2' + 3, _ => have : 3 * 3 ≤ (y2' + 3) * (y2' + 3) := Nat.mul_le_mul (by omega) (by omega); omega
      | _, y1' + 2 => have : 2 * 3 ≤ (y1' + 2) * (y1' + 2 + 1) := Nat.mul_le_mul (by omega) (by omega); omega
  | 2 => exact bound13_of_fast3b_nil s13_notExEx_eq_2_fast hl hu hp
  | 3 =>
    refine bound13_of_fast3b_list s13_notExEx_eq_3_fast hl hu hp fun h => ?_
    simp only [s13_notExEx_eq_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_unsat fun m hno => hno ⟨m * m + 5 * m + 6, m + 3, by
        simp only [Formula.eval, Term.eval, extendEnv]; simp only [Nat.add_mul, Nat.mul_add]; omega⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
        sq_ne_succ_mul_succ3b y2 y1 (by simpa [Formula.eval, Term.eval, extendEnv] using h)
    · exact bound13_of_unsat fun m hno => hno ⟨m + 2, m + 2, by
        simp only [Formula.eval, Term.eval, extendEnv]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega⟩
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨4 * m' + 1, 2 * (m' + 1), ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
          have h2 : (m' + 1) * (4 * m' + 1 + 3) = 4 * ((m' + 1) * (m' + 1)) := by
            have : 4 * m' + 1 + 3 = 4 * (m' + 1) := by omega
            rw [this, Nat.mul_left_comm]
          rw [h1, h2]
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨3 * m' + 2, 2 * (m' + 1), ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
          have h2 : (m' + 1) * (3 * m' + 2 + (m' + 1) + 1) = 4 * ((m' + 1) * (m' + 1)) := by
            have : 3 * m' + 2 + (m' + 1) + 1 = 4 * (m' + 1) := by omega
            rw [this, Nat.mul_left_comm]
          rw [h1, h2]
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
        sq_ne_succ_mul_succ3b y2 y1 (by simp only [Formula.eval, Term.eval, extendEnv] at h; omega)
    · exact bound13_of_witness 2 (by omega) fun ⟨y1, y2, h⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h
        match y2 with
        | 0 | 1 => simp at h; omega
        | y2' + 2 =>
          have h1 : (y2' + 2) * (y2' + 2) % (y2' + 3) = 1 := by
            have : (y2' + 2) * (y2' + 2) = (y2' + 3) * (y2' + 1) + 1 := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h1
          omega
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨4 * m' + 2, 2 * (m' + 1), ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
          have h2 : (m' + 1) + (m' + 1) * (4 * m' + 2 + 1) = 4 * ((m' + 1) * (m' + 1)) := by
            have : (m' + 1) + (m' + 1) * (4 * m' + 2 + 1) = (m' + 1) * (4 * (m' + 1)) := by
              rw [show 4 * (m' + 1) = 1 + (4 * m' + 2 + 1) by omega, Nat.mul_add, Nat.mul_one]
              simp only [Nat.mul_add, Nat.mul_one]
            rw [this, Nat.mul_left_comm]
          rw [h1, h2]
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
        sq_ne_succ_mul_pos3b y2 y1 (by simpa [Formula.eval, Term.eval, extendEnv] using h)
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
        sq_ne_succ_mul_pos3b y2 y1 (by simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm (y1 + 1) (y2 + 1)] at h; exact h)
    · exact bound13_of_witness 2 (by omega) fun ⟨y1, y2, h⟩ =>
        sq_ne_consec3b y1 y2 (by simpa [Formula.eval, Term.eval, extendEnv] using h)
    · exact bound13_of_unsat fun m hno => hno ⟨m + 2, m * m + 2 * m + 1, by
        simp only [Formula.eval, Term.eval, extendEnv]; simp only [Nat.add_mul, Nat.mul_add]; omega⟩
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨2 * (m' + 1), 2 * m' + 1, ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
          have h2 : (m' + 1) * (2 * m' + 1 + 2 * (m' + 1) + 1) = 4 * ((m' + 1) * (m' + 1)) := by
            have : 2 * m' + 1 + 2 * (m' + 1) + 1 = 4 * (m' + 1) := by omega
            rw [this, Nat.mul_left_comm]
          rw [h1, h2]
  | 4 =>
    refine bound13_of_fast3b_list s13_notExEx_eq_4_fast hl hu hp fun h => ?_
    simp only [s13_notExEx_eq_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_witness 5 (by omega) fun ⟨y1, y2, h⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h
        match y2 with
        | 0 => simp at h
        | 1 => simp at h
        | y2' + 2 => have : (y2' + 2) * 5 ≤ (y2' + 2) * (y1 + 5) := Nat.mul_le_mul_left _ (by omega); omega
    · exact bound13_of_witness 3 (by omega) fun ⟨y1, y2, h⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h
        match y2 with
        | 0 => simp at h
        | 1 => simp at h
        | y2' + 2 =>
          have h1 : ((y2' + 2) * (y2' + 2) + 1) % (y2' + 2) = 1 := by
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h, Nat.mul_mod_right] at h1; omega
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨2, 1, rfl⟩
        | succ m' =>
          refine hno ⟨m' * m' + 1, m' * m' + m' + 1, ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          have : (m' * m' + m' + 1) * (m' * m' + m' + 1) + 1 =
              (m' * m' + 1) * (m' * m' + m' + 1 + (m' + 1)) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            have h1 : m' * (m' * m') = m' * m' * m' := (Nat.mul_assoc m' m' m').symm
            have h2 : m' * (m' * m' * m') = (m' * m') * (m' * m') := by
              rw [Nat.mul_assoc m' m' m', ← Nat.mul_assoc]
            have h3 : (m' * m') * (m' * 2) = 2 * (m' * m' * m') := by rw [Nat.mul_comm m' 2, Nat.mul_left_comm]
            omega
          exact this
    · exact bound13_of_unsat fun m hno => by
        match m with
        | 0 => exact hno ⟨2, 1, rfl⟩
        | 1 => exact hno ⟨1, 1, rfl⟩
        | m' + 2 =>
          refine hno ⟨m', m' + 1, ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    · exact bound13_of_unsat fun m hno => by
        match m with
        | 0 => exact hno ⟨1, 2, rfl⟩
        | 1 => exact hno ⟨1, 1, rfl⟩
        | m' + 2 =>
          refine hno ⟨m' + 1, m', ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨m' + 1, 2 * m' + 1, ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          rw [show 2 * m' + 1 + 1 = (m' + 1) + (m' + 1) by omega]
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨m' + 1, m' * m' + 2 * m', ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          congr 1; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    · exact bound13_of_unsat fun m hno => by
        cases m with
        | zero => exact hno ⟨0, 0, rfl⟩
        | succ m' =>
          refine hno ⟨m' + 1, 2 * m' + 1, ?_⟩
          simp only [Formula.eval, Term.eval, extendEnv]
          rw [show 2 * m' + 1 + 1 = (m' + 1) + (m' + 1) by omega]
  | _ + 5 => omega

/-! ## `not(ex(ex(and)))` (15 holdouts) -/

private theorem s13_notExEx_and_3_fast :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13AndsAt 2 9 3)))) = [] := by decide +kernel

private def s13_notExEx_and_4_list : List (Formula 0) :=
  [ .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.var 2) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq .zero (.var 0))) (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 0) (.add (.var 2) (.var 2))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 0) (.mul (.var 2) (.var 2))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 2) (.add (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 2) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq .zero (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.succ (.succ (.var 0)))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.add (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.and (.not (.eq (.var 0) (.var 2))) (.eq (.var 2) (.mul (.var 0) (.var 1))))))
  ]

private theorem s13_notExEx_and_4_fast :
    holdoutsFast3b (s13WrapNot (s13WrapEx (s13WrapEx (s13AndsAt 2 9 4)))) =
      s13_notExEx_and_4_list := by decide +kernel

theorem s13_notExEx_and_bound_fast (sa : Nat) (hsa : sa < 9 / 2 + 1) (φ : Formula 0)
    (hl : φ ∈ s13WrapNot (s13WrapEx (s13WrapEx (s13AndsAt 2 9 sa))))
    (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  match sa with
  | 0 => have h0 : s13AndsAt 2 9 0 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 1 => have h0 : s13AndsAt 2 9 1 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 2 => have h0 : s13AndsAt 2 9 2 = [] := rfl; simp [h0, s13WrapEx, s13WrapNot] at hl
  | 3 => exact bound13_of_fast3b_nil s13_notExEx_and_3_fast hl hu hp
  | 4 =>
    refine bound13_of_fast3b_list s13_notExEx_and_4_fast hl hu hp fun h => ?_
    simp only [s13_notExEx_and_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound13_of_witness 2 (by omega) fun ⟨y1, y2, _, h2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h2
        match y2 with
        | 0 | 1 => simp at h2
        | y2' + 2 => have : 2 * 2 ≤ (y2' + 2) * (y2' + 2) := Nat.mul_le_mul (by omega) (by omega); omega
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
    · exact bound13_of_unsat fun m hno => hno ⟨2 * m + 1, 2 * m, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_unsat fun m hno => hno ⟨m * m + 1, m * m, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, _, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h2; omega
    · exact bound13_of_witness 2 (by omega) fun ⟨y1, y2, _, h2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h2
        match y2 with
        | 0 | 1 => simp at h2
        | y2' + 2 => have : 2 * 2 ≤ (y2' + 2) * (y2' + 2) := Nat.mul_le_mul (by omega) (by omega); omega
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h1, h2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
        have hy2 := Nat.eq_one_of_mul_eq_one_right h2.symm
        have hy1 := Nat.eq_one_of_mul_eq_one_left h2.symm
        omega
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
    · exact bound13_of_unsat fun m hno => hno ⟨m + 3, m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · exact bound13_of_unsat fun m hno => hno ⟨2 * (m + 1), m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_unsat fun m hno => hno ⟨(m + 1) * (m + 1), m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp [Formula.eval, Term.eval, extendEnv]⟩
    · exact bound13_of_unsat fun m hno => hno ⟨2 * m + 1, m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
    · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
    · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h1, h2⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
        have hy2 := Nat.eq_one_of_mul_eq_one_right h2.symm
        omega
  | _ + 5 => omega

end RayoFOA
