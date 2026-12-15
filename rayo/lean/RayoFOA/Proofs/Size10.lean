import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7
import RayoFOA.Proofs.Size8
import RayoFOA.Proofs.Size9

/-!
# Proof that `Rayo_FOA(10) = 7`

Decomposes `enumPrunedExact 10` (4,533 formulas) symbolically by its top-level
constructors via `enumPrunedFormulas_step`. Only 15 holdouts remain (9 in `¬∃`
and 6 in `∃y1. a = b`), each discharged in a few lines.
-/

namespace RayoFOA

def eqsAt (d s' sa : Nat) : List (Formula d) :=
  (enumPrunedTerms d sa).flatMap fun a =>
    (enumPrunedTerms d (s' - sa)).flatMap fun b =>
      if sa < s' - sa || a.cmp b == .lt then [.eq a b] else []

def andsAt (d s' sa : Nat) : List (Formula d) :=
  (enumPrunedFormulas d sa).flatMap fun a =>
    if a.isTautZero then []
    else (enumPrunedFormulas d (s' - sa)).flatMap fun b =>
      if b.isTautZero then []
      else if sa < s' - sa || a.cmp b == .lt then [.and a b] else []

private def wrapNot10 (l : List (Formula 0)) : List (Formula 0) :=
  l.flatMap fun f => if f.isNot then [] else [.not f]

private def wrapEx10 (l : List (Formula 1)) : List (Formula 0) :=
  l.flatMap fun f => if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []

private def holdouts10 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsOf 7 (l.filter Formula.usesFreeVar)

-- Zero-holdout sub-slices
set_option maxRecDepth 65536 in
private theorem s10_eqs_1 : holdouts10 (eqsAt 0 9 1) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_eqs_2 : holdouts10 (eqsAt 0 9 2) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_eqs_3 : holdouts10 (eqsAt 0 9 3) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_eqs_4 : holdouts10 (eqsAt 0 9 4) = [] := rfl

set_option maxRecDepth 65536 in
private theorem s10_notEqs_1 : holdouts10 (wrapNot10 (eqsAt 0 8 1)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_notEqs_2 : holdouts10 (wrapNot10 (eqsAt 0 8 2)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_notEqs_3 : holdouts10 (wrapNot10 (eqsAt 0 8 3)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_notEqs_4 : holdouts10 (wrapNot10 (eqsAt 0 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
private theorem s10_notAnds_3 : holdouts10 (wrapNot10 (andsAt 0 8 3)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_notAnds_4 : holdouts10 (wrapNot10 (andsAt 0 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
private theorem s10_exEqs_1 : holdouts10 (wrapEx10 (eqsAt 1 8 1)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_exEqs_2 : holdouts10 (wrapEx10 (eqsAt 1 8 2)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_exEqs_4 : holdouts10 (wrapEx10 (eqsAt 1 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
private theorem s10_exNots :
    holdouts10 (wrapEx10 ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.isNot f then [] else [.not f])) = [] := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
private theorem s10_exExs : holdouts10 (wrapEx10 ((enumPrunedFormulas 2 8).flatMap fun f =>
    if Formula.usesVarAt 0 f && !Formula.isSplittableAnd f then [.ex f] else [])) = [] := rfl

set_option maxRecDepth 65536 in
private theorem s10_exAnds_3 : holdouts10 (wrapEx10 (andsAt 1 8 3)) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_exAnds_4 : holdouts10 (wrapEx10 (andsAt 1 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
private theorem s10_ands_3 : holdouts10 (andsAt 0 9 3) = [] := rfl
set_option maxRecDepth 65536 in
private theorem s10_ands_4 : holdouts10 (andsAt 0 9 4) = [] := rfl

-- 9 holdouts in `¬∃`
private def x1 : Term 1 := .var 1
private def y1_1 : Term 1 := .var 0
private def x2 : Term 2 := .var 2
private def y1_2 : Term 2 := .var 1
private def y2_2 : Term 2 := .var 0

private def s10_notEx_list : List (Formula 0) :=
  [ .not (.ex (.eq (.mul x1 x1) (.mul x1 (.succ y1_1)))),
    .not (.ex (.not (.eq (.add y1_1 x1) (.mul y1_1 y1_1)))),
    .not (.ex (.not (.ex (.eq y1_2 (.mul x2 (.succ y2_2)))))),
    .not (.ex (.not (.ex (.eq (.succ x2) (.add y2_2 y1_2))))),
    .not (.ex (.not (.ex (.not (.eq y1_2 (.mul y2_2 x2)))))),
    .not (.ex (.not (.ex (.not (.eq x2 (.mul y2_2 y1_2)))))),
    .not (.ex (.ex (.eq (.add y2_2 x2) (.mul y1_2 y1_2)))),
    .not (.ex (.ex (.eq (.add y1_2 x2) (.mul y2_2 y2_2)))),
    .not (.ex (.and (.eq y1_1 x1) (.ex (.eq y2_2 y1_2)))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem s10_notEx_rfl :
    holdouts10 (wrapNot10 ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.usesVarAt 0 f && !Formula.isSplittableAnd f then [.ex f] else [])) = s10_notEx_list := rfl

private theorem s10_notEx_bound :
    ∀ φ ∈ holdouts10 (wrapNot10 ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.usesVarAt 0 f && !Formula.isSplittableAnd f then [.ex f] else [])),
      ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  rw [s10_notEx_rfl]
  intro φ hφ m ⟨hm, huniq⟩
  simp only [s10_notEx_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; apply hm
    cases m with
    | zero => exact ⟨0, by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
    | succ m' => exact ⟨m', by simp [x1, y1_1, Formula.eval, Term.eval, extendEnv]⟩
  · exfalso; apply hm
    refine ⟨m + 2, ?_⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv]
    have hmul : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  · exfalso; apply hm
    cases m with
    | zero =>
      refine ⟨1, ?_⟩
      rintro ⟨y2, hy2⟩
      simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hy2
    | succ m' =>
      refine ⟨0, ?_⟩
      rintro ⟨y2, hy2⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hy2
      have hpos : 0 < (m' + 1) * (y2 + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos y2)
      omega
  · exfalso; apply hm
    refine ⟨m + 2, ?_⟩
    rintro ⟨y2, hy2⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv] at hy2; omega
  · have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.not (.eq y1_2 (.mul y2_2 x2))))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      apply hv1; refine ⟨v1 + 1, ?_⟩
      simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
      have : (v1 + 1) * k ≥ (v1 + 1) * 1 := Nat.mul_le_mul_left _ hk
      omega
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · have hsat : ∀ k ≥ 1, Sat (.not (.ex (.not (.ex (.not (.eq x2 (.mul y2_2 y1_2))))))) k := by
      intro k hk; rintro ⟨v1, hv1⟩
      apply hv1
      cases v1 with
      | zero => exact ⟨0, by simp [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]; omega⟩
      | succ v1' =>
        refine ⟨k + 1, ?_⟩
        simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
        have : (k + 1) * (v1' + 1) ≥ (k + 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
    have e1 := huniq 1 (hsat 1 (by omega))
    have e2 := huniq 2 (hsat 2 (by omega))
    omega
  · exfalso; apply hm
    refine ⟨m, m * m - m, ?_⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  · exfalso; apply hm
    refine ⟨m * m - m, m, ?_⟩
    simp only [x2, y1_2, y2_2, Formula.eval, Term.eval, extendEnv]
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  · exfalso; exact hm ⟨m, rfl, m, rfl⟩

-- 6 holdouts in `∃y1. a = b` (`sa = 3`)
private def s10_exEq3_list : List (Formula 0) :=
  [ .ex (.eq (.mul y1_1 y1_1) (.succ (.succ (.mul x1 x1)))),
    .ex (.eq (.mul y1_1 y1_1) (.succ (.mul y1_1 (.succ x1)))),
    .ex (.eq (.mul y1_1 y1_1) (.mul (.succ y1_1) (.succ x1))),
    .ex (.eq (.mul x1 x1) (.succ (.succ (.mul y1_1 y1_1)))),
    .ex (.eq (.mul x1 x1) (.succ (.mul x1 (.succ y1_1)))),
    .ex (.eq (.mul x1 x1) (.mul (.succ y1_1) (.succ x1))) ]

set_option maxRecDepth 65536 in
private theorem s10_exEq3_rfl :
    holdouts10 (wrapEx10 (eqsAt 1 8 3)) = s10_exEq3_list := rfl

private theorem s10_no_sq_eq_sq_add2 (a b : Nat) (h : a * a = b * b + 2) : False := by
  have hlt : b < a := by
    match Nat.lt_or_ge b a with
    | Or.inl hlt => exact hlt
    | Or.inr hle =>
      have : a * a ≤ b * b := Nat.mul_le_mul hle hle
      omega
  have hge : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hlt hlt
  have h1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  cases b with
  | zero =>
    match a with
    | 0 | 1 | 2 => simp at h
    | a' + 3 =>
      have h3 : 3 ≤ a' + 3 := by omega
      have : (a' + 3) * (a' + 3) ≥ 3 * 3 := Nat.mul_le_mul h3 h3
      omega
  | succ b' => omega

private theorem s10_no_sq_eq_mul_add1 (a b : Nat) (h : a * a = a * (b + 1) + 1) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hdvd : (a' + 1) ∣ (a' + 1) * (b + 1) + 1 := by rw [← h]; exact Nat.dvd_mul_right _ _
    have h1 : (a' + 1) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right (a' + 1) (b + 1))).mp hdvd
    have ha1 := Nat.eq_one_of_dvd_one h1
    rw [ha1] at h; omega

private theorem s10_no_sq_eq_succ_mul (a b : Nat) (h : a * a = (a + 1) * (b + 1)) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hdvd1 : (a' + 2) ∣ (a' + 1) * (a' + 1) := ⟨b + 1, h⟩
    have hdvd2 : (a' + 2) ∣ (a' + 1) * (a' + 1) + (a' + 1) := by
      refine ⟨a' + 1, ?_⟩
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hdvd : (a' + 2) ∣ (a' + 1) := (Nat.dvd_add_right hdvd1).mp hdvd2
    have hle := Nat.le_of_dvd (Nat.succ_pos a') hdvd
    omega

private theorem s10_exEq3_bound :
    ∀ φ ∈ holdouts10 (wrapEx10 (eqsAt 1 8 3)), ∀ m : Nat, UniqueSol φ m → m ≤ 7 := by
  rw [s10_exEq3_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s10_exEq3_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact s10_no_sq_eq_sq_add2 y m hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact s10_no_sq_eq_mul_add1 y m hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact s10_no_sq_eq_succ_mul y m hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact s10_no_sq_eq_sq_add2 m y hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact s10_no_sq_eq_mul_add1 m y hy
  · exfalso; rcases hm with ⟨y, hy⟩
    simp only [x1, y1_1, Formula.eval, Term.eval, extendEnv] at hy
    exact s10_no_sq_eq_succ_mul m y (by rw [Nat.mul_comm (y + 1) (m + 1)] at hy; exact hy)

-- Main theorem
private theorem mem_holdouts10 {l : List (Formula 0)} {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hd : (!decideBound 7 φ) = true) :
    φ ∈ holdouts10 l := by
  simp only [holdouts10, holdoutsOf, List.mem_filter]
  exact ⟨⟨hl, hu⟩, hd⟩

private theorem mem_wrapNot10 {l : List (Formula 0)} {f : Formula 0}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ wrapNot10 l := by
  simp only [wrapNot10, List.mem_flatMap]
  exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_wrapEx10 {l : List (Formula 1)} {f : Formula 1}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) : Formula.ex f ∈ wrapEx10 l := by
  simp only [wrapEx10, List.mem_flatMap]
  exact ⟨f, hf, by simp [huse]⟩

private theorem enumPrunedTerms_zero (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

theorem rayoFOA_10 : IsRayoFOA 10 7 := by
  apply isRayoFOA_of_prunedExact 10 7 (numeralFormula 7)
    (numeralFormula_size 7)
    (numeralFormula_uniqueSol 7)
  · intro s hs φ hsz m hm
    have hge := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (rayoFOA_8.2 φ hsz m hm) (by omega)
    | 9 => exact Nat.le_trans (rayoFOA_9.2 φ hsz m hm) (by omega)
    | s' + 10 => omega
  · intro φ hφ m hm
    simp only [holdoutsOf, enumPrunedExact, List.mem_filter] at hφ
    rcases hφ with ⟨⟨hmem, hfree⟩, hdec⟩
    rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((heq_taut | heqs) | hnots) | hexs) | hands
    · simp at heq_taut
    · simp only [List.mem_flatMap, List.mem_range] at heqs
      rcases heqs with ⟨sa, hsa, a, ha, b, hb, hφeq⟩
      have hmem_sa : φ ∈ eqsAt 0 9 sa := by
        simp only [eqsAt, List.mem_flatMap]
        exact ⟨a, ha, b, hb, hφeq⟩
      have hho := mem_holdouts10 hmem_sa hfree hdec
      match sa with
      | 0 => simp [enumPrunedTerms_zero] at ha
      | 1 => rw [s10_eqs_1] at hho; cases hho
      | 2 => rw [s10_eqs_2] at hho; cases hho
      | 3 => rw [s10_eqs_3] at hho; cases hho
      | 4 => rw [s10_eqs_4] at hho; cases hho
      | sa' + 5 => omega
    · simp only [List.mem_flatMap] at hnots
      rcases hnots with ⟨f, hf, hφeq⟩
      cases hnot : f.isNot with
      | true => simp [hnot] at hφeq
      | false =>
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hφeq
        subst hφeq
        rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((hf_taut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at hf_taut
        · simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ eqsAt 0 8 sa := by
            simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts10 (mem_wrapNot10 hf_sa hnot) hfree hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero] at ha
          | 1 => rw [s10_notEqs_1] at hho; cases hho
          | 2 => rw [s10_notEqs_2] at hho; cases hho
          | 3 => rw [s10_notEqs_3] at hho; cases hho
          | 4 => rw [s10_notEqs_4] at hho; cases hho
          | sa' + 5 => omega
        · simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, _, hg⟩
          split at hg
          · cases hg
          · simp only [List.mem_singleton] at hg; subst hg; simp [Formula.isNot] at hnot
        · have hho := mem_holdouts10 (mem_wrapNot10 hf_ex hnot) hfree hdec
          exact s10_notEx_bound (.not f) hho m hm
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hrest⟩
          have hf_sa : f ∈ andsAt 0 8 sa := by
            simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
          have hho := mem_holdouts10 (mem_wrapNot10 hf_sa hnot) hfree hdec
          match sa with
          | 0 => simp [andsAt, enumPrunedFormulas_zero] at hf_sa
          | 1 => simp [andsAt, enumPrunedFormulas_one] at hf_sa
          | 2 => simp [andsAt, enumPrunedFormulas_two] at hf_sa
          | 3 => rw [s10_notAnds_3] at hho; cases hho
          | 4 => rw [s10_notAnds_4] at hho; cases hho
          | sa' + 5 => omega
    · simp only [List.mem_flatMap] at hexs
      rcases hexs with ⟨f, hf, hφeq⟩
      cases huse : (f.usesVarAt 0 && !f.isSplittableAnd) with
      | false => simp [huse] at hφeq
      | true =>
        simp only [huse, ↓reduceIte, List.mem_singleton] at hφeq
        subst hφeq
        rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((hf_taut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at hf_taut
        · simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ eqsAt 1 8 sa := by
            simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts10 (mem_wrapEx10 hf_sa huse) hfree hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero] at ha
          | 1 => rw [s10_exEqs_1] at hho; cases hho
          | 2 => rw [s10_exEqs_2] at hho; cases hho
          | 3 => exact s10_exEq3_bound (.ex f) hho m hm
          | 4 => rw [s10_exEqs_4] at hho; cases hho
          | sa' + 5 => omega
        · have hho := mem_holdouts10 (mem_wrapEx10 hf_not huse) hfree hdec
          rw [s10_exNots] at hho; cases hho
        · have hho := mem_holdouts10 (mem_wrapEx10 hf_ex huse) hfree hdec
          rw [s10_exExs] at hho; cases hho
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hrest⟩
          have hf_sa : f ∈ andsAt 1 8 sa := by
            simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
          have hho := mem_holdouts10 (mem_wrapEx10 hf_sa huse) hfree hdec
          match sa with
          | 0 => simp [andsAt, enumPrunedFormulas_zero] at hf_sa
          | 1 => simp [andsAt, enumPrunedFormulas_one] at hf_sa
          | 2 => simp [andsAt, enumPrunedFormulas_two] at hf_sa
          | 3 => rw [s10_exAnds_3] at hho; cases hho
          | 4 => rw [s10_exAnds_4] at hho; cases hho
          | sa' + 5 => omega
    · simp only [List.mem_flatMap, List.mem_range] at hands
      rcases hands with ⟨sa, hsa, a, ha, hrest⟩
      have hmem_sa : φ ∈ andsAt 0 9 sa := by
        simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
      have hho := mem_holdouts10 hmem_sa hfree hdec
      match sa with
      | 0 => simp [andsAt, enumPrunedFormulas_zero] at hmem_sa
      | 1 => simp [andsAt, enumPrunedFormulas_one] at hmem_sa
      | 2 => simp [andsAt, enumPrunedFormulas_two] at hmem_sa
      | 3 => rw [s10_ands_3] at hho; cases hho
      | 4 => rw [s10_ands_4] at hho; cases hho
      | sa' + 5 => omega

end RayoFOA
