import RayoFOA.Proofs.Small
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10
import RayoFOA.Proofs.Size11
import RayoFOA.Proofs.Size12.Chunk1
import RayoFOA.Proofs.Size12.Chunk2
import RayoFOA.Proofs.Size12.Chunk3
import RayoFOA.Proofs.Size12.Chunk4
import RayoFOA.Proofs.Size12.Chunk5
import RayoFOA.Proofs.Size12.Chunk6
import RayoFOA.Proofs.Size12.Chunk7
import RayoFOA.Proofs.Mordell

/-!
# Proof that `Rayo_FOA(12) = 12` and `Mayo_FOA(12) = 14`

- `Rayo_FOA(12) = 12`: champion `x = SSS0 * SSSS0` (AST size 12, unique solution 12).
- `Mayo_FOA(12) = 14`: champion `∃y1. x + 2 = y1 * (y1 * (y1 * y1))` (AST size 12, minimum solution 14).

Uses `standardDecidersV3` across `Size12.Chunk1..7`, discharging the Mordell curve
`y² = x³ + 2` via `RayoFOA.Proofs.Mordell`.
-/

namespace RayoFOA

/-- Champion formula for `Rayo_FOA(12) = 12`: `x = SSS0 * SSSS0`. -/
def champ12 : Formula 0 :=
  .eq (.var 0) (.mul (Term.numeral 3) (Term.numeral 4))

theorem champ12_size : champ12.size = 12 := rfl

theorem champ12_uniqueSol : UniqueSol champ12 12 := by
  refine ⟨rfl, ?_⟩
  intro m hm
  simpa [champ12, Sat, Formula.eval, Term.eval, Term.eval_numeral] using hm

/-- Champion formula for `Mayo_FOA(12) = 14`: `∃y1. x + 2 = y1 * (y1 * (y1 * y1))`. -/
def champMayo12 : Formula 0 :=
  .ex (.eq (.succ (.succ (.var 1))) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0)))))

theorem champMayo12_size : champMayo12.size = 12 := rfl

theorem champMayo12_minSol : MinSol champMayo12 14 := by
  refine ⟨⟨2, rfl⟩, ?_⟩
  intro m ⟨y, hy⟩
  simp only [Formula.eval, Term.eval, extendEnv] at hy
  match y with
  | 0 => simp at hy
  | 1 => simp at hy
  | y' + 2 =>
    have h1 : 2 ≤ y' + 2 := by omega
    have h2 : 4 ≤ (y' + 2) * (y' + 2) := Nat.mul_le_mul h1 h1
    have h3 : 8 ≤ (y' + 2) * ((y' + 2) * (y' + 2)) := Nat.mul_le_mul h1 h2
    have h4 : 16 ≤ (y' + 2) * ((y' + 2) * ((y' + 2) * (y' + 2))) := Nat.mul_le_mul h1 h3
    omega

private theorem mem_holdouts12 {l : List (Formula 0)} {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hd : (!(runPipeline ds12 .both 12 φ).bounds .both 12) = true) :
    φ ∈ holdouts12 l := by
  simp only [holdouts12, holdoutsPipelineSafe, List.mem_filter]
  exact ⟨⟨⟨hl, hu⟩, hp⟩, hd⟩

private theorem mem_s12WrapNot {d : Nat} {l : List (Formula d)} {f : Formula d}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ s12WrapNot l := by
  simp only [s12WrapNot, List.mem_flatMap]
  exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_s12WrapEx {d : Nat} {l : List (Formula (d + 1))} {f : Formula (d + 1)}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) :
    Formula.ex f ∈ s12WrapEx l := by
  simp only [s12WrapEx, List.mem_flatMap]
  exact ⟨f, hf, by simp [huse]⟩

private theorem enumPrunedTerms_zero12 (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero12 (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one12 (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two12 (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

/-- `Rayo_FOA(12) = 12 ∧ Mayo_FOA(12) = 14` conditional ONLY on the Mordell curve `y² = x³ + 2`. -/
theorem rayoAndMayoFOA_12_of_mordell (hMordell : ∀ a b : Nat, a * a ≠ b * (b * b) + 2) :
    IsRayoFOA 12 12 ∧ IsMayoFOA 12 14 := by
  apply isRayoAndMayoFOA_of_pipeline ds12 12 12 14 champ12 champMayo12
    champ12_size champ12_uniqueSol champMayo12_size champMayo12_minSol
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
    | 10 => exact Nat.le_trans (rayoFOA_10.2 φ hsz m hm) (by omega)
    | 11 => exact Nat.le_trans (rayoFOA_11.2 φ hsz m hm) (by omega)
    | s' + 12 => omega
  · intro s hs φ hsz m hm
    have hge := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (mayoFOA_7.2 φ hsz m hm) (by omega)
    | 8 => exact Nat.le_trans (mayoFOA_8.2 φ hsz m hm) (by omega)
    | 9 => exact Nat.le_trans (mayoFOA_9.2 φ hsz m hm) (by omega)
    | 10 => exact Nat.le_trans (mayoFOA_10.2 φ hsz m hm) (by omega)
    | 11 => exact Nat.le_trans (mayoFOA_11.2 φ hsz m hm) (by omega)
    | s' + 12 => omega
  · intro φ hφ
    simp only [holdoutsPipelineSafe, List.mem_filter] at hφ
    rcases hφ with ⟨⟨⟨hmem, hfree⟩, hpr⟩, hdec⟩
    rw [show (12 : Nat) = 11 + 1 from rfl, enumPrunedFormulas_step] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((heq_taut | heqs) | hnots) | hexs) | hands
    · simp at heq_taut
    · -- Top-level `eq` (s' = 11, sa = 1..5)
      simp only [List.mem_flatMap, List.mem_range] at heqs
      rcases heqs with ⟨sa, hsa, a, ha, b, hb, hφeq⟩
      have hmem_sa : φ ∈ s12EqsAt 0 11 sa := by
        simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hφeq⟩
      have hho := mem_holdouts12 hmem_sa hfree hpr hdec
      match sa with
      | 0 => simp [enumPrunedTerms_zero12] at ha
      | 1 => rw [s12_eqs_1] at hho; cases hho
      | 2 => rw [s12_eqs_2] at hho; cases hho
      | 3 => rw [s12_eqs_3] at hho; cases hho
      | 4 => rw [s12_eqs_4] at hho; cases hho
      | 5 => rw [s12_eqs_5] at hho; cases hho
      | sa' + 6 => omega
    · -- Top-level `not` (inner size 11, s' = 10)
      simp only [List.mem_flatMap] at hnots
      rcases hnots with ⟨f, hf, hφeq⟩
      cases hnot : f.isNot with
      | true => simp [hnot] at hφeq
      | false =>
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hφeq
        subst hφeq
        rw [show (11 : Nat) = 10 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((hf_taut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at hf_taut
        · simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ s12EqsAt 0 10 sa := by
            simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts12 (mem_s12WrapNot hf_sa hnot) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero12] at ha
          | 1 => rw [s12_notEqs_1] at hho; cases hho
          | 2 => rw [s12_notEqs_2] at hho; cases hho
          | 3 => rw [s12_notEqs_3] at hho; cases hho
          | 4 => rw [s12_notEqs_4] at hho; cases hho
          | 5 => rw [s12_notEqs_5] at hho; cases hho
          | sa' + 6 => omega
        · simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, _, hg⟩
          split at hg
          · simp at hg
          · simp only [List.mem_singleton] at hg; subst hg; simp [Formula.isNot] at hnot
        · -- `not(ex g)` where `g` has size 10 (s' = 9)
          simp only [List.mem_flatMap] at hf_ex
          rcases hf_ex with ⟨g, hg, hfeq⟩
          cases huse : (g.usesVarAt 0 && !g.isSplittableAnd) with
          | false => simp [huse] at hfeq
          | true =>
            simp only [huse, ↓reduceIte, List.mem_singleton] at hfeq
            subst hfeq
            rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((hg_taut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at hg_taut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hgeq⟩
              have hg_sa : g ∈ s12EqsAt 1 9 sa := by
                simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hgeq⟩
              have hho := mem_holdouts12 (mem_s12WrapNot (mem_s12WrapEx hg_sa huse) hnot) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero12] at ha
              | 1 => rw [s12_notExEqs_1] at hho; cases hho
              | 2 => rw [s12_notExEqs_2] at hho; cases hho
              | 3 => exact s12_notExEqs_3_bound _ hho
              | 4 => exact s12_notExEqs_4_bound _ hho
              | sa' + 5 => omega
            · -- `not(ex(not h))` where `h` has size 9 (s' = 8)
              simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨h1, hh1, hgeq⟩
              cases hnot1 : h1.isNot with
              | true => simp [hnot1] at hgeq
              | false =>
                simp only [hnot1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hgeq
                subst hgeq
                rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hh1
                simp only [List.mem_append] at hh1
                rcases hh1 with (((h1_taut | h1_eq) | h1_not) | h1_ex) | h1_and
                · simp at h1_taut
                · simp only [List.mem_flatMap, List.mem_range] at h1_eq
                  rcases h1_eq with ⟨sa, hsa, a, ha, b, hb, h1eq⟩
                  have h1_sa : h1 ∈ s12EqsAt 1 8 sa := by
                    simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, h1eq⟩
                  have hho := mem_holdouts12
                    (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapNot h1_sa hnot1) huse) hnot) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedTerms_zero12] at ha
                  | 1 => rw [s12_notExNotEqs_1] at hho; cases hho
                  | 2 => rw [s12_notExNotEqs_2] at hho; cases hho
                  | 3 => rw [s12_notExNotEqs_3] at hho; cases hho
                  | 4 => rw [s12_notExNotEqs_4] at hho; cases hho
                  | sa' + 5 => omega
                · simp only [List.mem_flatMap] at h1_not
                  rcases h1_not with ⟨k, _, hk⟩
                  split at hk
                  · simp at hk
                  · simp only [List.mem_singleton] at hk; subst hk; simp [Formula.isNot] at hnot1
                · simp only [List.mem_flatMap] at h1_ex
                  rcases h1_ex with ⟨k, hk, h1eq⟩
                  cases huse1 : (k.usesVarAt 0 && !k.isSplittableAnd) with
                  | false => simp [huse1] at h1eq
                  | true =>
                    simp only [huse1, ↓reduceIte, List.mem_singleton] at h1eq
                    subst h1eq
                    have hho := mem_holdouts12
                      (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapNot (mem_s12WrapEx hk huse1) hnot1) huse) hnot)
                      hfree hpr hdec
                    exact s12_notExNotEx_bound _ hho
                · simp only [List.mem_flatMap, List.mem_range] at h1_and
                  rcases h1_and with ⟨sa, hsa, a, ha, hr⟩
                  have h1_sa : h1 ∈ s12AndsAt 1 8 sa := by
                    simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hho := mem_holdouts12
                    (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapNot h1_sa hnot1) huse) hnot) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedFormulas_zero12] at ha
                  | 1 => simp [enumPrunedFormulas_one12] at ha
                  | 2 => simp [enumPrunedFormulas_two12] at ha
                  | 3 => exact s12_notExNotAnds_3_bound _ hho
                  | 4 => rw [s12_notExNotAnds_4] at hho; cases hho
                  | sa' + 5 => omega
            · -- `not(ex(ex h1))` where `h1` has size 9 (s' = 8)
              simp only [List.mem_flatMap] at hg_ex
              rcases hg_ex with ⟨h1, hh1, hgeq⟩
              cases huse1 : (h1.usesVarAt 0 && !h1.isSplittableAnd) with
              | false => simp [huse1] at hgeq
              | true =>
                simp only [huse1, ↓reduceIte, List.mem_singleton] at hgeq
                subst hgeq
                rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hh1
                simp only [List.mem_append] at hh1
                rcases hh1 with (((h1_taut | h1_eq) | h1_not) | h1_ex) | h1_and
                · simp at h1_taut
                · simp only [List.mem_flatMap, List.mem_range] at h1_eq
                  rcases h1_eq with ⟨sa, hsa, a, ha, b, hb, h1eq⟩
                  have h1_sa : h1 ∈ s12EqsAt 2 8 sa := by
                    simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, h1eq⟩
                  have hho := mem_holdouts12
                    (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapEx h1_sa huse1) huse) hnot) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedTerms_zero12] at ha
                  | 1 => exact s12_notExExEqs_1_bound _ hho
                  | 2 => exact s12_notExExEqs_2_bound _ hho
                  | 3 => exact s12_notExExEqs_3_bound _ hho
                  | 4 => exact s12_notExExEqs_4_bound _ hho
                  | sa' + 5 => omega
                · simp only [List.mem_flatMap] at h1_not
                  rcases h1_not with ⟨k, hk, h1eq⟩
                  cases hnot1 : k.isNot with
                  | true => simp [hnot1] at h1eq
                  | false =>
                    simp only [hnot1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h1eq
                    subst h1eq
                    have hho := mem_holdouts12
                      (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapEx (mem_s12WrapNot hk hnot1) huse1) huse) hnot)
                      hfree hpr hdec
                    exact s12_notExExNot_bound _ hho
                · simp only [List.mem_flatMap] at h1_ex
                  rcases h1_ex with ⟨k, hk, h1eq⟩
                  cases huse2 : (k.usesVarAt 0 && !k.isSplittableAnd) with
                  | false => simp [huse2] at h1eq
                  | true =>
                    simp only [huse2, ↓reduceIte, List.mem_singleton] at h1eq
                    subst h1eq
                    have hho := mem_holdouts12
                      (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapEx (mem_s12WrapEx hk huse2) huse1) huse) hnot)
                      hfree hpr hdec
                    rw [s12_notExExEx] at hho; cases hho
                · simp only [List.mem_flatMap, List.mem_range] at h1_and
                  rcases h1_and with ⟨sa, hsa, a, ha, hr⟩
                  have h1_sa : h1 ∈ s12AndsAt 2 8 sa := by
                    simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hho := mem_holdouts12
                    (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapEx h1_sa huse1) huse) hnot) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedFormulas_zero12] at ha
                  | 1 => simp [enumPrunedFormulas_one12] at ha
                  | 2 => simp [enumPrunedFormulas_two12] at ha
                  | 3 => rw [s12_notExExAnds_3] at hho; cases hho
                  | 4 => exact s12_notExExAnds_4_bound _ hho
                  | sa' + 5 => omega
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
              have hg_sa : g ∈ s12AndsAt 1 9 sa := by
                simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
              have hho := mem_holdouts12 (mem_s12WrapNot (mem_s12WrapEx hg_sa huse) hnot) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedFormulas_zero12] at ha
              | 1 => simp [enumPrunedFormulas_one12] at ha
              | 2 => simp [enumPrunedFormulas_two12] at ha
              | 3 => rw [s12_notExAnds_3] at hho; cases hho
              | 4 => exact s12_notExAnds_4_bound _ hho
              | sa' + 5 => omega
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hr⟩
          have hf_sa : f ∈ s12AndsAt 0 10 sa := by
            simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
          have hho := mem_holdouts12 (mem_s12WrapNot hf_sa hnot) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedFormulas_zero12] at ha
          | 1 => simp [enumPrunedFormulas_one12] at ha
          | 2 => simp [enumPrunedFormulas_two12] at ha
          | 3 => rw [s12_notAnds_3] at hho; cases hho
          | 4 => rw [s12_notAnds_4] at hho; cases hho
          | 5 => rw [s12_notAnds_5] at hho; cases hho
          | sa' + 6 => omega
    · -- Top-level `ex` (inner size 11, s' = 10)
      simp only [List.mem_flatMap] at hexs
      rcases hexs with ⟨f, hf, hφeq⟩
      cases huse : (f.usesVarAt 0 && !f.isSplittableAnd) with
      | false => simp [huse] at hφeq
      | true =>
        simp only [huse, ↓reduceIte, List.mem_singleton] at hφeq
        subst hφeq
        rw [show (11 : Nat) = 10 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((hf_taut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at hf_taut
        · simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ s12EqsAt 1 10 sa := by
            simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts12 (mem_s12WrapEx hf_sa huse) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero12] at ha
          | 1 => rw [s12_exEqs_1] at hho; cases hho
          | 2 => rw [s12_exEqs_2] at hho; cases hho
          | 3 => exact s12_exEqs_3_bound hMordell _ hho
          | 4 => rw [s12_exEqs_4] at hho; cases hho
          | 5 => exact s12_exEqs_5_bound _ hho
          | sa' + 6 => omega
        · -- `ex(not g)` where `g` has size 10 (s' = 9)
          simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, hg, hfeq⟩
          cases hnot : g.isNot with
          | true => simp [hnot] at hfeq
          | false =>
            simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hfeq
            subst hfeq
            rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((hg_taut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at hg_taut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hgeq⟩
              have hg_sa : g ∈ s12EqsAt 1 9 sa := by
                simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hgeq⟩
              have hho := mem_holdouts12 (mem_s12WrapEx (mem_s12WrapNot hg_sa hnot) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero12] at ha
              | 1 => rw [s12_exNotEqs_1] at hho; cases hho
              | 2 => rw [s12_exNotEqs_2] at hho; cases hho
              | 3 => rw [s12_exNotEqs_3] at hho; cases hho
              | 4 => rw [s12_exNotEqs_4] at hho; cases hho
              | sa' + 5 => omega
            · simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨k, _, hk⟩
              split at hk
              · simp at hk
              · simp only [List.mem_singleton] at hk; subst hk; simp [Formula.isNot] at hnot
            · -- `ex(not(ex h1))` where `h1` has size 9 (s' = 8)
              simp only [List.mem_flatMap] at hg_ex
              rcases hg_ex with ⟨h1, hh1, hgeq⟩
              cases huse1 : (h1.usesVarAt 0 && !h1.isSplittableAnd) with
              | false => simp [huse1] at hgeq
              | true =>
                simp only [huse1, ↓reduceIte, List.mem_singleton] at hgeq
                subst hgeq
                rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hh1
                simp only [List.mem_append] at hh1
                rcases hh1 with (((h1_taut | h1_eq) | h1_not) | h1_ex) | h1_and
                · simp at h1_taut
                · simp only [List.mem_flatMap, List.mem_range] at h1_eq
                  rcases h1_eq with ⟨sa, hsa, a, ha, b, hb, h1eq⟩
                  have h1_sa : h1 ∈ s12EqsAt 2 8 sa := by
                    simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, h1eq⟩
                  have hho := mem_holdouts12
                    (mem_s12WrapEx (mem_s12WrapNot (mem_s12WrapEx h1_sa huse1) hnot) huse) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedTerms_zero12] at ha
                  | 1 => rw [s12_exNotExEqs_1] at hho; cases hho
                  | 2 => rw [s12_exNotExEqs_2] at hho; cases hho
                  | 3 => exact s12_exNotExEqs_3_bound _ hho
                  | 4 => exact s12_exNotExEqs_4_bound _ hho
                  | sa' + 5 => omega
                · simp only [List.mem_flatMap] at h1_not
                  rcases h1_not with ⟨k, hk, h1eq⟩
                  cases hnot1 : k.isNot with
                  | true => simp [hnot1] at h1eq
                  | false =>
                    simp only [hnot1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h1eq
                    subst h1eq
                    have hho := mem_holdouts12
                      (mem_s12WrapEx (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapNot hk hnot1) huse1) hnot) huse)
                      hfree hpr hdec
                    rw [s12_exNotExNot] at hho; cases hho
                · simp only [List.mem_flatMap] at h1_ex
                  rcases h1_ex with ⟨k, hk, h1eq⟩
                  cases huse2 : (k.usesVarAt 0 && !k.isSplittableAnd) with
                  | false => simp [huse2] at h1eq
                  | true =>
                    simp only [huse2, ↓reduceIte, List.mem_singleton] at h1eq
                    subst h1eq
                    have hho := mem_holdouts12
                      (mem_s12WrapEx (mem_s12WrapNot (mem_s12WrapEx (mem_s12WrapEx hk huse2) huse1) hnot) huse)
                      hfree hpr hdec
                    exact s12_exNotExEx_bound _ hho
                · simp only [List.mem_flatMap, List.mem_range] at h1_and
                  rcases h1_and with ⟨sa, hsa, a, ha, hr⟩
                  have h1_sa : h1 ∈ s12AndsAt 2 8 sa := by
                    simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hho := mem_holdouts12
                    (mem_s12WrapEx (mem_s12WrapNot (mem_s12WrapEx h1_sa huse1) hnot) huse) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedFormulas_zero12] at ha
                  | 1 => simp [enumPrunedFormulas_one12] at ha
                  | 2 => simp [enumPrunedFormulas_two12] at ha
                  | 3 => rw [s12_exNotExAnds_3] at hho; cases hho
                  | 4 => exact s12_exNotExAnds_4_bound _ hho
                  | sa' + 5 => omega
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
              have hg_sa : g ∈ s12AndsAt 1 9 sa := by
                simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
              have hho := mem_holdouts12 (mem_s12WrapEx (mem_s12WrapNot hg_sa hnot) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedFormulas_zero12] at ha
              | 1 => simp [enumPrunedFormulas_one12] at ha
              | 2 => simp [enumPrunedFormulas_two12] at ha
              | 3 => rw [s12_exNotAnds_3] at hho; cases hho
              | 4 => rw [s12_exNotAnds_4] at hho; cases hho
              | sa' + 5 => omega
        · -- `ex(ex g)` where `g` has size 10 (s' = 9)
          simp only [List.mem_flatMap] at hf_ex
          rcases hf_ex with ⟨g, hg, hfeq⟩
          cases huse1 : (g.usesVarAt 0 && !g.isSplittableAnd) with
          | false => simp [huse1] at hfeq
          | true =>
            simp only [huse1, ↓reduceIte, List.mem_singleton] at hfeq
            subst hfeq
            rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((hg_taut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at hg_taut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hgeq⟩
              have hg_sa : g ∈ s12EqsAt 2 9 sa := by
                simp only [s12EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hgeq⟩
              have hho := mem_holdouts12 (mem_s12WrapEx (mem_s12WrapEx hg_sa huse1) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero12] at ha
              | 1 => rw [s12_exExEqs_1] at hho; cases hho
              | 2 => rw [s12_exExEqs_2] at hho; cases hho
              | 3 => rw [s12_exExEqs_3] at hho; cases hho
              | 4 => rw [s12_exExEqs_4] at hho; cases hho
              | sa' + 5 => omega
            · simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨k, hk, hgeq⟩
              cases hnot1 : k.isNot with
              | true => simp [hnot1] at hgeq
              | false =>
                simp only [hnot1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hgeq
                subst hgeq
                have hho := mem_holdouts12
                  (mem_s12WrapEx (mem_s12WrapEx (mem_s12WrapNot hk hnot1) huse1) huse) hfree hpr hdec
                rw [s12_exExNot] at hho; cases hho
            · simp only [List.mem_flatMap] at hg_ex
              rcases hg_ex with ⟨k, hk, hgeq⟩
              cases huse2 : (k.usesVarAt 0 && !k.isSplittableAnd) with
              | false => simp [huse2] at hgeq
              | true =>
                simp only [huse2, ↓reduceIte, List.mem_singleton] at hgeq
                subst hgeq
                have hho := mem_holdouts12
                  (mem_s12WrapEx (mem_s12WrapEx (mem_s12WrapEx hk huse2) huse1) huse) hfree hpr hdec
                rw [s12_exExEx] at hho; cases hho
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
              have hg_sa : g ∈ s12AndsAt 2 9 sa := by
                simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
              have hho := mem_holdouts12 (mem_s12WrapEx (mem_s12WrapEx hg_sa huse1) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedFormulas_zero12] at ha
              | 1 => simp [enumPrunedFormulas_one12] at ha
              | 2 => simp [enumPrunedFormulas_two12] at ha
              | 3 => rw [s12_exExAnds_3] at hho; cases hho
              | 4 => exact s12_exExAnds_4_bound _ hho
              | sa' + 5 => omega
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hr⟩
          have hf_sa : f ∈ s12AndsAt 1 10 sa := by
            simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
          have hho := mem_holdouts12 (mem_s12WrapEx hf_sa huse) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedFormulas_zero12] at ha
          | 1 => simp [enumPrunedFormulas_one12] at ha
          | 2 => simp [enumPrunedFormulas_two12] at ha
          | 3 => rw [s12_exAnds_3] at hho; cases hho
          | 4 => exact s12_exAnds_4_bound _ hho
          | 5 => exact s12_exAnds_5_bound _ hho
          | sa' + 6 => omega
    · -- Top-level `and` (s' = 11, sa = 3..5)
      simp only [List.mem_flatMap, List.mem_range] at hands
      rcases hands with ⟨sa, hsa, a, ha, hr⟩
      have hmem_sa : φ ∈ s12AndsAt 0 11 sa := by
        simp only [s12AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
      have hho := mem_holdouts12 hmem_sa hfree hpr hdec
      match sa with
      | 0 => simp [enumPrunedFormulas_zero12] at ha
      | 1 => simp [enumPrunedFormulas_one12] at ha
      | 2 => simp [enumPrunedFormulas_two12] at ha
      | 3 => rw [s12_ands_3] at hho; cases hho
      | 4 => exact s12_ands_4_bound _ hho
      | 5 => exact s12_ands_5_bound _ hho
      | sa' + 6 => omega

/-- Unconditional proof that `Rayo_FOA(12) = 12 ∧ Mayo_FOA(12) = 14`. -/
theorem rayoAndMayoFOA_12 : IsRayoFOA 12 12 ∧ IsMayoFOA 12 14 :=
  rayoAndMayoFOA_12_of_mordell (fun a b h => square_ne_cube_add_two ⟨a, b, h⟩)

theorem rayoFOA_12 : IsRayoFOA 12 12 := rayoAndMayoFOA_12.1
theorem mayoFOA_12 : IsMayoFOA 12 14 := rayoAndMayoFOA_12.2

end RayoFOA
