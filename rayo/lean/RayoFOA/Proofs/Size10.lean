import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7
import RayoFOA.Proofs.Size8
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10Chunk1
import RayoFOA.Proofs.Size10Chunk2
import RayoFOA.Proofs.Size10Chunk3
import RayoFOA.Proofs.Size10Chunk4

/-!
# Proof that `Rayo_FOA(10) = 7`

Decomposes `enumPrunedExact 10` symbolically by its top-level constructors via
`enumPrunedFormulas_step`, delegating each small sub-slice to `Size10Chunk1..4`.
Zero full-list `rfl` is ever evaluated, keeping peak memory low.
-/

namespace RayoFOA

private theorem mem_holdouts10 {l : List (Formula 0)} {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hd : (!decideBound 7 φ) = true) :
    φ ∈ holdouts10 l := by
  simp only [holdouts10, holdoutsOf, List.mem_filter]
  exact ⟨⟨hl, hu⟩, hd⟩

private theorem mem_wrapNot {l : List (Formula 0)} {f : Formula 0}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ wrapNot l := by
  simp only [wrapNot, List.mem_flatMap]
  exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_wrapEx {l : List (Formula 1)} {f : Formula 1}
    (hf : f ∈ l) (huse : f.usesVarAt 0 = true) : Formula.ex f ∈ wrapEx l := by
  simp only [wrapEx, List.mem_flatMap]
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
    · -- Top-level `eq`
      simp only [List.mem_flatMap, List.mem_range] at heqs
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
    · -- Top-level `not`
      simp only [List.mem_flatMap] at hnots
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
          have hho := mem_holdouts10 (mem_wrapNot hf_sa hnot) hfree hdec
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
        · have hho := mem_holdouts10 (mem_wrapNot hf_ex hnot) hfree hdec
          exact size10_chunk2_bound (.not f) hho m hm
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ andsAt 0 8 sa := by
            simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts10 (mem_wrapNot hf_sa hnot) hfree hdec
          match sa with
          | 0 => simp [andsAt, enumPrunedFormulas_zero] at hf_sa
          | 1 => simp [andsAt, enumPrunedFormulas_one] at hf_sa
          | 2 => simp [andsAt, enumPrunedFormulas_two] at hf_sa
          | 3 => rw [s10_notAnds_3] at hho; cases hho
          | 4 => rw [s10_notAnds_4] at hho; cases hho
          | sa' + 5 => omega
    · -- Top-level `ex`
      simp only [List.mem_flatMap] at hexs
      rcases hexs with ⟨f, hf, hφeq⟩
      cases huse : f.usesVarAt 0 with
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
          have hho := mem_holdouts10 (mem_wrapEx hf_sa huse) hfree hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero] at ha
          | 1 => rw [s10_exEqs_1] at hho; cases hho
          | 2 => exact size10_chunk3_bound (.ex f) (Or.inl hho) m hm
          | 3 => exact size10_chunk3_bound (.ex f) (Or.inr hho) m hm
          | 4 => rw [s10_exEqs_4] at hho; cases hho
          | sa' + 5 => omega
        · have hho := mem_holdouts10 (mem_wrapEx hf_not huse) hfree hdec
          exact size10_chunk4_bound (.ex f) (Or.inl hho) m hm
        · have hho := mem_holdouts10 (mem_wrapEx hf_ex huse) hfree hdec
          rw [s10_exExs] at hho; cases hho
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ andsAt 1 8 sa := by
            simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts10 (mem_wrapEx hf_sa huse) hfree hdec
          match sa with
          | 0 => simp [andsAt, enumPrunedFormulas_zero] at hf_sa
          | 1 => simp [andsAt, enumPrunedFormulas_one] at hf_sa
          | 2 => simp [andsAt, enumPrunedFormulas_two] at hf_sa
          | 3 => exact size10_chunk4_bound (.ex f) (Or.inr (Or.inl hho)) m hm
          | 4 => exact size10_chunk4_bound (.ex f) (Or.inr (Or.inr hho)) m hm
          | sa' + 5 => omega
    · -- Top-level `and`
      simp only [List.mem_flatMap, List.mem_range] at hands
      rcases hands with ⟨sa, hsa, a, ha, b, hb, hφeq⟩
      have hmem_sa : φ ∈ andsAt 0 9 sa := by
        simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hφeq⟩
      have hho := mem_holdouts10 hmem_sa hfree hdec
      match sa with
      | 0 => simp [andsAt, enumPrunedFormulas_zero] at hmem_sa
      | 1 => simp [andsAt, enumPrunedFormulas_one] at hmem_sa
      | 2 => simp [andsAt, enumPrunedFormulas_two] at hmem_sa
      | 3 => rw [s10_ands_3] at hho; cases hho
      | 4 => rw [s10_ands_4] at hho; cases hho
      | sa' + 5 => omega

end RayoFOA
