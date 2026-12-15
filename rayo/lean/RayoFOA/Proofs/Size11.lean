import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size3
import RayoFOA.Proofs.Size4
import RayoFOA.Proofs.Size5
import RayoFOA.Proofs.Size6
import RayoFOA.Proofs.Size7
import RayoFOA.Proofs.Size8
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10
import RayoFOA.Proofs.Size11Chunk1
import RayoFOA.Proofs.Size11Chunk2
import RayoFOA.Proofs.Size11Chunk3
import RayoFOA.Proofs.Size11Chunk4
import RayoFOA.Proofs.Size11Chunk5
import RayoFOA.Proofs.Size11Chunk6

/-!
# Proof that `Rayo_FOA(11) = 9`

The first non-trivial multiplication champion: `x = SSS0 * SSS0` (AST size 11,
unique solution `k = 9`).

Decomposes `enumPrunedExact 11` (16,520 formulas) symbolically by its top-level
constructors via `enumPrunedFormulas_step`, delegating each small sub-slice to
`Size11Chunk1..6` (145 holdouts total, 0 `sorry`, 0 `native_decide`).
-/

namespace RayoFOA

/-- Champion formula for `n = 11`: `x = SSS0 * SSS0` (size 11, unique solution 9). -/
def champ11 : Formula 0 :=
  .eq (.var 0) (.mul (Term.numeral 3) (Term.numeral 3))

theorem champ11_size : champ11.size = 11 := rfl

theorem champ11_uniqueSol : UniqueSol champ11 9 := by
  refine ⟨rfl, ?_⟩
  intro m hm
  simpa [champ11, Sat, Formula.eval, Term.eval, Term.eval_numeral] using hm

private theorem mem_holdouts11 {l : List (Formula 0)} {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hd : (!decideBound 9 φ) = true) :
    φ ∈ holdouts11 l := by
  simp only [holdouts11, holdoutsOf, List.mem_filter]
  exact ⟨⟨hl, hu⟩, hd⟩

private theorem mem_wrapNotGen {d : Nat} {l : List (Formula d)} {f : Formula d}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ wrapNotGen l := by
  simp only [wrapNotGen, List.mem_flatMap]
  exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_wrapExGen {d : Nat} {l : List (Formula (d + 1))} {f : Formula (d + 1)}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) :
    Formula.ex f ∈ wrapExGen l := by
  simp only [wrapExGen, List.mem_flatMap]
  exact ⟨f, hf, by simp [huse]⟩

private theorem enumPrunedTerms_zero (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

theorem rayoFOA_11 : IsRayoFOA 11 9 := by
  apply isRayoFOA_of_prunedExact 11 9 champ11 champ11_size champ11_uniqueSol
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
    | s' + 11 => omega
  · intro φ hφ m hm
    simp only [holdoutsOf, enumPrunedExact, List.mem_filter] at hφ
    rcases hφ with ⟨⟨hmem, hfree⟩, hdec⟩
    rw [show (11 : Nat) = 10 + 1 from rfl, enumPrunedFormulas_step] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((heq_taut | heqs) | hnots) | hexs) | hands
    · simp at heq_taut
    · -- Top-level `eq` (s' = 10, sa = 1..5)
      simp only [List.mem_flatMap, List.mem_range] at heqs
      rcases heqs with ⟨sa, hsa, a, ha, b, hb, hφeq⟩
      have hmem_sa : φ ∈ eqsAt 0 10 sa := by
        simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hφeq⟩
      have hho := mem_holdouts11 hmem_sa hfree hdec
      match sa with
      | 0 => simp [enumPrunedTerms_zero] at ha
      | 1 => rw [s11_eqs_1] at hho; cases hho
      | 2 => rw [s11_eqs_2] at hho; cases hho
      | 3 => rw [s11_eqs_3] at hho; cases hho
      | 4 => rw [s11_eqs_4] at hho; cases hho
      | 5 => rw [s11_eqs_5] at hho; cases hho
      | sa' + 6 => omega
    · -- Top-level `not` (inner size 10, s' = 9)
      simp only [List.mem_flatMap] at hnots
      rcases hnots with ⟨f, hf, hφeq⟩
      cases hnot : f.isNot with
      | true => simp [hnot] at hφeq
      | false =>
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hφeq
        subst hφeq
        rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((hf_taut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at hf_taut
        · simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ eqsAt 0 9 sa := by
            simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts11 (mem_wrapNotGen hf_sa hnot) hfree hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero] at ha
          | 1 => rw [s11_notEqs_1] at hho; cases hho
          | 2 => rw [s11_notEqs_2] at hho; cases hho
          | 3 => rw [s11_notEqs_3] at hho; cases hho
          | 4 => rw [s11_notEqs_4] at hho; cases hho
          | sa' + 5 => omega
        · simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, _, hg⟩
          split at hg
          · cases hg
          · simp only [List.mem_singleton] at hg; subst hg; simp [Formula.isNot] at hnot
        · -- `not -> ex` (inner size 9, s' = 8)
          simp only [List.mem_flatMap] at hf_ex
          rcases hf_ex with ⟨g, hg, hfeq⟩
          cases huse : (g.usesVarAt 0 && !g.isSplittableAnd) with
          | false => simp [huse] at hfeq
          | true =>
            simp only [huse, ↓reduceIte, List.mem_singleton] at hfeq
            subst hfeq
            rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((hg_taut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at hg_taut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hgeq⟩
              have hg_sa : g ∈ eqsAt 1 8 sa := by
                simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hgeq⟩
              have hho := mem_holdouts11 (mem_wrapNotGen (mem_wrapExGen hg_sa huse) hnot) hfree hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero] at ha
              | 1 => rw [s11_notExEqs_1] at hho; cases hho
              | 2 => rw [s11_notExEqs_2] at hho; cases hho
              | 3 => exact s11_chunk2_eq3_bound (.not (.ex g)) hho m hm
              | 4 => rw [s11_notExEqs_4] at hho; cases hho
              | sa' + 5 => omega
            · have hho := mem_holdouts11 (mem_wrapNotGen (mem_wrapExGen hg_not huse) hnot) hfree hdec
              exact s11_chunk2_not_bound (.not (.ex g)) hho m hm
            · have hho := mem_holdouts11 (mem_wrapNotGen (mem_wrapExGen hg_ex huse) hnot) hfree hdec
              exact s11_chunk3_bound (.not (.ex g)) hho m hm
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hrest⟩
              have hg_sa : g ∈ andsAt 1 8 sa := by
                simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
              have hho := mem_holdouts11 (mem_wrapNotGen (mem_wrapExGen hg_sa huse) hnot) hfree hdec
              match sa with
              | 0 => simp [andsAt, enumPrunedFormulas_zero] at hg_sa
              | 1 => simp [andsAt, enumPrunedFormulas_one] at hg_sa
              | 2 => simp [andsAt, enumPrunedFormulas_two] at hg_sa
              | 3 => exact s11_chunk2_and3_bound (.not (.ex g)) hho m hm
              | 4 => exact s11_chunk2_and4_bound (.not (.ex g)) hho m hm
              | sa' + 5 => omega
        · simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hrest⟩
          have hf_sa : f ∈ andsAt 0 9 sa := by
            simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
          have hho := mem_holdouts11 (mem_wrapNotGen hf_sa hnot) hfree hdec
          match sa with
          | 0 => simp [andsAt, enumPrunedFormulas_zero] at hf_sa
          | 1 => simp [andsAt, enumPrunedFormulas_one] at hf_sa
          | 2 => simp [andsAt, enumPrunedFormulas_two] at hf_sa
          | 3 => rw [s11_notAnds_3] at hho; cases hho
          | 4 => rw [s11_notAnds_4] at hho; cases hho
          | sa' + 5 => omega
    · -- Top-level `ex` (inner size 10, s' = 9)
      simp only [List.mem_flatMap] at hexs
      rcases hexs with ⟨f, hf, hφeq⟩
      cases huse : (f.usesVarAt 0 && !f.isSplittableAnd) with
      | false => simp [huse] at hφeq
      | true =>
        simp only [huse, ↓reduceIte, List.mem_singleton] at hφeq
        subst hφeq
        rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((hf_taut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at hf_taut
        · simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hfeq⟩
          have hf_sa : f ∈ eqsAt 1 9 sa := by
            simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hfeq⟩
          have hho := mem_holdouts11 (mem_wrapExGen hf_sa huse) hfree hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero] at ha
          | 1 => rw [s11_exEqs_1] at hho; cases hho
          | 2 => rw [s11_exEqs_2] at hho; cases hho
          | 3 => exact s11_chunk4_eq3_bound (.ex f) hho m hm
          | 4 => exact s11_chunk4_eq4_bound (.ex f) hho m hm
          | sa' + 5 => omega
        · -- `ex -> not` (inner size 9, s' = 8)
          simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, hg, hfeq⟩
          cases hnot : g.isNot with
          | true => simp [hnot] at hfeq
          | false =>
            simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hfeq
            subst hfeq
            rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((hg_taut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at hg_taut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hgeq⟩
              have hg_sa : g ∈ eqsAt 1 8 sa := by
                simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hgeq⟩
              have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapNotGen hg_sa hnot) huse) hfree hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero] at ha
              | 1 => rw [s11_exNotEqs_1] at hho; cases hho
              | 2 => rw [s11_exNotEqs_2] at hho; cases hho
              | 3 => rw [s11_exNotEqs_3] at hho; cases hho
              | 4 => rw [s11_exNotEqs_4] at hho; cases hho
              | sa' + 5 => omega
            · simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨h, _, hh⟩
              split at hh
              · cases hh
              · simp only [List.mem_singleton] at hh; subst hh; simp [Formula.isNot] at hnot
            · have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapNotGen hg_ex hnot) huse) hfree hdec
              exact s11_chunk5_bound (.ex (.not g)) hho m hm
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hrest⟩
              have hg_sa : g ∈ andsAt 1 8 sa := by
                simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
              have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapNotGen hg_sa hnot) huse) hfree hdec
              match sa with
              | 0 => simp [andsAt, enumPrunedFormulas_zero] at hg_sa
              | 1 => simp [andsAt, enumPrunedFormulas_one] at hg_sa
              | 2 => simp [andsAt, enumPrunedFormulas_two] at hg_sa
              | 3 => rw [s11_exNotAnds_3] at hho; cases hho
              | 4 => exact s11_chunk6_exNotAnd4_bound (.ex (.not g)) hho m hm
              | sa' + 5 => omega
        · -- `ex -> ex` (inner size 9, s' = 8)
          simp only [List.mem_flatMap] at hf_ex
          rcases hf_ex with ⟨g, hg, hfeq⟩
          cases huse2 : (g.usesVarAt 0 && !g.isSplittableAnd) with
          | false => simp [huse2] at hfeq
          | true =>
            simp only [huse2, ↓reduceIte, List.mem_singleton] at hfeq
            subst hfeq
            rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((hg_taut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at hg_taut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hgeq⟩
              have hg_sa : g ∈ eqsAt 2 8 sa := by
                simp only [eqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hgeq⟩
              have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapExGen hg_sa huse2) huse) hfree hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero] at ha
              | 1 => exact s11_chunk6_exExEq1_bound (.ex (.ex g)) hho m hm
              | 2 => rw [s11_exExEqs_2] at hho; cases hho
              | 3 => rw [s11_exExEqs_3] at hho; cases hho
              | 4 => rw [s11_exExEqs_4] at hho; cases hho
              | sa' + 5 => omega
            · have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapExGen hg_not huse2) huse) hfree hdec
              change (.ex (.ex g)) ∈ holdouts11 (wrapExGen (wrapExGen (wrapNotGen (enumPrunedFormulas 2 8)))) at hho
              rw [s11_exExNots] at hho; cases hho
            · have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapExGen hg_ex huse2) huse) hfree hdec
              change (.ex (.ex g)) ∈ holdouts11 (wrapExGen (wrapExGen (wrapExGen (enumPrunedFormulas 3 8)))) at hho
              rw [s11_exExExs] at hho; cases hho
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hrest⟩
              have hg_sa : g ∈ andsAt 2 8 sa := by
                simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
              have hho := mem_holdouts11 (mem_wrapExGen (mem_wrapExGen hg_sa huse2) huse) hfree hdec
              match sa with
              | 0 => simp [andsAt, enumPrunedFormulas_zero] at hg_sa
              | 1 => simp [andsAt, enumPrunedFormulas_one] at hg_sa
              | 2 => simp [andsAt, enumPrunedFormulas_two] at hg_sa
              | 3 => rw [s11_exExAnds_3] at hho; cases hho
              | 4 => rw [s11_exExAnds_4] at hho; cases hho
              | sa' + 5 => omega
        · -- `ex -> and` (s' = 9, sa = 3, 4)
          simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hrest⟩
          have hf_sa : f ∈ andsAt 1 9 sa := by
            simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
          have hho := mem_holdouts11 (mem_wrapExGen hf_sa huse) hfree hdec
          match sa with
          | 0 => simp [andsAt, enumPrunedFormulas_zero] at hf_sa
          | 1 => simp [andsAt, enumPrunedFormulas_one] at hf_sa
          | 2 => simp [andsAt, enumPrunedFormulas_two] at hf_sa
          | 3 => rw [s11_exAnds_3] at hho; cases hho
          | 4 => exact s11_chunk6_exAnd4_bound (.ex f) hho m hm
          | sa' + 5 => omega
    · -- Top-level `and` (s' = 10, sa = 3, 4, 5)
      simp only [List.mem_flatMap, List.mem_range] at hands
      rcases hands with ⟨sa, hsa, a, ha, hrest⟩
      have hmem_sa : φ ∈ andsAt 0 10 sa := by
        simp only [andsAt, List.mem_flatMap]; exact ⟨a, ha, hrest⟩
      have hho := mem_holdouts11 hmem_sa hfree hdec
      match sa with
      | 0 => simp [andsAt, enumPrunedFormulas_zero] at hmem_sa
      | 1 => simp [andsAt, enumPrunedFormulas_one] at hmem_sa
      | 2 => simp [andsAt, enumPrunedFormulas_two] at hmem_sa
      | 3 => rw [s11_ands_3] at hho; cases hho
      | 4 => exact s11_chunk6_and4_bound φ hho m hm
      | 5 => rw [s11_ands_5] at hho; cases hho
      | sa' + 6 => omega

end RayoFOA
