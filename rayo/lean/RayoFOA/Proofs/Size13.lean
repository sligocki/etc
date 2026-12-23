import RayoFOA.Proofs.Size12
import RayoFOA.Proofs.Size13.Chunk1
import RayoFOA.Proofs.Size13.Chunk2
import RayoFOA.Proofs.Size13.Chunk3
import RayoFOA.Proofs.Size13.Chunk3a
import RayoFOA.Proofs.Size13.Chunk3b
import RayoFOA.Proofs.Size13.Chunk3c
import RayoFOA.Proofs.Size13.Chunk4
import RayoFOA.Proofs.Size13.Chunk4a
import RayoFOA.Proofs.Size13.Diophantine
import RayoFOA.Proofs.Size13.Chunk5
import RayoFOA.Proofs.Size13.Chunk6
import RayoFOA.Proofs.Size13.Chunk6a
import RayoFOA.Proofs.Size13.Chunk6b
import RayoFOA.Proofs.Size13.Chunk7
import RayoFOA.Proofs.Size13.Chunk8
import RayoFOA.Proofs.Size13.Chunk9

/-!
# Proof Scaffold for `Rayo_FOA(13) = 18` and `Mayo_FOA(13) = 18`

Champion formula (AST size 13, unique solution 18, minimum solution 18):
  `∃y1. x * S(S(y1)) = S(y1 * (y1 * y1))`
i.e. `x * (y1 + 2) = y1³ + 1`, whose unique natural solution is `y1 = 5, x = 18`
since `(y1 + 2) ∣ 7`.

## Incremental Progress (268 / 272 holdouts proven; 4 hard elliptic curves remaining)
- `champ13` (`size`, `UniqueSol`, `MinSol`): **100% proven (0 `sorry`)**
- `Chunk1` (`eq`, `not(eq)`, `not(and)`, `and` — 1 holdout): **100% proven (0 `sorry`)**
- `Chunk2` (`not(ex(eq))` 7 + `not(ex(and))` 24 = 31 holdouts): **100% proven (0 `sorry`)**
- `Chunk3` + `Chunk3a..c` (`not(ex(not))` 35 + `not(ex(ex))` 65 = 100 holdouts): **100% proven (0 `sorry`)**
- `Chunk4` + `Chunk4a` + `Diophantine` (`ex(eq)` — 53 holdouts): **49 / 53 proven** (`sa=4` and `sa=5` are 100% proven with 0 `sorry`); only 4 hard elliptic curve holdouts (`384c1`, `320d1` in `sa=3`) remain as labeled `sorry`s in `Chunk4a`
- `Chunk5` (`ex(and)` — 9 holdouts): **100% proven (0 `sorry`)**
- `Chunk6` + `Chunk6a..b` (`ex(not)` — 3 + 13 + 38 = 54 holdouts): **100% proven (0 `sorry`)**
- `Chunk7a` + `Chunk7` + `Chunk8` + `Chunk9` (`ex(ex)` — 16 + 8 + 0 = 24 holdouts): **100% proven (0 `sorry`)**
-/

namespace RayoFOA

/-- Champion formula for both `Rayo_FOA(13) = 18` and `Mayo_FOA(13) = 18`:
    `∃y1. x * S(S(y1)) = S(y1 * (y1 * y1))`. -/
def champ13 : Formula 0 :=
  .ex (.eq (.mul (.var 1) (.succ (.succ (.var 0))))
           (.succ (.mul (.var 0) (.mul (.var 0) (.var 0)))))

theorem champ13_size : champ13.size = 13 := rfl

theorem champ13_uniqueSol : UniqueSol champ13 18 := by
  refine ⟨⟨5, rfl⟩, ?_⟩
  intro m ⟨y, hy⟩
  simp only [Formula.eval, Term.eval, extendEnv] at hy
  -- `y³ + 1 = (y + 2)(y² - 2y + 4) - 7`, so `(y + 2) ∣ 7`, forcing `y = 5`.
  have hdvd : (y + 2) ∣ 7 := by
    have hmul : (y + 2) * (y * y + 4) = y * (y * y) + 2 * (y * y) + 4 * y + 8 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hmul2 : (y + 2) * (m + 2 * y) = y * (y * y) + 1 + (y + 2) * (2 * y) := by
      rw [Nat.mul_add, ← hy]; rw [Nat.mul_comm (y + 2) m]
    have hmul3 : (y + 2) * (2 * y) = 2 * (y * y) + 4 * y := by
      have h2 : y * (2 * y) = 2 * (y * y) := Nat.mul_left_comm y 2 y
      rw [Nat.add_mul]
      omega
    have hdiff : (y + 2) * (y * y + 4) = (y + 2) * (m + 2 * y) + 7 := by omega
    have hle : m + 2 * y ≤ y * y + 4 := by
      by_cases h : m + 2 * y ≤ y * y + 4
      · exact h
      · have hgt : y * y + 4 + 1 ≤ m + 2 * y := by omega
        have : (y + 2) * (y * y + 4 + 1) ≤ (y + 2) * (m + 2 * y) := Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_add] at this
        omega
    refine ⟨y * y + 4 - (m + 2 * y), ?_⟩
    have hsub : (y + 2) * (y * y + 4 - (m + 2 * y)) =
        (y + 2) * (y * y + 4) - (y + 2) * (m + 2 * y) := Nat.mul_sub_left_distrib ..
    omega
  have hy5 : y = 5 := by
    obtain ⟨k, hk⟩ := hdvd
    match k with
    | 0 => simp at hk
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | k' + 4 =>
      have : 2 * 4 ≤ (y + 2) * (k' + 4) := Nat.mul_le_mul (by omega) (by omega)
      omega
  subst hy5
  omega

theorem champ13_minSol : MinSol champ13 18 :=
  ⟨champ13_uniqueSol.1, fun m hm => by have := champ13_uniqueSol.2 m hm; omega⟩

private theorem mem_holdouts13 {l : List (Formula 0)} {φ : Formula 0}
    (hl : φ ∈ l) (hu : φ.usesFreeVar = true) (hp : (!φ.hasPrunableSafe) = true)
    (hd : (!(runPipeline ds13 .both 18 φ).bounds .both 18) = true) :
    φ ∈ holdouts13 l := by
  simp only [holdouts13, holdoutsPipelineSafe, List.mem_filter]
  exact ⟨⟨⟨hl, hu⟩, hp⟩, hd⟩

private theorem mem_s13WrapNot {d : Nat} {l : List (Formula d)} {f : Formula d}
    (hf : f ∈ l) (hnot : f.isNot = false) : Formula.not f ∈ s13WrapNot l := by
  simp only [s13WrapNot, List.mem_flatMap]
  exact ⟨f, hf, by simp [hnot]⟩

private theorem mem_s13WrapEx {d : Nat} {l : List (Formula (d + 1))} {f : Formula (d + 1)}
    (hf : f ∈ l) (huse : (f.usesVarAt 0 && !f.isSplittableAnd) = true) :
    Formula.ex f ∈ s13WrapEx l := by
  simp only [s13WrapEx, List.mem_flatMap]
  exact ⟨f, hf, by simp [huse]⟩

private theorem enumPrunedTerms_zero13 (d : Nat) : enumPrunedTerms d 0 = [] := rfl
private theorem enumPrunedFormulas_zero13 (d : Nat) : enumPrunedFormulas d 0 = [] := rfl
private theorem enumPrunedFormulas_one13 (d : Nat) : enumPrunedFormulas d 1 = [] := rfl
private theorem enumPrunedFormulas_two13 (d : Nat) : enumPrunedFormulas d 2 = [] := rfl

/-- End-to-end assembly of `Rayo_FOA(13) = 18 ∧ Mayo_FOA(13) = 18` from `Chunk1..9`.
    Depends only on the 4 hard elliptic curve `sorry`s (`384c1`, `320d1`) in `Chunk4a`. -/
theorem rayoAndMayoFOA_13 : IsRayoFOA 13 18 ∧ IsMayoFOA 13 18 := by
  apply isRayoAndMayoFOA_of_pipeline ds13 13 18 18 champ13 champ13
    champ13_size champ13_uniqueSol champ13_size champ13_minSol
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
    | 12 => exact Nat.le_trans (rayoFOA_12.2 φ hsz m hm) (by omega)
    | s' + 13 => omega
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
    | 12 => exact Nat.le_trans (mayoFOA_12.2 φ hsz m hm) (by omega)
    | s' + 13 => omega
  · intro φ hmem
    simp only [holdoutsPipelineSafe, List.mem_filter] at hmem
    rcases hmem with ⟨⟨⟨hmem, hfree⟩, hpr⟩, hdec⟩
    rw [show (13 : Nat) = 12 + 1 from rfl, enumPrunedFormulas_step] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((htaut | heqs) | hnots) | hexs) | hands
    · simp at htaut
    · -- Top-level `eq` (s' = 12, sa = 1..6) -> Chunk 1
      simp only [List.mem_flatMap, List.mem_range] at heqs
      rcases heqs with ⟨sa, hsa, a, ha, b, hb, hr⟩
      have hmem_sa : φ ∈ s13EqsAt 0 12 sa := by
        simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
      have hho := mem_holdouts13 hmem_sa hfree hpr hdec
      match sa with
      | 0 => simp [enumPrunedTerms_zero13] at ha
      | 1 => rw [s13_eqs_1] at hho; cases hho
      | 2 => rw [s13_eqs_2] at hho; cases hho
      | 3 => rw [s13_eqs_3] at hho; cases hho
      | 4 => rw [s13_eqs_4] at hho; cases hho
      | 5 => rw [s13_eqs_5] at hho; cases hho
      | 6 => rw [s13_eqs_6] at hho; cases hho
      | sa' + 7 => omega
    · -- Top-level `not(f)` (f size 12)
      simp only [List.mem_flatMap] at hnots
      rcases hnots with ⟨f, hf, hrf⟩
      split at hrf
      · simp at hrf
      · rename_i hnot
        simp only [List.mem_singleton] at hrf; subst hrf
        have hnot_f : f.isNot = false := by
          cases hf_n : f.isNot
          · rfl
          · exact absurd hf_n hnot
        rw [show (12 : Nat) = 11 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((htaut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at htaut
        · -- `not(eq)` -> Chunk 1
          simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
          have hf_sa : f ∈ s13EqsAt 0 11 sa := by
            simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
          have hho := mem_holdouts13 (mem_s13WrapNot hf_sa hnot_f) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero13] at ha
          | 1 => rw [s13_notEqs_1] at hho; cases hho
          | 2 => rw [s13_notEqs_2] at hho; cases hho
          | 3 => rw [s13_notEqs_3] at hho; cases hho
          | 4 => rw [s13_notEqs_4] at hho; cases hho
          | 5 => rw [s13_notEqs_5] at hho; cases hho
          | sa' + 6 => omega
        · -- `not(not(...))` impossible
          simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, _, hrg⟩
          split at hrg
          · simp at hrg
          · simp only [List.mem_singleton] at hrg; subst hrg; simp [Formula.isNot] at hnot_f
        · -- `not(ex(g))` (g size 11)
          simp only [List.mem_flatMap] at hf_ex
          rcases hf_ex with ⟨g, hg, hrg⟩
          split at hrg
          · rename_i huse
            simp only [List.mem_singleton] at hrg; subst hrg
            rw [show (11 : Nat) = 10 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at htaut
            · -- `not(ex(eq))` -> Chunk 2
              simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
              have hg_sa : g ∈ s13EqsAt 1 10 sa := by
                simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
              have hho := mem_holdouts13 (mem_s13WrapNot (mem_s13WrapEx hg_sa huse) hnot_f) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero13] at ha
              | 1 => rw [s13_notExEqs_1] at hho; cases hho
              | 2 => rw [s13_notExEqs_2] at hho; cases hho
              | 3 => exact s13_notExEqs_3_bound _ hho
              | 4 => exact s13_notExEqs_4_bound _ hho
              | 5 => exact s13_notExEqs_5_bound _ hho
              | sa' + 6 => omega
            · -- `not(ex(not(k)))` (k size 10) -> Chunk 3
              simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨k, hk, hrk⟩
              split at hrk
              · simp at hrk
              · rename_i hnotk
                simp only [List.mem_singleton] at hrk; subst hrk
                have hnot_k : k.isNot = false := by
                  cases hk_n : k.isNot
                  · rfl
                  · exact absurd hk_n hnotk
                rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hk
                simp only [List.mem_append] at hk
                rcases hk with (((htaut | hk_eq) | hk_not) | hk_ex) | hk_and
                · simp at htaut
                · simp only [List.mem_flatMap, List.mem_range] at hk_eq
                  rcases hk_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
                  have hk_sa : k ∈ s13EqsAt 1 9 sa := by
                    simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
                  have hho := mem_holdouts13
                    (mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapNot hk_sa hnot_k) huse) hnot_f) hfree hpr hdec
                  match sa with
                  | 0 => simp [enumPrunedTerms_zero13] at ha
                  | 1 => rw [s13_notExNot_eq] at hho; cases hho
                  | 2 => rw [s13_notExNot_eq_2] at hho; cases hho
                  | 3 => rw [s13_notExNot_eq_3] at hho; cases hho
                  | 4 => rw [s13_notExNot_eq_4] at hho; cases hho
                  | sa' + 5 => omega
                · simp only [List.mem_flatMap] at hk_not
                  rcases hk_not with ⟨j, _, hrj⟩
                  split at hrj
                  · simp at hrj
                  · simp only [List.mem_singleton] at hrj; subst hrj; simp [Formula.isNot] at hnot_k
                · have hk_ex' : k ∈ s13WrapEx (enumPrunedFormulas 2 9) := hk_ex
                  have hl := mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapNot hk_ex' hnot_k) huse) hnot_f
                  exact s13_notExNot_ex_bound_fast _ hl hfree hpr
                · simp only [List.mem_flatMap, List.mem_range] at hk_and
                  rcases hk_and with ⟨sa, hsa, a, ha, hr⟩
                  have hk_sa : k ∈ s13AndsAt 1 9 sa := by
                    simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hl := mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapNot hk_sa hnot_k) huse) hnot_f
                  match sa with
                  | 0 => simp [enumPrunedFormulas_zero13] at ha
                  | 1 => simp [enumPrunedFormulas_one13] at ha
                  | 2 => simp [enumPrunedFormulas_two13] at ha
                  | 3 => exact s13_notExNot_and_3_bound _ hl hfree hpr
                  | 4 => exact s13_notExNot_and_4_bound_fast _ hl hfree hpr
                  | sa' + 5 => omega
            · -- `not(ex(ex(k)))` (k size 10) -> Chunk 3
              simp only [List.mem_flatMap] at hg_ex
              rcases hg_ex with ⟨k, hk, hrk⟩
              split at hrk
              · rename_i huse1
                simp only [List.mem_singleton] at hrk; subst hrk
                rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hk
                simp only [List.mem_append] at hk
                rcases hk with (((htaut | hk_eq) | hk_not) | hk_ex) | hk_and
                · simp at htaut
                · simp only [List.mem_flatMap, List.mem_range] at hk_eq
                  rcases hk_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
                  have hk_sa : k ∈ s13EqsAt 2 9 sa := by
                    simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
                  have hl := mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapEx hk_sa huse1) huse) hnot_f
                  exact s13_notExEx_eq_bound_fast sa hsa _ hl hfree hpr
                · have hk_not' : k ∈ s13WrapNot (enumPrunedFormulas 2 9) := hk_not
                  have hl := mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapEx hk_not' huse1) huse) hnot_f
                  exact s13_notExEx_not_bound_fast _ hl hfree hpr
                · have hk_ex' : k ∈ s13WrapEx (enumPrunedFormulas 3 9) := hk_ex
                  have hho := mem_holdouts13
                    (mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapEx hk_ex' huse1) huse) hnot_f) hfree hpr hdec
                  rw [s13_notExEx_ex] at hho; cases hho
                · simp only [List.mem_flatMap, List.mem_range] at hk_and
                  rcases hk_and with ⟨sa, hsa, a, ha, hr⟩
                  have hk_sa : k ∈ s13AndsAt 2 9 sa := by
                    simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hl := mem_s13WrapNot (mem_s13WrapEx (mem_s13WrapEx hk_sa huse1) huse) hnot_f
                  exact s13_notExEx_and_bound_fast sa hsa _ hl hfree hpr
              · simp at hrk
            · -- `not(ex(and))` -> Chunk 2
              simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
              have hg_sa : g ∈ s13AndsAt 1 10 sa := by
                simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
              have hho := mem_holdouts13 (mem_s13WrapNot (mem_s13WrapEx hg_sa huse) hnot_f) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedFormulas_zero13] at ha
              | 1 => simp [enumPrunedFormulas_one13] at ha
              | 2 => simp [enumPrunedFormulas_two13] at ha
              | 3 => rw [s13_notExAnds_3] at hho; cases hho
              | 4 => exact s13_notExAnds_4_bound _ hho
              | 5 => exact s13_notExAnds_5_bound _ hho
              | sa' + 6 => omega
          · simp at hrg
        · -- `not(and)` -> Chunk 1
          simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hr⟩
          have hf_sa : f ∈ s13AndsAt 0 11 sa := by
            simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
          have hho := mem_holdouts13 (mem_s13WrapNot hf_sa hnot_f) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedFormulas_zero13] at ha
          | 1 => simp [enumPrunedFormulas_one13] at ha
          | 2 => simp [enumPrunedFormulas_two13] at ha
          | 3 => rw [s13_notAnds_3] at hho; cases hho
          | 4 => rw [s13_notAnds_4] at hho; cases hho
          | 5 => rw [s13_notAnds_5] at hho; cases hho
          | sa' + 6 => omega
    · -- Top-level `ex(f)` (f size 12)
      simp only [List.mem_flatMap] at hexs
      rcases hexs with ⟨f, hf, hrf⟩
      split at hrf
      · rename_i huse
        simp only [List.mem_singleton] at hrf; subst hrf
        rw [show (12 : Nat) = 11 + 1 from rfl, enumPrunedFormulas_step] at hf
        simp only [List.mem_append] at hf
        rcases hf with (((htaut | hf_eq) | hf_not) | hf_ex) | hf_and
        · simp at htaut
        · -- `ex(eq)` -> Chunk 4
          simp only [List.mem_flatMap, List.mem_range] at hf_eq
          rcases hf_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
          have hf_sa : f ∈ s13EqsAt 1 11 sa := by
            simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
          have hho := mem_holdouts13 (mem_s13WrapEx hf_sa huse) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedTerms_zero13] at ha
          | 1 => rw [s13_exEqs_1] at hho; cases hho
          | 2 => rw [s13_exEqs_2] at hho; cases hho
          | 3 => exact s13_exEqs_3_bound_new _ hho
          | 4 => exact s13_exEqs_4_bound_new no_sq_add_one_eq_x_mul_x2pxp1 no_sq_add_one_eq_x_mul_succ_sq _ hho
          | 5 => exact s13_exEqs_5_bound_new square_ne_cube_add_two no_cube_eq_sq_add_three no_cube_eq_succ_sq_add_one _ hho
          | sa' + 6 => omega
        · -- `ex(not(g))` (g size 11) -> Chunk 6
          simp only [List.mem_flatMap] at hf_not
          rcases hf_not with ⟨g, hg, hrg⟩
          split at hrg
          · simp at hrg
          · rename_i hnotg
            simp only [List.mem_singleton] at hrg; subst hrg
            have hnot_g : g.isNot = false := by
              cases hg_n : g.isNot
              · rfl
              · exact absurd hg_n hnotg
            rw [show (11 : Nat) = 10 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at htaut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
              have hg_sa : g ∈ s13EqsAt 1 10 sa := by
                simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
              have hho := mem_holdouts13 (mem_s13WrapEx (mem_s13WrapNot hg_sa hnot_g) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero13] at ha
              | 1 => rw [s13_exNot_eq_1] at hho; cases hho
              | 2 => rw [s13_exNot_eq_2] at hho; cases hho
              | 3 => rw [s13_exNot_eq_3] at hho; cases hho
              | 4 => rw [s13_exNot_eq_4] at hho; cases hho
              | 5 => rw [s13_exNot_eq_5] at hho; cases hho
              | sa' + 6 => omega
            · simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨k, _, hrk⟩
              split at hrk
              · simp at hrk
              · simp only [List.mem_singleton] at hrk; subst hrk; simp [Formula.isNot] at hnot_g
            · -- `ex(not(ex(k)))` (k size 10) -> Chunk 6a & 6b (100% proven!)
              simp only [List.mem_flatMap] at hg_ex
              rcases hg_ex with ⟨k, hk, hrk⟩
              split at hrk
              · rename_i huse2
                simp only [List.mem_singleton] at hrk; subst hrk
                rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hk
                simp only [List.mem_append] at hk
                rcases hk with (((htaut | hk_eq) | hk_not) | hk_ex) | hk_and
                · simp at htaut
                · simp only [List.mem_flatMap, List.mem_range] at hk_eq
                  rcases hk_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
                  have hk_sa : k ∈ s13EqsAt 2 9 sa := by
                    simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
                  have hl := mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hk_sa huse2) hnot_g) huse
                  exact s13_exNotEx_eq_bound_fast sa hsa _ hl hfree hpr
                · have hk_not' : k ∈ s13WrapNot (enumPrunedFormulas 2 9) := hk_not
                  have hl := mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hk_not' huse2) hnot_g) huse
                  exact s13_exNotEx_not_bound_fast _ hl hfree hpr
                · have hk_ex' : k ∈ s13WrapEx (enumPrunedFormulas 3 9) := hk_ex
                  have hl := mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hk_ex' huse2) hnot_g) huse
                  exact s13_exNotEx_ex_bound_fast _ hl hfree hpr
                · simp only [List.mem_flatMap, List.mem_range] at hk_and
                  rcases hk_and with ⟨sa, hsa, a, ha, hr⟩
                  have hk_sa : k ∈ s13AndsAt 2 9 sa := by
                    simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hl := mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hk_sa huse2) hnot_g) huse
                  exact s13_exNotEx_and_bound_fast sa hsa _ hl hfree hpr
              · simp at hrk
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
              have hg_sa : g ∈ s13AndsAt 1 10 sa := by
                simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
              have hho := mem_holdouts13 (mem_s13WrapEx (mem_s13WrapNot hg_sa hnot_g) huse) hfree hpr hdec
              exact s13_exNot_and_bound sa hsa _ hho
        · -- `ex(ex(g))` (g size 11) -> Chunk 7 (100% proven!)
          simp only [List.mem_flatMap] at hf_ex
          rcases hf_ex with ⟨g, hg, hrg⟩
          split at hrg
          · rename_i huse1
            simp only [List.mem_singleton] at hrg; subst hrg
            rw [show (11 : Nat) = 10 + 1 from rfl, enumPrunedFormulas_step] at hg
            simp only [List.mem_append] at hg
            rcases hg with (((htaut | hg_eq) | hg_not) | hg_ex) | hg_and
            · simp at htaut
            · simp only [List.mem_flatMap, List.mem_range] at hg_eq
              rcases hg_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
              have hg_sa : g ∈ s13EqsAt 2 10 sa := by
                simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
              have hho := mem_holdouts13 (mem_s13WrapEx (mem_s13WrapEx hg_sa huse1) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedTerms_zero13] at ha
              | 1 => rw [s13_exExEqs_1] at hho; cases hho
              | 2 => rw [s13_exExEqs_2] at hho; cases hho
              | 3 => exact s13_exExEqs_3_bound _ hho
              | 4 => rw [s13_exExEqs_4] at hho; cases hho
              | 5 => rw [s13_exExEqs_5] at hho; cases hho
              | sa' + 6 => omega
            · -- `ex(ex(not(k)))` (k size 10) -> Chunk 8 (100% proven!)
              simp only [List.mem_flatMap] at hg_not
              rcases hg_not with ⟨k, hk, hrk⟩
              split at hrk
              · simp at hrk
              · rename_i hnotk
                simp only [List.mem_singleton] at hrk; subst hrk
                have hnot_k : k.isNot = false := by
                  cases hk_n : k.isNot
                  · rfl
                  · exact absurd hk_n hnotk
                rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hk
                simp only [List.mem_append] at hk
                rcases hk with (((htaut | hk_eq) | hk_not) | hk_ex) | hk_and
                · simp at htaut
                · simp only [List.mem_flatMap, List.mem_range] at hk_eq
                  rcases hk_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
                  have hk_sa : k ∈ s13EqsAt 2 9 sa := by
                    simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
                  have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapNot hk_sa hnot_k) huse1) huse
                  match sa with
                  | 0 => simp [enumPrunedTerms_zero13] at ha
                  | 1 => exact s13_exExNot_eq_1_bound _ hl hfree hpr
                  | 2 => exact s13_exExNot_eq_2_bound _ hl hfree hpr
                  | 3 => exact s13_exExNot_eq_3_bound _ hl hfree hpr
                  | 4 => exact s13_exExNot_eq_4_bound _ hl hfree hpr
                  | sa' + 5 => omega
                · simp only [List.mem_flatMap] at hk_not
                  rcases hk_not with ⟨j, _, hrj⟩
                  split at hrj
                  · simp at hrj
                  · simp only [List.mem_singleton] at hrj; subst hrj; simp [Formula.isNot] at hnot_k
                · simp only [List.mem_flatMap] at hk_ex
                  rcases hk_ex with ⟨j, hj, hrj⟩
                  split at hrj
                  · rename_i huse2
                    simp only [List.mem_singleton] at hrj; subst hrj
                    rw [show (9 : Nat) = 8 + 1 from rfl, enumPrunedFormulas_step] at hj
                    simp only [List.mem_append] at hj
                    rcases hj with (((htaut | hj_eq) | hj_not) | hj_ex) | hj_and
                    · simp at htaut
                    · simp only [List.mem_flatMap, List.mem_range] at hj_eq
                      rcases hj_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
                      have hj_sa : j ∈ s13EqsAt 3 8 sa := by
                        simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
                      have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hj_sa huse2) hnot_k) huse1) huse
                      match sa with
                      | 0 => simp [enumPrunedTerms_zero13] at ha
                      | 1 => exact s13_exExNot_ex_eq_1_bound _ hl hfree hpr
                      | 2 => exact s13_exExNot_ex_eq_2_bound _ hl hfree hpr
                      | 3 => exact s13_exExNot_ex_eq_3_bound _ hl hfree hpr
                      | 4 => exact s13_exExNot_ex_eq_4_bound _ hl hfree hpr
                      | sa' + 5 => omega
                    · have hj_not' : j ∈ s13WrapNot (enumPrunedFormulas 3 8) := hj_not
                      have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hj_not' huse2) hnot_k) huse1) huse
                      exact s13_exExNot_ex_not_bound _ hl hfree hpr
                    · have hj_ex' : j ∈ s13WrapEx (enumPrunedFormulas 4 8) := hj_ex
                      have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hj_ex' huse2) hnot_k) huse1) huse
                      exact s13_exExNot_ex_ex_bound _ hl hfree hpr
                    · simp only [List.mem_flatMap, List.mem_range] at hj_and
                      rcases hj_and with ⟨sa, hsa, a, ha, hr⟩
                      have hj_sa : j ∈ s13AndsAt 3 8 sa := by
                        simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                      have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapNot (mem_s13WrapEx hj_sa huse2) hnot_k) huse1) huse
                      match sa with
                      | 0 => simp [enumPrunedFormulas_zero13] at ha
                      | 1 => simp [enumPrunedFormulas_one13] at ha
                      | 2 => simp [enumPrunedFormulas_two13] at ha
                      | 3 => exact s13_exExNot_ex_and_3_bound _ hl hfree hpr
                      | 4 => exact s13_exExNot_ex_and_4_bound _ hl hfree hpr
                      | sa' + 5 => omega
                  · simp at hrj
                · simp only [List.mem_flatMap, List.mem_range] at hk_and
                  rcases hk_and with ⟨sa, hsa, a, ha, hr⟩
                  have hk_sa : k ∈ s13AndsAt 2 9 sa := by
                    simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapNot hk_sa hnot_k) huse1) huse
                  match sa with
                  | 0 => simp [enumPrunedFormulas_zero13] at ha
                  | 1 => simp [enumPrunedFormulas_one13] at ha
                  | 2 => simp [enumPrunedFormulas_two13] at ha
                  | 3 => exact s13_exExNot_and_3_bound _ hl hfree hpr
                  | 4 => exact s13_exExNot_and_4_bound _ hl hfree hpr
                  | sa' + 5 => omega
            · -- `ex(ex(ex(k)))` (k size 10) -> Chunk 9 (100% proven!)
              simp only [List.mem_flatMap] at hg_ex
              rcases hg_ex with ⟨k, hk, hrk⟩
              split at hrk
              · rename_i huse2
                simp only [List.mem_singleton] at hrk; subst hrk
                rw [show (10 : Nat) = 9 + 1 from rfl, enumPrunedFormulas_step] at hk
                simp only [List.mem_append] at hk
                rcases hk with (((htaut | hk_eq) | hk_not) | hk_ex) | hk_and
                · simp at htaut
                · simp only [List.mem_flatMap, List.mem_range] at hk_eq
                  rcases hk_eq with ⟨sa, hsa, a, ha, b, hb, hr⟩
                  have hk_sa : k ∈ s13EqsAt 3 9 sa := by
                    simp only [s13EqsAt, List.mem_flatMap]; exact ⟨a, ha, b, hb, hr⟩
                  have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapEx hk_sa huse2) huse1) huse
                  match sa with
                  | 0 => simp [enumPrunedTerms_zero13] at ha
                  | 1 => exact s13_exExEx_eq_1_bound _ hl hfree hpr
                  | 2 => exact s13_exExEx_eq_2_bound _ hl hfree hpr
                  | 3 => exact s13_exExEx_eq_3_bound _ hl hfree hpr
                  | 4 => exact s13_exExEx_eq_4_bound _ hl hfree hpr
                  | sa' + 5 => omega
                · have hk_not' : k ∈ s13WrapNot (enumPrunedFormulas 3 9) := hk_not
                  have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapEx hk_not' huse2) huse1) huse
                  exact s13_exExEx_not_bound _ hl hfree hpr
                · have hk_ex' : k ∈ s13WrapEx (enumPrunedFormulas 4 9) := hk_ex
                  have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapEx hk_ex' huse2) huse1) huse
                  exact s13_exExEx_ex_bound _ hl hfree hpr
                · simp only [List.mem_flatMap, List.mem_range] at hk_and
                  rcases hk_and with ⟨sa, hsa, a, ha, hr⟩
                  have hk_sa : k ∈ s13AndsAt 3 9 sa := by
                    simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
                  have hl := mem_s13WrapEx (mem_s13WrapEx (mem_s13WrapEx hk_sa huse2) huse1) huse
                  match sa with
                  | 0 => simp [enumPrunedFormulas_zero13] at ha
                  | 1 => simp [enumPrunedFormulas_one13] at ha
                  | 2 => simp [enumPrunedFormulas_two13] at ha
                  | 3 => exact s13_exExEx_and_3_bound _ hl hfree hpr
                  | 4 => exact s13_exExEx_and_4_bound _ hl hfree hpr
                  | sa' + 5 => omega
              · simp at hrk
            · simp only [List.mem_flatMap, List.mem_range] at hg_and
              rcases hg_and with ⟨sa, hsa, a, ha, hr⟩
              have hg_sa : g ∈ s13AndsAt 2 10 sa := by
                simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
              have hho := mem_holdouts13 (mem_s13WrapEx (mem_s13WrapEx hg_sa huse1) huse) hfree hpr hdec
              match sa with
              | 0 => simp [enumPrunedFormulas_zero13] at ha
              | 1 => simp [enumPrunedFormulas_one13] at ha
              | 2 => simp [enumPrunedFormulas_two13] at ha
              | 3 => rw [s13_exExAnds_3] at hho; cases hho
              | 4 => exact s13_exExAnds_4_bound _ hho
              | 5 => exact s13_exExAnds_5_bound _ hho
              | sa' + 6 => omega
          · simp at hrg
        · -- `ex(and)` -> Chunk 5 (100% proven!)
          simp only [List.mem_flatMap, List.mem_range] at hf_and
          rcases hf_and with ⟨sa, hsa, a, ha, hr⟩
          have hf_sa : f ∈ s13AndsAt 1 11 sa := by
            simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
          have hho := mem_holdouts13 (mem_s13WrapEx hf_sa huse) hfree hpr hdec
          match sa with
          | 0 => simp [enumPrunedFormulas_zero13] at ha
          | 1 => simp [enumPrunedFormulas_one13] at ha
          | 2 => simp [enumPrunedFormulas_two13] at ha
          | 3 => rw [s13_exAnds_3] at hho; cases hho
          | 4 => exact s13_exAnds_4_bound _ hho
          | 5 => exact s13_exAnds_5_bound _ hho
          | sa' + 6 => omega
      · simp at hrf
    · -- Top-level `and` (s' = 12, sa = 3..6) -> Chunk 1 (100% proven!)
      simp only [List.mem_flatMap, List.mem_range] at hands
      rcases hands with ⟨sa, hsa, a, ha, hr⟩
      have hmem_sa : φ ∈ s13AndsAt 0 12 sa := by
        simp only [s13AndsAt, List.mem_flatMap]; exact ⟨a, ha, hr⟩
      have hho := mem_holdouts13 hmem_sa hfree hpr hdec
      match sa with
      | 0 => simp [enumPrunedFormulas_zero13] at ha
      | 1 => simp [enumPrunedFormulas_one13] at ha
      | 2 => simp [enumPrunedFormulas_two13] at ha
      | 3 => rw [s13_ands_3] at hho; cases hho
      | 4 => exact s13_ands_4_bound _ hho
      | 5 => rw [s13_ands_5] at hho; cases hho
      | 6 => rw [s13_ands_6] at hho; cases hho
      | sa' + 7 => omega

theorem rayoFOA_13 : IsRayoFOA 13 18 := rayoAndMayoFOA_13.1
theorem mayoFOA_13 : IsMayoFOA 13 18 := rayoAndMayoFOA_13.2

end RayoFOA
