import RayoFOA.Proofs.Size12
import RayoFOA.Proofs.Size13.Delta0
import RayoFOA.Proofs.Size13.AndExAnd
import RayoFOA.Proofs.Size13.ExEqA
import RayoFOA.Proofs.Size13.ExEqB
import RayoFOA.Proofs.Size13.NotExEqAnd
import RayoFOA.Proofs.Size13.NotExNot
import RayoFOA.Proofs.Size13.NotExExA
import RayoFOA.Proofs.Size13.NotExExB
import RayoFOA.Proofs.Size13.ExNotEqAnd
import RayoFOA.Proofs.Size13.ExNotExA
import RayoFOA.Proofs.Size13.ExNotExB
import RayoFOA.Proofs.Size13.ExExEqAnd
import RayoFOA.Proofs.Size13.ExExNot
import RayoFOA.Proofs.Size13.ExExExA
import RayoFOA.Proofs.Size13.ExExExB
import RayoFOA.Proofs.Size13.HoldoutProofs

/-!
# Unconditional Proof of `Rayo_FOA(13) = 18` and `Mayo_FOA(13) = 18`

Champion formula (AST size 13, unique solution 18, minimum solution 18):
  `∃y1. x * S(S(y1)) = S(y1 * (y1 * y1))`
i.e. `x * (y1 + 2) = y1³ + 1`, whose unique natural solution is `y1 = 5, x = 18`
since `(y1 + 2) ∣ 7`.

Uses `DFSEnum` (`splitByPrefix 2` + `expandFormulaOnly`) + `dsFull 18` across 15 parallel
hierarchy modules (`Delta0`, `AndExAnd`, `ExEqA/B`, `NotExEqAnd`, `NotExNot`, `NotExExA/B`,
`ExNotEqAnd`, `ExNotExA/B`, `ExExEqAnd`, `ExExNot`, `ExExExA/B`), leaving 175 holdouts
discharged in `Size13.HoldoutProofs` (0 `sorry`, 100% kernel-checked).
-/

namespace RayoFOA

open Size13DFS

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

/-! ## Sub-Root Expansion Bridges -/

private theorem subset_bound {l1 l2 : List (Formula 0)}
    (hsub : l1.all (fun φ => l2.contains φ) = true)
    (hb : ∀ φ ∈ l2, BoundedRM 18 18 φ) : ∀ φ ∈ l1, BoundedRM 18 18 φ := by
  intro φ hφ
  have hall := List.all_eq_true.mp hsub φ hφ
  exact hb φ (List.elem_iff.mp hall)

private theorem r11_6_sub_eq :
    PFormula.expandFormulaOnly (.not (.ex (.ex (.hole 10 .any)))) =
      [r11_6_0_root, r11_6_1_root, r11_6_2_root, r11_6_3_root,
       r11_6_4_root, r11_6_5_root, r11_6_6_root, r11_6_7_root] := rfl

private theorem r11_6_bound :
    ∀ φ : Formula 0, (.not (.ex (.ex (.hole 10 .any))) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 18 18 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.not (.ex (.ex (.hole 10 .any)))) hm
  rw [r11_6_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r11_6_0_wf (subset_bound (by decide) r11_6_0_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_2_wf (subset_bound (by decide) r11_6_2_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_3_wf (subset_bound (by decide) r11_6_3_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_4_wf (subset_bound (by decide) r11_6_4_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_5_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_6_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_6_7_wf (subset_bound (by decide) r11_6_7_holdouts_bound) φ hmsr hfree hpr

private theorem r11_sub_eq :
    PFormula.expandFormulaOnly (.not (.ex (.hole 11 .any))) =
      [r11_0_root, r11_1_root, r11_2_root, r11_3_root, r11_4_root,
       r11_5_root, .not (.ex (.ex (.hole 10 .any))), r11_7_root, r11_8_root, r11_9_root] := rfl

private theorem r11_bound :
    ∀ φ : Formula 0, (.not (.ex (.hole 11 .any)) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 18 18 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.not (.ex (.hole 11 .any))) hm
  rw [r11_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r11_0_wf (subset_bound (by decide) r11_0_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_2_wf (subset_bound (by decide) r11_2_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_3_wf (subset_bound (by decide) r11_3_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_4_wf (subset_bound (by decide) r11_4_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_5_wf (subset_bound (by decide) r11_5_holdouts_bound) φ hmsr hfree hpr
  · exact r11_6_bound φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_7_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_8_wf (subset_bound (by decide) r11_8_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r11_9_wf (subset_bound (by decide) r11_9_holdouts_bound) φ hmsr hfree hpr

private theorem r20_5_sub_eq :
    PFormula.expandFormulaOnly (.ex (.not (.ex (.hole 10 .any)))) =
      [r20_5_0_root, r20_5_1_root, r20_5_2_root, r20_5_3_root,
       r20_5_4_root, r20_5_5_root, r20_5_6_root, r20_5_7_root] := rfl

private theorem r20_5_bound :
    ∀ φ : Formula 0, (.ex (.not (.ex (.hole 10 .any))) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 18 18 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.ex (.not (.ex (.hole 10 .any)))) hm
  rw [r20_5_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r20_5_0_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_2_wf (subset_bound (by decide) r20_5_2_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_3_wf (subset_bound (by decide) r20_5_3_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_4_wf (subset_bound (by decide) r20_5_4_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_5_wf (subset_bound (by decide) r20_5_5_holdouts_bound) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_6_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_7_wf (subset_bound (by decide) r20_5_7_holdouts_bound) φ hmsr hfree hpr

private theorem r20_sub_eq :
    PFormula.expandFormulaOnly (.ex (.not (.hole 11 .noNot))) =
      [r20_0_root, r20_1_root, r20_2_root, r20_3_root, r20_4_root,
       .ex (.not (.ex (.hole 10 .any))), r20_6_root, r20_7_root, r20_8_root] := rfl

private theorem r20_bound :
    ∀ φ : Formula 0, (.ex (.not (.hole 11 .noNot)) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 18 18 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.ex (.not (.hole 11 .noNot))) hm
  rw [r20_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r20_0_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_2_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_3_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_4_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact r20_5_bound φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_6_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_7_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_8_wf (subset_bound (by decide) r20_8_holdouts_bound) φ hmsr hfree hpr

private theorem r21_6_sub_eq :
    PFormula.expandFormulaOnly (.ex (.ex (.ex (.hole 10 .any)))) =
      [r21_6_0_root, r21_6_1_root, r21_6_2_root, r21_6_3_root,
       r21_6_4_root, r21_6_5_root, r21_6_6_root, r21_6_7_root] := rfl

private theorem r21_6_bound :
    ∀ φ : Formula 0, (.ex (.ex (.ex (.hole 10 .any))) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 18 18 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.ex (.ex (.ex (.hole 10 .any)))) hm
  rw [r21_6_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r21_6_0_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_2_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_3_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_4_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_5_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_6_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_6_7_wf (fun _ h => by cases h) φ hmsr hfree hpr

private theorem r21_sub_eq :
    PFormula.expandFormulaOnly (.ex (.ex (.hole 11 .any))) =
      [r21_0_root, r21_1_root, r21_2_root, r21_3_root, r21_4_root,
       r21_5_root, .ex (.ex (.ex (.hole 10 .any))), r21_7_root, r21_8_root, r21_9_root] := rfl

private theorem r21_bound :
    ∀ φ : Formula 0, (.ex (.ex (.hole 11 .any)) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 18 18 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.ex (.ex (.hole 11 .any))) hm
  rw [r21_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r21_0_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_2_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_3_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_4_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_5_wf (subset_bound (by decide) r21_5_holdouts_bound) φ hmsr hfree hpr
  · exact r21_6_bound φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_7_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_8_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r21_9_wf (fun _ h => by cases h) φ hmsr hfree hpr

private theorem s13_split_eq :
    splitByPrefix 2 [.hole 13 .any] =
      [ r0_root, r1_root, r2_root, r3_root, r4_root, r5_root, r6_root, r7_root, r8_root, r9_root
      , r10_root, .not (.ex (.hole 11 .any)), r12_root, r13_root, r14_root
      , r15_root, r16_root, r17_root, r18_root, r19_root
      , .ex (.not (.hole 11 .noNot)), .ex (.ex (.hole 11 .any))
      , r22_root, r23_root, r24_root, r25_root, r26_root, r27_root, r28_root ] := rfl

/-- End-to-end unconditional proof of `Rayo_FOA(13) = 18 ∧ Mayo_FOA(13) = 18` (0 `sorry`). -/
theorem rayoAndMayoFOA_13 : IsRayoFOA 13 18 ∧ IsMayoFOA 13 18 := by
  refine isRayoAndMayoFOA_of_dfs 13 18 18 champ13 champ13
    champ13_size champ13_uniqueSol champ13_size champ13_minSol ?_ ?_ ?_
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
    | _ + 13 => omega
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
    | _ + 13 => omega
  · refine boundedRM_of_splitByPrefix 2 (.hole 13 .any) ?_
    intro r hr φ hmr hfree hpr
    rw [s13_split_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact boundedRM_of_WF_done r0_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r1_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r2_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r3_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r4_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r5_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r6_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r7_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r8_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r9_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r10_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact r11_bound φ hmr hfree hpr
    · exact boundedRM_of_WF_done r12_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r13_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r14_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r15_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r16_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r17_wf (subset_bound (by decide) r17_holdouts_bound) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r18_wf (subset_bound (by decide) r18_holdouts_bound) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r19_wf (subset_bound (by decide) r19_holdouts_bound) φ hmr hfree hpr
    · exact r20_bound φ hmr hfree hpr
    · exact r21_bound φ hmr hfree hpr
    · exact boundedRM_of_WF_done r22_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r23_wf (subset_bound (by decide) r23_holdouts_bound) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r24_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r25_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r26_wf (subset_bound (by decide) r26_holdouts_bound) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r27_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r28_wf (fun _ h => by cases h) φ hmr hfree hpr

theorem rayoFOA_13 : IsRayoFOA 13 18 := rayoAndMayoFOA_13.1
theorem mayoFOA_13 : IsMayoFOA 13 18 := rayoAndMayoFOA_13.2

end RayoFOA
