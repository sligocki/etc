import RayoFOA.Proofs.Small
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10
import RayoFOA.Proofs.Size11
import RayoFOA.Proofs.Size12.Delta0And
import RayoFOA.Proofs.Size12.ExEq
import RayoFOA.Proofs.Size12.NotEx
import RayoFOA.Proofs.Size12.ExNot
import RayoFOA.Proofs.Size12.ExExA
import RayoFOA.Proofs.Size12.ExExB
import RayoFOA.NumberTheory.Mordell

/-!
# Proof that `Rayo_FOA(12) = 12` and `Mayo_FOA(12) = 14`

- `Rayo_FOA(12) = 12`: champion `x = SSS0 * SSSS0` (AST size 12, unique solution 12).
- `Mayo_FOA(12) = 14`: champion `∃y1. x + 2 = y1 * (y1 * (y1 * y1))` (AST size 12, minimum solution 14).

Uses `DFSEnum` (`splitByPrefix 2`, `e = 12`) + `dsFull 12` across 6 parallel hierarchy modules
(`Delta0And`, `ExEq`, `NotEx`, `ExNot`, `ExExA`, `ExExB`), leaving only 14 holdouts total
(discharging the Mordell curve `y² = x³ + 2` via `RayoFOA.NumberTheory.Mordell`).
-/

namespace RayoFOA

open Size12DFS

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

private theorem bound12_of_unsat {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) : BoundedRM 12 14 φ :=
  ⟨fun m hm => absurd hm.1 (h m), fun m hm => absurd hm.1 (h m)⟩

private theorem bound12_of_two_witnesses {φ : Formula 0} (c1 c2 : Nat) (_hne : c1 ≠ c2)
    (hc1 : c1 ≤ 14) (h1 : Sat φ c1) (h2 : Sat φ c2) : BoundedRM 12 14 φ :=
  ⟨fun m hm => by have e1 := hm.2 c1 h1; have e2 := hm.2 c2 h2; omega,
   fun m hm => by have := hm.2 c1 h1; omega⟩

private theorem r16_holdouts_bound (hMordell : ∀ a b : Nat, a * a ≠ b * (b * b) + 2) :
    ∀ φ ∈ r16_holdouts, BoundedRM 12 14 φ := by
  intro φ h
  simp only [r16_holdouts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound12_of_unsat fun m ⟨y, hy⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact hMordell m y hy
  · exact bound12_of_unsat fun m ⟨y, hy⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      exact hMordell y m hy
  · exact bound12_of_two_witnesses 14 79 (by omega) (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩
  · exact bound12_of_two_witnesses 14 79 (by omega) (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩

private theorem r10_holdouts_bound : ∀ φ ∈ r10_holdouts, BoundedRM 12 14 φ := by
  intro φ h
  simp only [r10_holdouts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound12_of_unsat fun m hm =>
      hm ⟨m + 2, m + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound12_of_unsat fun m hm => by
      cases m with
      | zero => exact hm ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv]⟩
      | succ k =>
        refine hm ⟨4 * k + 2, 2 * (k + 1), ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h1 : (2 * (k + 1)) * (2 * (k + 1)) = (k + 1) * (4 * (k + 1)) := by ring
        have h2 : 4 * k + 2 + 1 + 1 = 4 * (k + 1) := by omega
        rw [h2]; exact h1
  · exact bound12_of_unsat fun m hm => by
      refine hm ⟨2 * (m + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      rw [Nat.mul_comm (2 * (m + 1)) m, ← Nat.mul_assoc, Nat.mul_comm m 2]
      rw [Nat.mul_comm (m + 1) (m + m), Nat.two_mul]
  · exact bound12_of_unsat fun m hm => by
      refine hm ⟨m + m + 1, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      exact Nat.mul_comm (m + m + 1) m

private theorem r19_holdouts_bound : ∀ φ ∈ r19_holdouts, BoundedRM 12 14 φ := by
  intro φ h
  simp only [r19_holdouts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound12_of_unsat fun m ⟨y1, hy1⟩ =>
      hy1 ⟨m + y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound12_of_unsat fun m ⟨y1, hy1⟩ =>
      hy1 ⟨m, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exact bound12_of_unsat fun m ⟨y1, hy1⟩ =>
      hy1 ⟨1, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exact bound12_of_unsat fun m ⟨y1, hy1⟩ =>
      hy1 ⟨0, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exact bound12_of_unsat fun m ⟨y1, hy1⟩ =>
      hy1 ⟨1, by simp [Formula.eval, Term.eval, extendEnv, Nat.add_comm]⟩
  · exact bound12_of_two_witnesses 0 1 (by omega) (by omega)
      ⟨5, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩
      ⟨6, fun ⟨y2, hy2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at hy2⟩

private theorem r20_sub_eq :
    PFormula.expandFormulaOnly (.ex (.ex (.hole 10 .any))) =
      [r20_0_root, r20_1_root, r20_2_root, r20_3_root,
       r20_4_root, r20_5_root, r20_6_root, r20_7_root] := rfl

private theorem r20_bound :
    ∀ φ : Formula 0, (.ex (.ex (.hole 10 .any)) : PFormula 0).Matches φ →
      φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true → BoundedRM 12 14 φ := by
  intro φ hm hfree hpr
  obtain ⟨sr, hsr, hmsr⟩ := PFormula.expandFormulaOnly_complete (.ex (.ex (.hole 10 .any))) hm
  rw [r20_sub_eq] at hsr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
  rcases hsr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundedRM_of_WF_done r20_0_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_1_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_2_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_3_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_4_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_5_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_6_wf (fun _ h => by cases h) φ hmsr hfree hpr
  · exact boundedRM_of_WF_done r20_7_wf (fun _ h => by cases h) φ hmsr hfree hpr

private theorem s12_split_eq :
    splitByPrefix 2 [.hole 12 .any] =
      [ r0_root, r1_root, r2_root, r3_root, r4_root, r5_root, r6_root, r7_root, r8_root, r9_root
      , r10_root, r11_root, r12_root, r13_root, r14_root, r15_root, r16_root, r17_root, r18_root
      , r19_root, .ex (.ex (.hole 10 .any)), r21_root, r22_root, r23_root, r24_root, r25_root, r26_root ] := rfl

/-- `Rayo_FOA(12) = 12 ∧ Mayo_FOA(12) = 14` conditional ONLY on the Mordell curve `y² = x³ + 2`. -/
theorem rayoAndMayoFOA_12_of_mordell (hMordell : ∀ a b : Nat, a * a ≠ b * (b * b) + 2) :
    IsRayoFOA 12 12 ∧ IsMayoFOA 12 14 := by
  refine isRayoAndMayoFOA_of_dfs 12 12 14 champ12 champMayo12
    champ12_size champ12_uniqueSol champMayo12_size champMayo12_minSol ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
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
    | _ + 12 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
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
    | _ + 12 => omega
  · refine boundedRM_of_splitByPrefix 2 (.hole 12 .any) ?_
    intro r hr φ hmr hfree hpr
    rw [s12_split_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact boundedRM_of_WF_done r10_wf r10_holdouts_bound φ hmr hfree hpr
    · exact boundedRM_of_WF_done r11_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r12_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r13_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r14_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r15_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r16_wf (r16_holdouts_bound hMordell) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r17_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r18_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r19_wf r19_holdouts_bound φ hmr hfree hpr
    · exact r20_bound φ hmr hfree hpr
    · exact boundedRM_of_WF_done r21_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r22_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r23_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r24_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r25_wf (fun _ h => by cases h) φ hmr hfree hpr
    · exact boundedRM_of_WF_done r26_wf (fun _ h => by cases h) φ hmr hfree hpr

/-- Unconditional proof of `Rayo_FOA(12) = 12 ∧ Mayo_FOA(12) = 14` (0 `sorry`). -/
theorem rayoAndMayoFOA_12 : IsRayoFOA 12 12 ∧ IsMayoFOA 12 14 :=
  rayoAndMayoFOA_12_of_mordell (fun a b h => square_ne_cube_add_two ⟨a, b, h⟩)

theorem rayoFOA_12 : IsRayoFOA 12 12 := rayoAndMayoFOA_12.1
theorem mayoFOA_12 : IsMayoFOA 12 14 := rayoAndMayoFOA_12.2

end RayoFOA
