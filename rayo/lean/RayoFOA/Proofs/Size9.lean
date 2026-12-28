import RayoFOA.Deciders.Full
import RayoFOA.Proofs.Small

/-!
# Proof that `Rayo_FOA(9) = 6` and `Mayo_FOA(9) = 6`

Uses `DFSEnum` (`SearchState.steps` with `e = 12`, 3 checkpoints) and
the unified hierarchy-dispatched full decider pipeline `dsFull 6`
(0 holdouts, 0 `sorry`, 100% `decide +kernel`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def s9_q0 : SearchState := SearchState.init (.hole 9 .any)
private def s9_q1 : SearchState := { pending := [RayoFOA.PFormula.ex                 (RayoFOA.PFormula.eq                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.zero))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 1)                     (RayoFOA.PTerm.mul (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.eq                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.zero))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 1)                     (RayoFOA.PTerm.mul (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.eq                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.zero))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg))                     (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.eq                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.any))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.eq                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 1))                   (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.any))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.eq                   (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any))                   (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.any))),               RayoFOA.PFormula.ex (RayoFOA.PFormula.not (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noNot))),               RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.any))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))                   (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))                 (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut)),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))                 (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))],   holdouts := [] }
private def s9_q2 : SearchState := { pending := [RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.zero)                         (RayoFOA.PTerm.add (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 2)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.zero)                         (RayoFOA.PTerm.add (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 3)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.zero)                         (RayoFOA.PTerm.add (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.addArg))))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.zero)                         (RayoFOA.PTerm.add (RayoFOA.PTerm.var 2) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.addArg))))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.zero)                         (RayoFOA.PTerm.add (RayoFOA.PTerm.var 3) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.addArg))))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.zero)                         (RayoFOA.PTerm.mul                           (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulArg))                           (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulArg))))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 2) (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 3) (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.eq                         (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any))                         (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex (RayoFOA.PFormula.not (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noNot)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.any)))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.any)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.and                     (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))                     (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))                   (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))                 (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut)),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))                 (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))],   holdouts := [] }

private theorem s9_step1 : s9_q0.steps (dsFull 6) .both 6 12 = s9_q1 := by decide +kernel
private theorem s9_step2 : s9_q1.steps (dsFull 6) .both 6 12 = s9_q2 := by decide +kernel
private theorem s9_step3 : s9_q2.steps (dsFull 6) .both 6 12 = ⟨[], []⟩ := by decide +kernel

private theorem s9_dfs_wf : SearchState.WF 6 6 (.hole 9 .any) ⟨[], []⟩ := by
  have h := SearchState.init_WF 6 6 (.hole 9 .any)
  have h := SearchState.wf_of_step_eq (Nat.le_refl _) (Nat.le_refl _) h s9_step1
  have h := SearchState.wf_of_step_eq (Nat.le_refl _) (Nat.le_refl _) h s9_step2
  have h := SearchState.wf_of_step_eq (Nat.le_refl _) (Nat.le_refl _) h s9_step3
  exact h

theorem rayoAndMayoFOA_9 : IsRayoFOA 9 6 ∧ IsMayoFOA 9 6 := by
  refine isRayoAndMayoFOA_of_dfs 9 6 6 (numeralFormula 6) (numeralFormula 6)
    (numeralFormula_size 6) (numeralFormula_uniqueSol 6) (numeralFormula_size 6) (numeralFormula_uniqueSol 6).toMinSol ?_ ?_ ?_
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
    | _ + 9 => omega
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
    | _ + 9 => omega
  · exact boundedRM_of_WF_done s9_dfs_wf (fun _ h => by cases h)

theorem rayoFOA_9 : IsRayoFOA 9 6 := rayoAndMayoFOA_9.1
theorem mayoFOA_9 : IsMayoFOA 9 6 := rayoAndMayoFOA_9.2

end RayoFOA
