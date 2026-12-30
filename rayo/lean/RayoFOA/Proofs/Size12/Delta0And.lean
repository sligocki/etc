import RayoFOA.Deciders.Full

/-! # Size 12 Parallel DFS Module: `Delta0And` (`dsFull 12`) -/

namespace RayoFOA.Size12DFS

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def r0_root : PFormula 0 := RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 10 (RayoFOA.TermKind.any))
def r0_holdouts : List (Formula 0) := []
private def r0_q0 : SearchState := SearchState.init r0_root
private def r0_q1 : SearchState := { pending := [RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.succ (RayoFOA.PTerm.succ (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.succ                       (RayoFOA.PTerm.mul                         (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulLeft))                         (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg)))))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.add                       (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.addLeft))                       (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.addArg))))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.mul                       (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulLeft))                       (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.mul                       (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulLeft))                       (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulLeft))                     (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.mulArg)))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 0))                   (RayoFOA.PTerm.mul                     (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.mulLeft))                     (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.mulArg)))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.mulLeft))                   (RayoFOA.PTerm.hole 6 (RayoFOA.TermKind.mulArg))),               RayoFOA.PFormula.eq                 (RayoFOA.PTerm.var 0)                 (RayoFOA.PTerm.mul                   (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.mulLeft))                   (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.mulArg)))],   holdouts := [] }
private theorem r0_step_1 : r0_q0.steps (dsFull 12) .both 12 12 = r0_q1 := by decide +kernel
private theorem r0_step_2 : r0_q1.steps (dsFull 12) .both 12 12 = ⟨[], r0_holdouts⟩ := by decide +kernel
theorem r0_wf : SearchState.WF 12 14 r0_root ⟨[], r0_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r0_root r0_q0 := SearchState.init_WF 12 14 r0_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r0_step_1
  have h2 := SearchState.wf_of_step_eq (by omega) (by omega) h1 r0_step_2
  exact h2

def r1_root : PFormula 0 := RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 9 (RayoFOA.TermKind.any))
def r1_holdouts : List (Formula 0) := []
private def r1_q0 : SearchState := SearchState.init r1_root
private theorem r1_step_1 : r1_q0.steps (dsFull 12) .both 12 12 = ⟨[], r1_holdouts⟩ := by decide +kernel
theorem r1_wf : SearchState.WF 12 14 r1_root ⟨[], r1_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r1_root r1_q0 := SearchState.init_WF 12 14 r1_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r1_step_1
  exact h1

def r2_root : PFormula 0 := RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 8 (RayoFOA.TermKind.any))
def r2_holdouts : List (Formula 0) := []
private def r2_q0 : SearchState := SearchState.init r2_root
private theorem r2_step_1 : r2_q0.steps (dsFull 12) .both 12 12 = ⟨[], r2_holdouts⟩ := by decide +kernel
theorem r2_wf : SearchState.WF 12 14 r2_root ⟨[], r2_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r2_root r2_q0 := SearchState.init_WF 12 14 r2_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r2_step_1
  exact h1

def r3_root : PFormula 0 := RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 7 (RayoFOA.TermKind.any))
def r3_holdouts : List (Formula 0) := []
private def r3_q0 : SearchState := SearchState.init r3_root
private theorem r3_step_1 : r3_q0.steps (dsFull 12) .both 12 12 = ⟨[], r3_holdouts⟩ := by decide +kernel
theorem r3_wf : SearchState.WF 12 14 r3_root ⟨[], r3_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r3_root r3_q0 := SearchState.init_WF 12 14 r3_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r3_step_1
  exact h1

def r4_root : PFormula 0 := RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 6 (RayoFOA.TermKind.any))
def r4_holdouts : List (Formula 0) := []
private def r4_q0 : SearchState := SearchState.init r4_root
private theorem r4_step_1 : r4_q0.steps (dsFull 12) .both 12 12 = ⟨[], r4_holdouts⟩ := by decide +kernel
theorem r4_wf : SearchState.WF 12 14 r4_root ⟨[], r4_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r4_root r4_q0 := SearchState.init_WF 12 14 r4_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r4_step_1
  exact h1

def r5_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 9 (RayoFOA.TermKind.any)))
def r5_holdouts : List (Formula 0) := []
private def r5_q0 : SearchState := SearchState.init r5_root
private theorem r5_step_1 : r5_q0.steps (dsFull 12) .both 12 12 = ⟨[], r5_holdouts⟩ := by decide +kernel
theorem r5_wf : SearchState.WF 12 14 r5_root ⟨[], r5_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r5_root r5_q0 := SearchState.init_WF 12 14 r5_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r5_step_1
  exact h1

def r6_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 8 (RayoFOA.TermKind.any)))
def r6_holdouts : List (Formula 0) := []
private def r6_q0 : SearchState := SearchState.init r6_root
private theorem r6_step_1 : r6_q0.steps (dsFull 12) .both 12 12 = ⟨[], r6_holdouts⟩ := by decide +kernel
theorem r6_wf : SearchState.WF 12 14 r6_root ⟨[], r6_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r6_root r6_q0 := SearchState.init_WF 12 14 r6_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r6_step_1
  exact h1

def r7_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 7 (RayoFOA.TermKind.any)))
def r7_holdouts : List (Formula 0) := []
private def r7_q0 : SearchState := SearchState.init r7_root
private theorem r7_step_1 : r7_q0.steps (dsFull 12) .both 12 12 = ⟨[], r7_holdouts⟩ := by decide +kernel
theorem r7_wf : SearchState.WF 12 14 r7_root ⟨[], r7_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r7_root r7_q0 := SearchState.init_WF 12 14 r7_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r7_step_1
  exact h1

def r8_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 6 (RayoFOA.TermKind.any)))
def r8_holdouts : List (Formula 0) := []
private def r8_q0 : SearchState := SearchState.init r8_root
private theorem r8_step_1 : r8_q0.steps (dsFull 12) .both 12 12 = ⟨[], r8_holdouts⟩ := by decide +kernel
theorem r8_wf : SearchState.WF 12 14 r8_root ⟨[], r8_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r8_root r8_q0 := SearchState.init_WF 12 14 r8_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r8_step_1
  exact h1

def r9_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.eq (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.any)) (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.any)))
def r9_holdouts : List (Formula 0) := []
private def r9_q0 : SearchState := SearchState.init r9_root
private theorem r9_step_1 : r9_q0.steps (dsFull 12) .both 12 12 = ⟨[], r9_holdouts⟩ := by decide +kernel
theorem r9_wf : SearchState.WF 12 14 r9_root ⟨[], r9_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r9_root r9_q0 := SearchState.init_WF 12 14 r9_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r9_step_1
  exact h1

def r11_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.and     (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))     (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noTaut)))
def r11_holdouts : List (Formula 0) := []
private def r11_q0 : SearchState := SearchState.init r11_root
private theorem r11_step_1 : r11_q0.steps (dsFull 12) .both 12 12 = ⟨[], r11_holdouts⟩ := by decide +kernel
theorem r11_wf : SearchState.WF 12 14 r11_root ⟨[], r11_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r11_root r11_q0 := SearchState.init_WF 12 14 r11_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r11_step_1
  exact h1

def r12_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.and     (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.andLeft))     (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut)))
def r12_holdouts : List (Formula 0) := []
private def r12_q0 : SearchState := SearchState.init r12_root
private theorem r12_step_1 : r12_q0.steps (dsFull 12) .both 12 12 = ⟨[], r12_holdouts⟩ := by decide +kernel
theorem r12_wf : SearchState.WF 12 14 r12_root ⟨[], r12_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r12_root r12_q0 := SearchState.init_WF 12 14 r12_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r12_step_1
  exact h1

def r13_root : PFormula 0 := RayoFOA.PFormula.not   (RayoFOA.PFormula.and     (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.andLeft))     (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut)))
def r13_holdouts : List (Formula 0) := []
private def r13_q0 : SearchState := SearchState.init r13_root
private theorem r13_step_1 : r13_q0.steps (dsFull 12) .both 12 12 = ⟨[], r13_holdouts⟩ := by decide +kernel
theorem r13_wf : SearchState.WF 12 14 r13_root ⟨[], r13_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r13_root r13_q0 := SearchState.init_WF 12 14 r13_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r13_step_1
  exact h1

def r21_root : PFormula 0 := RayoFOA.PFormula.ex   (RayoFOA.PFormula.and     (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))     (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noTaut)))
def r21_holdouts : List (Formula 0) := []
private def r21_q0 : SearchState := SearchState.init r21_root
private theorem r21_step_1 : r21_q0.steps (dsFull 12) .both 12 12 = ⟨[], r21_holdouts⟩ := by decide +kernel
theorem r21_wf : SearchState.WF 12 14 r21_root ⟨[], r21_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r21_root r21_q0 := SearchState.init_WF 12 14 r21_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r21_step_1
  exact h1

def r22_root : PFormula 0 := RayoFOA.PFormula.ex   (RayoFOA.PFormula.and     (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.andLeft))     (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut)))
def r22_holdouts : List (Formula 0) := []
private def r22_q0 : SearchState := SearchState.init r22_root
private def r22_q1 : SearchState := { pending := [RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.succ (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.mul                       (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulLeft))                       (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                   (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.any)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any))                     (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                   (RayoFOA.PFormula.not (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noNot)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.any)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 2)))                   (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any))))                   (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 2) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any))))                   (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut)))],   holdouts := [] }
private theorem r22_step_1 : r22_q0.steps (dsFull 12) .both 12 12 = r22_q1 := by decide +kernel
private theorem r22_step_2 : r22_q1.steps (dsFull 12) .both 12 12 = ⟨[], r22_holdouts⟩ := by decide +kernel
theorem r22_wf : SearchState.WF 12 14 r22_root ⟨[], r22_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r22_root r22_q0 := SearchState.init_WF 12 14 r22_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r22_step_1
  have h2 := SearchState.wf_of_step_eq (by omega) (by omega) h1 r22_step_2
  exact h2

def r23_root : PFormula 0 := RayoFOA.PFormula.ex   (RayoFOA.PFormula.and     (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.andLeft))     (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut)))
def r23_holdouts : List (Formula 0) := []
private def r23_q0 : SearchState := SearchState.init r23_root
private def r23_q1 : SearchState := { pending := [RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 1))))                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 2) (RayoFOA.PTerm.var 1))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 1))))                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 2) (RayoFOA.PTerm.var 2))))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.succ (RayoFOA.PTerm.var 1))))                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.any)))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any))))                   (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.not (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.any))))                   (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.ex                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.any)))                   (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.noTaut)))],   holdouts := [] }
private theorem r23_step_1 : r23_q0.steps (dsFull 12) .both 12 12 = r23_q1 := by decide +kernel
private theorem r23_step_2 : r23_q1.steps (dsFull 12) .both 12 12 = ⟨[], r23_holdouts⟩ := by decide +kernel
theorem r23_wf : SearchState.WF 12 14 r23_root ⟨[], r23_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r23_root r23_q0 := SearchState.init_WF 12 14 r23_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r23_step_1
  have h2 := SearchState.wf_of_step_eq (by omega) (by omega) h1 r23_step_2
  exact h2

def r24_root : PFormula 0 := RayoFOA.PFormula.and   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))   (RayoFOA.PFormula.hole 8 (RayoFOA.FormKind.noTaut))
def r24_holdouts : List (Formula 0) := []
private def r24_q0 : SearchState := SearchState.init r24_root
private def r24_q1 : SearchState := { pending := [RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.succ                       (RayoFOA.PTerm.mul (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.add                       (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.addLeft))                       (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.addArg))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.mul                       (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.mulLeft))                       (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.var 0)                     (RayoFOA.PTerm.mul                       (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulLeft))                       (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.mulArg))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 5 (RayoFOA.TermKind.any)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.hole 2 (RayoFOA.TermKind.any))                     (RayoFOA.PTerm.hole 4 (RayoFOA.TermKind.any)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any))                     (RayoFOA.PTerm.hole 3 (RayoFOA.TermKind.any)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.not (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noNot)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.any)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.and                     (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))                     (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))                   (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any)))                 (RayoFOA.PFormula.hole 8 (RayoFOA.FormKind.noTaut))],   holdouts := [] }
private theorem r24_step_1 : r24_q0.steps (dsFull 12) .both 12 12 = r24_q1 := by decide +kernel
private theorem r24_step_2 : r24_q1.steps (dsFull 12) .both 12 12 = ⟨[], r24_holdouts⟩ := by decide +kernel
theorem r24_wf : SearchState.WF 12 14 r24_root ⟨[], r24_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r24_root r24_q0 := SearchState.init_WF 12 14 r24_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r24_step_1
  have h2 := SearchState.wf_of_step_eq (by omega) (by omega) h1 r24_step_2
  exact h2

def r25_root : PFormula 0 := RayoFOA.PFormula.and   (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.andLeft))   (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noTaut))
def r25_holdouts : List (Formula 0) := []
private def r25_q0 : SearchState := SearchState.init r25_root
private def r25_q1 : SearchState := { pending := [RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.var 0)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.var 1)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.var 2)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.not                         (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 2) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any))))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.any)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.any))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero)))                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.eq                     (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any))                     (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any))))                 (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noTaut)),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.any)))                 (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noTaut))],   holdouts := [] }
private def r25_q2 : SearchState := { pending := [RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 3) (RayoFOA.PTerm.var 1)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 3) (RayoFOA.PTerm.var 2)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.not                     (RayoFOA.PFormula.ex                       (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 3) (RayoFOA.PTerm.var 3)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.any)))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1)))                 (RayoFOA.PFormula.and                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.andLeft))                   (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.noTaut))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex                   (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any))))                 (RayoFOA.PFormula.hole 7 (RayoFOA.FormKind.noTaut))],   holdouts := [] }
private theorem r25_step_1 : r25_q0.steps (dsFull 12) .both 12 12 = r25_q1 := by decide +kernel
private theorem r25_step_2 : r25_q1.steps (dsFull 12) .both 12 12 = r25_q2 := by decide +kernel
private theorem r25_step_3 : r25_q2.steps (dsFull 12) .both 12 12 = ⟨[], r25_holdouts⟩ := by decide +kernel
theorem r25_wf : SearchState.WF 12 14 r25_root ⟨[], r25_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r25_root r25_q0 := SearchState.init_WF 12 14 r25_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r25_step_1
  have h2 := SearchState.wf_of_step_eq (by omega) (by omega) h1 r25_step_2
  have h3 := SearchState.wf_of_step_eq (by omega) (by omega) h2 r25_step_3
  exact h3

def r26_root : PFormula 0 := RayoFOA.PFormula.and   (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.andLeft))   (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut))
def r26_holdouts : List (Formula 0) := []
private def r26_q0 : SearchState := SearchState.init r26_root
private def r26_q1 : SearchState := { pending := [RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.zero))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 0))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.not (RayoFOA.PFormula.eq (RayoFOA.PTerm.zero) (RayoFOA.PTerm.var 1))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.not                       (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.not                       (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any)))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 3 (RayoFOA.FormKind.any))))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 0) (RayoFOA.PTerm.var 1))))                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 5 (RayoFOA.FormKind.any))),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.not                   (RayoFOA.PFormula.ex                     (RayoFOA.PFormula.eq (RayoFOA.PTerm.var 1) (RayoFOA.PTerm.hole 1 (RayoFOA.TermKind.any)))))                 (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut)),               RayoFOA.PFormula.and                 (RayoFOA.PFormula.ex (RayoFOA.PFormula.hole 4 (RayoFOA.FormKind.any)))                 (RayoFOA.PFormula.hole 6 (RayoFOA.FormKind.noTaut))],   holdouts := [] }
private theorem r26_step_1 : r26_q0.steps (dsFull 12) .both 12 12 = r26_q1 := by decide +kernel
private theorem r26_step_2 : r26_q1.steps (dsFull 12) .both 12 12 = ⟨[], r26_holdouts⟩ := by decide +kernel
theorem r26_wf : SearchState.WF 12 14 r26_root ⟨[], r26_holdouts⟩ := by
  have h0 : SearchState.WF 12 14 r26_root r26_q0 := SearchState.init_WF 12 14 r26_root
  have h1 := SearchState.wf_of_step_eq (by omega) (by omega) h0 r26_step_1
  have h2 := SearchState.wf_of_step_eq (by omega) (by omega) h1 r26_step_2
  exact h2

end RayoFOA.Size12DFS
