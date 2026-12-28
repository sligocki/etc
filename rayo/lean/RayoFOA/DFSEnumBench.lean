import RayoFOA.DFSEnum
import RayoFOA.Deciders.Standard
import RayoFOA.Proofs.Small

/-!
# Apples-to-Apples Correctness & RSS Benchmark for `RayoFOA.DFSEnum`

Compares checkpointed DFS (`e = 14`, 16,384 steps per `decide +kernel` call) against
`Size10.lean` (table-based `enumPrunedFormulas 0 10`: 71.0s, 11.33 GB RSS).
-/

namespace RayoFOA.DFSBench

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## 1. Size 9 End-to-End Proof & Axiom Audit -/

theorem dfs_size9_done :
    (SearchState.init (.hole 9 .any)).steps (standardDecidersV3 10 6) .both 6 14 = ⟨[], []⟩ := by
  decide +kernel

theorem rayoAndMayoFOA_9_dfs : IsRayoFOA 9 6 ∧ IsMayoFOA 9 6 := by
  refine isRayoAndMayoFOA_of_dfs 9 6 6 (numeralFormula 6) (numeralFormula 6)
    (numeralFormula_size 6) (numeralFormula_uniqueSol 6)
    (numeralFormula_size 6) (numeralFormula_uniqueSol 6).toMinSol ?_ ?_ ?_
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
  · exact boundedRM_of_dfs_root (standardDecidersV3 10 6) 6 6 6 14
      (Nat.le_refl _) (Nat.le_refl _) (.hole 9 .any) [] dfs_size9_done (fun _ h => by cases h)

#print axioms rayoAndMayoFOA_9_dfs

/-! ## 2. Checkpointed Size 10 DFS (3 × `steps 14`) -/

def ds10 : List Decider := standardDecidersV3 10 7

def s10_holdouts : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.not (.ex (.eq (.succ (.var 2)) (.add (.var 0) (.var 1))))))
  ]

def s10_q1 : SearchState :=
  { pending :=
      [ .ex (.not (.ex (.eq .zero (.succ (.succ (.mul (.var 1) (.var 0)))))))
      , .ex (.not (.ex (.eq .zero (.succ (.succ (.mul (.var 1) (.var 1)))))))
      , .ex (.not (.ex (.eq .zero (.succ (.succ (.mul (.var 1) (.var 2)))))))
      , .ex (.not (.ex (.eq .zero (.succ (.succ (.mul (.var 2) (.hole 1 .mulArg)))))))
      , .ex (.not (.ex (.eq .zero (.succ (.mul (.hole 1 .mulArg) (.hole 2 .mulArg))))))
      , .ex (.not (.ex (.eq .zero (.add (.hole 1 .addArg) (.hole 3 .addArg)))))
      , .ex (.not (.ex (.eq .zero (.mul (.hole 1 .mulArg) (.hole 3 .mulArg)))))
      , .ex (.not (.ex (.eq .zero (.mul (.hole 2 .mulArg) (.hole 2 .mulArg)))))
      , .ex (.not (.ex (.eq (.var 0) (.hole 5 .any))))
      , .ex (.not (.ex (.eq (.var 1) (.hole 5 .any))))
      , .ex (.not (.ex (.eq (.var 2) (.hole 5 .any))))
      , .ex (.not (.ex (.eq (.hole 2 .any) (.hole 4 .any))))
      , .ex (.not (.ex (.eq (.hole 3 .any) (.hole 3 .any))))
      , .ex (.not (.ex (.not (.hole 6 .noNot))))
      , .ex (.not (.ex (.ex (.hole 6 .any))))
      , .ex (.not (.ex (.and (.hole 3 .noTaut) (.hole 3 .noTaut))))
      , .ex (.not (.and (.hole 3 .noTaut) (.hole 4 .noTaut)))
      , .ex (.ex (.hole 8 .any))
      , .ex (.and (.hole 3 .noTaut) (.hole 5 .noTaut))
      , .ex (.and (.hole 4 .noTaut) (.hole 4 .noTaut))
      , .and (.hole 3 .noTaut) (.hole 6 .noTaut)
      , .and (.hole 4 .noTaut) (.hole 5 .noTaut)
      ]
    holdouts := s10_holdouts }

def s10_q2 : SearchState :=
  { pending :=
      [ .ex (.ex (.ex (.not (.ex (.eq (.var 3) (.add (.var 1) (.var 4)))))))
      , .ex (.ex (.ex (.not (.ex (.eq (.var 3) (.add (.var 2) (.hole 1 .addArg)))))))
      , .ex (.ex (.ex (.not (.ex (.eq (.var 3) (.add (.var 3) (.hole 1 .addArg)))))))
      , .ex (.ex (.ex (.not (.ex (.eq (.var 3) (.add (.var 4) (.hole 1 .addArg)))))))
      , .ex (.ex (.ex (.not (.ex (.eq (.var 3) (.mul (.hole 1 .mulArg) (.hole 1 .mulArg)))))))
      , .ex (.ex (.ex (.not (.ex (.eq (.var 4) (.hole 3 .any))))))
      , .ex (.ex (.ex (.not (.ex (.eq (.hole 2 .any) (.hole 2 .any))))))
      , .ex (.ex (.ex (.not (.ex (.not (.hole 4 .noNot))))))
      , .ex (.ex (.ex (.not (.ex (.ex (.hole 4 .any))))))
      , .ex (.ex (.ex (.ex (.hole 6 .any))))
      , .ex (.ex (.ex (.and (.hole 3 .noTaut) (.hole 3 .noTaut))))
      , .ex (.ex (.and (.hole 3 .noTaut) (.hole 4 .noTaut)))
      , .ex (.and (.hole 3 .noTaut) (.hole 5 .noTaut))
      , .ex (.and (.hole 4 .noTaut) (.hole 4 .noTaut))
      , .and (.hole 3 .noTaut) (.hole 6 .noTaut)
      , .and (.hole 4 .noTaut) (.hole 5 .noTaut)
      ]
    holdouts := s10_holdouts }

theorem s10_step1 : (SearchState.init (.hole 10 .any)).steps ds10 .both 7 14 = s10_q1 := by
  decide +kernel

theorem s10_step2 : s10_q1.steps ds10 .both 7 14 = s10_q2 := by
  decide +kernel

theorem s10_step3 : s10_q2.steps ds10 .both 7 14 = ⟨[], s10_holdouts⟩ := by
  decide +kernel

theorem s10_dfs_wf : SearchState.WF 7 7 (.hole 10 .any) ⟨[], s10_holdouts⟩ := by
  have h1 := SearchState.steps_WF (ds := ds10) (Nat.le_refl 7) (Nat.le_refl 7) 14
    (SearchState.init_WF 7 7 (.hole 10 .any))
  rw [s10_step1] at h1
  have h2 := SearchState.steps_WF (ds := ds10) (Nat.le_refl 7) (Nat.le_refl 7) 14 h1
  rw [s10_step2] at h2
  have h3 := SearchState.steps_WF (ds := ds10) (Nat.le_refl 7) (Nat.le_refl 7) 14 h2
  rw [s10_step3] at h3
  exact h3

end RayoFOA.DFSBench
