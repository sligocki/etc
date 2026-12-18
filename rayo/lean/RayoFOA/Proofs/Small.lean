import RayoFOA.Deciders.Standard

/-!
# Small Values of `Rayo_FOA(n)` and `Mayo_FOA(n)` (`n = 3..8`)

Proves `IsRayoFOA n (n - 3) ∧ IsMayoFOA n (n - 3)` for `n = 3, 4, 5, 6, 7, 8`
in a single pass per size using the unified `Verdict` pipeline (`standardDecidersV2`).
-/

namespace RayoFOA

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem holdouts_3_empty :
    holdoutsPipelineSafe (standardDecidersV2 4 0) .both 0 (enumPrunedFormulas 0 3) = [] := by decide

theorem rayoAndMayoFOA_3 : IsRayoFOA 3 0 ∧ IsMayoFOA 3 0 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 4 0) 3 0 (numeralFormula 0)
    (numeralFormula_size 0) (numeralFormula_uniqueSol 0) ?_ ?_ ?_
  · intro s hs φ hsz _ _; have := φ.size_ge_three; omega
  · intro s hs φ hsz _ _; have := φ.size_ge_three; omega
  · intro φ hho; rw [holdouts_3_empty] at hho; cases hho

theorem rayoFOA_3 : IsRayoFOA 3 0 := rayoAndMayoFOA_3.1
theorem mayoFOA_3 : IsMayoFOA 3 0 := rayoAndMayoFOA_3.2

private theorem holdouts_4_empty :
    holdoutsPipelineSafe (standardDecidersV2 4 1) .both 1 (enumPrunedFormulas 0 4) = [] := by decide

theorem rayoAndMayoFOA_4 : IsRayoFOA 4 1 ∧ IsMayoFOA 4 1 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 4 1) 4 1 (numeralFormula 1)
    (numeralFormula_size 1) (numeralFormula_uniqueSol 1) ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | _ + 4 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | _ + 4 => omega
  · intro φ hho; rw [holdouts_4_empty] at hho; cases hho

theorem rayoFOA_4 : IsRayoFOA 4 1 := rayoAndMayoFOA_4.1
theorem mayoFOA_4 : IsMayoFOA 4 1 := rayoAndMayoFOA_4.2

private theorem holdouts_5_empty :
    holdoutsPipelineSafe (standardDecidersV2 4 2) .both 2 (enumPrunedFormulas 0 5) = [] := by decide

theorem rayoAndMayoFOA_5 : IsRayoFOA 5 2 ∧ IsMayoFOA 5 2 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 4 2) 5 2 (numeralFormula 2)
    (numeralFormula_size 2) (numeralFormula_uniqueSol 2) ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | _ + 5 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | _ + 5 => omega
  · intro φ hho; rw [holdouts_5_empty] at hho; cases hho

theorem rayoFOA_5 : IsRayoFOA 5 2 := rayoAndMayoFOA_5.1
theorem mayoFOA_5 : IsMayoFOA 5 2 := rayoAndMayoFOA_5.2

private theorem holdouts_6_empty :
    holdoutsPipelineSafe (standardDecidersV2 4 3) .both 3 (enumPrunedFormulas 0 6) = [] := by decide

theorem rayoAndMayoFOA_6 : IsRayoFOA 6 3 ∧ IsMayoFOA 6 3 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 4 3) 6 3 (numeralFormula 3)
    (numeralFormula_size 3) (numeralFormula_uniqueSol 3) ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | _ + 6 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
    | _ + 6 => omega
  · intro φ hho; rw [holdouts_6_empty] at hho; cases hho

theorem rayoFOA_6 : IsRayoFOA 6 3 := rayoAndMayoFOA_6.1
theorem mayoFOA_6 : IsMayoFOA 6 3 := rayoAndMayoFOA_6.2

private theorem holdouts_7_empty :
    holdoutsPipelineSafe (standardDecidersV2 6 4) .both 4 (enumPrunedFormulas 0 7) = [] := by decide

theorem rayoAndMayoFOA_7 : IsRayoFOA 7 4 ∧ IsMayoFOA 7 4 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 6 4) 7 4 (numeralFormula 4)
    (numeralFormula_size 4) (numeralFormula_uniqueSol 4) ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | _ + 7 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
    | _ + 7 => omega
  · intro φ hho; rw [holdouts_7_empty] at hho; cases hho

theorem rayoFOA_7 : IsRayoFOA 7 4 := rayoAndMayoFOA_7.1
theorem mayoFOA_7 : IsMayoFOA 7 4 := rayoAndMayoFOA_7.2

private theorem holdouts_8_empty :
    holdoutsPipelineSafe (standardDecidersV2 8 5) .both 5 (enumPrunedFormulas 0 8) = [] := by decide

theorem rayoAndMayoFOA_8 : IsRayoFOA 8 5 ∧ IsMayoFOA 8 5 := by
  refine isRayoAndMayoFOA_same (standardDecidersV2 8 5) 8 5 (numeralFormula 5)
    (numeralFormula_size 5) (numeralFormula_uniqueSol 5) ?_ ?_ ?_
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
    | _ + 8 => omega
  · intro s hs φ hsz m hm
    have := φ.size_ge_three
    match s with
    | 0 | 1 | 2 => omega
    | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
    | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
    | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
    | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
    | 7 => exact Nat.le_trans (mayoFOA_7.2 φ hsz m hm) (by omega)
    | _ + 8 => omega
  · intro φ hho; rw [holdouts_8_empty] at hho; cases hho

theorem rayoFOA_8 : IsRayoFOA 8 5 := rayoAndMayoFOA_8.1
theorem mayoFOA_8 : IsMayoFOA 8 5 := rayoAndMayoFOA_8.2

end RayoFOA
