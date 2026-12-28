import RayoFOA.Deciders.Full

/-!
# Small Values of `Rayo_FOA(n)` and `Mayo_FOA(n)` (`n = 3..8`)

Proves `IsRayoFOA n (n - 3) ∧ IsMayoFOA n (n - 3)` for `n = 3, 4, 5, 6, 7, 8`
using `DFSEnum` (`SearchState.steps`) and the unified hierarchy-dispatched
full decider pipeline `dsFull` (0 holdouts, 0 `sorry`, 100% `decide +kernel`).
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Single-call DFS proof helper when `Rayo_FOA(n) = Mayo_FOA(n) = k` with 0 holdouts. -/
theorem rayoAndMayoFOA_of_dfs_zero (n k e : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : UniqueSol champ k)
    (h_prevR : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ k)
    (h_prevM : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ k)
    (h_done : (SearchState.init (.hole n .any)).steps (dsFull k) .both k e = ⟨[], []⟩) :
    IsRayoFOA n k ∧ IsMayoFOA n k :=
  isRayoAndMayoFOA_of_dfs n k k champ champ h_size h_champ h_size h_champ.toMinSol
    h_prevR h_prevM
    (boundedRM_of_dfs_root (dsFull k) k k k e (Nat.le_refl _) (Nat.le_refl _)
      (.hole n .any) [] h_done (fun _ h => by cases h))

private theorem dfs_3_done :
    (SearchState.init (.hole 3 .any)).steps (dsFull 0) .both 0 4 = ⟨[], []⟩ := by decide +kernel

theorem rayoAndMayoFOA_3 : IsRayoFOA 3 0 ∧ IsMayoFOA 3 0 :=
  rayoAndMayoFOA_of_dfs_zero 3 0 4 (numeralFormula 0) (numeralFormula_size 0)
    (numeralFormula_uniqueSol 0)
    (fun s hs φ hsz _ _ => by have := φ.size_ge_three; omega)
    (fun s hs φ hsz _ _ => by have := φ.size_ge_three; omega)
    dfs_3_done

theorem rayoFOA_3 : IsRayoFOA 3 0 := rayoAndMayoFOA_3.1
theorem mayoFOA_3 : IsMayoFOA 3 0 := rayoAndMayoFOA_3.2

private theorem dfs_4_done :
    (SearchState.init (.hole 4 .any)).steps (dsFull 1) .both 1 6 = ⟨[], []⟩ := by decide +kernel

theorem rayoAndMayoFOA_4 : IsRayoFOA 4 1 ∧ IsMayoFOA 4 1 :=
  rayoAndMayoFOA_of_dfs_zero 4 1 6 (numeralFormula 1) (numeralFormula_size 1)
    (numeralFormula_uniqueSol 1)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
      | _ + 4 => omega)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
      | _ + 4 => omega)
    dfs_4_done

theorem rayoFOA_4 : IsRayoFOA 4 1 := rayoAndMayoFOA_4.1
theorem mayoFOA_4 : IsMayoFOA 4 1 := rayoAndMayoFOA_4.2

private theorem dfs_5_done :
    (SearchState.init (.hole 5 .any)).steps (dsFull 2) .both 2 7 = ⟨[], []⟩ := by decide +kernel

theorem rayoAndMayoFOA_5 : IsRayoFOA 5 2 ∧ IsMayoFOA 5 2 :=
  rayoAndMayoFOA_of_dfs_zero 5 2 7 (numeralFormula 2) (numeralFormula_size 2)
    (numeralFormula_uniqueSol 2)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
      | _ + 5 => omega)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
      | _ + 5 => omega)
    dfs_5_done

theorem rayoFOA_5 : IsRayoFOA 5 2 := rayoAndMayoFOA_5.1
theorem mayoFOA_5 : IsMayoFOA 5 2 := rayoAndMayoFOA_5.2

private theorem dfs_6_done :
    (SearchState.init (.hole 6 .any)).steps (dsFull 3) .both 3 9 = ⟨[], []⟩ := by decide +kernel

theorem rayoAndMayoFOA_6 : IsRayoFOA 6 3 ∧ IsMayoFOA 6 3 :=
  rayoAndMayoFOA_of_dfs_zero 6 3 9 (numeralFormula 3) (numeralFormula_size 3)
    (numeralFormula_uniqueSol 3)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
      | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
      | _ + 6 => omega)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
      | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
      | _ + 6 => omega)
    dfs_6_done

theorem rayoFOA_6 : IsRayoFOA 6 3 := rayoAndMayoFOA_6.1
theorem mayoFOA_6 : IsMayoFOA 6 3 := rayoAndMayoFOA_6.2

private theorem dfs_7_done :
    (SearchState.init (.hole 7 .any)).steps (dsFull 4) .both 4 11 = ⟨[], []⟩ := by decide +kernel

theorem rayoAndMayoFOA_7 : IsRayoFOA 7 4 ∧ IsMayoFOA 7 4 :=
  rayoAndMayoFOA_of_dfs_zero 7 4 11 (numeralFormula 4) (numeralFormula_size 4)
    (numeralFormula_uniqueSol 4)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
      | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
      | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
      | _ + 7 => omega)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
      | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
      | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
      | _ + 7 => omega)
    dfs_7_done

theorem rayoFOA_7 : IsRayoFOA 7 4 := rayoAndMayoFOA_7.1
theorem mayoFOA_7 : IsMayoFOA 7 4 := rayoAndMayoFOA_7.2

private theorem dfs_8_done :
    (SearchState.init (.hole 8 .any)).steps (dsFull 5) .both 5 12 = ⟨[], []⟩ := by decide +kernel

theorem rayoAndMayoFOA_8 : IsRayoFOA 8 5 ∧ IsMayoFOA 8 5 :=
  rayoAndMayoFOA_of_dfs_zero 8 5 12 (numeralFormula 5) (numeralFormula_size 5)
    (numeralFormula_uniqueSol 5)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (rayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (rayoFOA_4.2 φ hsz m hm) (by omega)
      | 5 => exact Nat.le_trans (rayoFOA_5.2 φ hsz m hm) (by omega)
      | 6 => exact Nat.le_trans (rayoFOA_6.2 φ hsz m hm) (by omega)
      | 7 => exact Nat.le_trans (rayoFOA_7.2 φ hsz m hm) (by omega)
      | _ + 8 => omega)
    (fun s hs φ hsz m hm => by
      have := φ.size_ge_three
      match s with
      | 0 | 1 | 2 => omega
      | 3 => exact Nat.le_trans (mayoFOA_3.2 φ hsz m hm) (by omega)
      | 4 => exact Nat.le_trans (mayoFOA_4.2 φ hsz m hm) (by omega)
      | 5 => exact Nat.le_trans (mayoFOA_5.2 φ hsz m hm) (by omega)
      | 6 => exact Nat.le_trans (mayoFOA_6.2 φ hsz m hm) (by omega)
      | 7 => exact Nat.le_trans (mayoFOA_7.2 φ hsz m hm) (by omega)
      | _ + 8 => omega)
    dfs_8_done

theorem rayoFOA_8 : IsRayoFOA 8 5 := rayoAndMayoFOA_8.1
theorem mayoFOA_8 : IsMayoFOA 8 5 := rayoAndMayoFOA_8.2

end RayoFOA
