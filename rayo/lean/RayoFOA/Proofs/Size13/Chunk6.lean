import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 6: `ex(not(...))`

- `exNot_eq` (15,738 formulas across `sa = 1..5`): 0 holdouts (`decide`).
- `exNot_ex` (51 holdouts) and `exNot_and` (3 holdouts): stubbed with `sorry`
  for incremental discharge.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_exNot_eq_1 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 1))) = [] := by decide +kernel
theorem s13_exNot_eq_2 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 2))) = [] := by decide +kernel
theorem s13_exNot_eq_3 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 3))) = [] := by decide +kernel
theorem s13_exNot_eq_4 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 4))) = [] := by decide +kernel
theorem s13_exNot_eq_5 : holdouts13 (s13WrapEx (s13WrapNot (s13EqsAt 1 10 5))) = [] := by decide +kernel

theorem s13_exNot_ex_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapNot (s13WrapEx (enumPrunedFormulas 2 10))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_exNot_and_bound (sa : Nat) (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13WrapNot (s13AndsAt 1 10 sa)))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

end RayoFOA
