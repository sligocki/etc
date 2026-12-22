import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 3: `not(ex(not(...)))` and `not(ex(ex(...)))`

- `notExNot_eq` (4,651 formulas): 0 holdouts (`decide`).
- `notExEx_ex` (7,014 formulas): 0 holdouts (`decide`).
- Remaining sub-slices stubbed with `sorry` for incremental discharge:
  - `notExNot_ex` (29 holdouts), `notExNot_and` (6 holdouts)
  - `notExEx_eq` (22 holdouts), `notExEx_not` (28 holdouts), `notExEx_and` (15 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_notExNot_eq :
    holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 1 9 1)))) = [] := by decide +kernel
theorem s13_notExNot_eq_2 :
    holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 1 9 2)))) = [] := by decide +kernel
theorem s13_notExNot_eq_3 :
    holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 1 9 3)))) = [] := by decide +kernel
theorem s13_notExNot_eq_4 :
    holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13EqsAt 1 9 4)))) = [] := by decide +kernel

theorem s13_notExNot_ex_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13WrapEx (enumPrunedFormulas 2 9)))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExNot_and_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 1 9 3))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExNot_and_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13WrapNot (s13AndsAt 1 9 4))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExEx_eq_bound (sa : Nat) (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13WrapEx (s13EqsAt 2 9 sa))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExEx_not_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapNot (enumPrunedFormulas 2 9)))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExEx_and_bound (sa : Nat) (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapNot (s13WrapEx (s13WrapEx (s13AndsAt 2 9 sa))))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_notExEx_ex :
    holdouts13 (s13WrapNot (s13WrapEx (s13WrapEx (s13WrapEx (enumPrunedFormulas 3 9))))) = [] := by
  decide +kernel

end RayoFOA
