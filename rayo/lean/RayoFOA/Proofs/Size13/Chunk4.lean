import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 4: `ex(eq)`

- `exEqs_1` (23,810 formulas) and `exEqs_2` (8,316 formulas): 0 holdouts (`decide`).
- `exEqs_3` (20 holdouts), `exEqs_4` (15 holdouts), `exEqs_5` (18 holdouts):
  53 Diophantine/elliptic holdouts stubbed with `sorry` for incremental discharge.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s13_exEqs_1 : holdouts13 (s13WrapEx (s13EqsAt 1 11 1)) = [] := by decide +kernel
theorem s13_exEqs_2 : holdouts13 (s13WrapEx (s13EqsAt 1 11 2)) = [] := by decide +kernel

theorem s13_exEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13EqsAt 1 11 3))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_exEqs_4_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13EqsAt 1 11 4))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

theorem s13_exEqs_5_bound (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13EqsAt 1 11 5))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  sorry

end RayoFOA
