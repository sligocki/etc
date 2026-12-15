import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 10 — Chunk 4 (`∃¬` and `∃∧` sub-slices)

Zero holdouts remaining after the upgraded deciders!
-/

namespace RayoFOA

set_option maxRecDepth 65536 in
theorem size10_chunk4_eq_not :
    holdouts10 (wrapEx ((enumPrunedFormulas 1 8).flatMap fun f =>
      if Formula.isNot f then [] else [.not f])) = [] := rfl

set_option maxRecDepth 65536 in
theorem size10_chunk4_eq_and3 :
    holdouts10 (wrapEx (andsAt 1 8 3)) = [] := rfl

set_option maxRecDepth 65536 in
theorem size10_chunk4_eq_and4 :
    holdouts10 (wrapEx (andsAt 1 8 4)) = [] := rfl

end RayoFOA
