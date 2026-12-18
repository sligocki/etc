import RayoFOA.Proofs.Size11.Common

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem size11_chunk5_eq :
    holdouts11 (listSlice (enumPrunedFormulas 0 11) 15200 3800) = [] := by decide

end RayoFOA
