import RayoFOA.Proofs.Size11.Common

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def size11_chunk4_holdouts : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.var 2)))))))
  ]

theorem size11_chunk4_eq :
    holdouts11 (listSlice (enumPrunedFormulas 0 11) 11400 3800) = size11_chunk4_holdouts := by decide

end RayoFOA
