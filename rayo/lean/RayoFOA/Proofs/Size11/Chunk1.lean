import RayoFOA.Proofs.Size11.Common

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def size11_chunk1_holdouts : List (Formula 0) :=
  [ .not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.succ (.succ (.var 1))))))
  , .not (.ex (.eq (.mul (.var 0) (.var 1)) (.add (.var 1) (.add (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 1) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 0) (.add (.var 0) (.var 1)))))
  , .not (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 1) (.add (.var 0) (.var 0)))))
  ]

theorem size11_chunk1_eq :
    holdouts11 (listSlice (enumPrunedFormulas 0 11) 0 3800) = size11_chunk1_holdouts := by decide

end RayoFOA
