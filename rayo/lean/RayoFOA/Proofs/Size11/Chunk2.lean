import RayoFOA.Proofs.Size11.Common

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def size11_chunk2_holdouts : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.eq (.succ (.succ (.var 0))) (.add (.var 1) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.succ (.succ (.var 2))) (.add (.var 0) (.var 1))))))
  , .not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))))
  , .not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 0))))))
  , .not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.succ (.var 0)))))))
  , .not (.ex (.ex (.eq (.var 2) (.mul (.var 0) (.mul (.var 1) (.succ (.var 1)))))))
  , .not (.ex (.ex (.eq (.var 2) (.mul (.succ (.var 0)) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.var 2) (.mul (.succ (.var 1)) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.succ (.var 0)) (.add (.var 0) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.var 0) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.var 0)) (.add (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.var 0)) (.mul (.var 1) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.eq (.succ (.var 0)) (.add (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.succ (.var 1)) (.add (.var 2) (.add (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.succ (.mul (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.succ (.mul (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 1) (.succ (.var 1))))))
  ]

theorem size11_chunk2_eq :
    holdouts11 (listSlice (enumPrunedFormulas 0 11) 3800 3800) = size11_chunk2_holdouts := by decide

end RayoFOA
