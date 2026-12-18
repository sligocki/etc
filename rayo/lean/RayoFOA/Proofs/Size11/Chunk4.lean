import RayoFOA.Proofs.Size11.Common

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def size11_chunk4_holdouts : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.succ (.add (.var 1) (.var 2)))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.succ (.mul (.var 1) (.var 2)))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.mul (.var 1) (.succ (.var 2)))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.succ (.mul (.var 2) (.succ (.var 1)))))))
  , .ex (.not (.ex (.eq (.succ (.var 0)) (.mul (.succ (.var 1)) (.succ (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.succ (.succ (.var 2)))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.succ (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 1)) (.mul (.var 1) (.succ (.var 2))))))
  , .ex (.not (.ex (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.succ (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 2)) (.succ (.add (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.add (.var 0) (.var 2)) (.mul (.var 2) (.succ (.var 1))))))
  , .ex (.not (.ex (.eq (.mul (.var 0) (.var 2)) (.mul (.var 2) (.succ (.var 1))))))
  , .ex (.not (.ex (.not (.eq (.var 1) (.add (.var 2) (.add (.var 0) (.var 0)))))))
  , .ex (.not (.ex (.not (.eq (.var 1) (.add (.var 2) (.mul (.var 0) (.var 0)))))))
  , .ex (.not (.ex (.not (.eq (.var 1) (.add (.var 2) (.add (.var 0) (.var 2)))))))
  , .ex (.not (.ex (.not (.eq (.succ (.var 1)) (.mul (.var 2) (.succ (.var 0)))))))
  , .ex (.not (.ex (.not (.eq (.succ (.var 2)) (.mul (.var 1) (.succ (.var 0)))))))
  , .ex (.not (.ex (.not (.and (.eq .zero (.var 2)) (.eq (.var 0) (.var 1))))))
  , .ex (.not (.ex (.not (.and (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 2))))))
  , .ex (.not (.ex (.ex (.eq (.var 3) (.mul (.var 0) (.add (.var 1) (.var 2)))))))
  ]

theorem size11_chunk4_eq :
    holdouts11 (listSlice (enumPrunedFormulas 0 11) 11400 3800) = size11_chunk4_holdouts := by decide

end RayoFOA
