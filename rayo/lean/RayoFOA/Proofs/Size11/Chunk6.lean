import RayoFOA.Proofs.Size11.Common

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def size11_chunk6_holdouts : List (Formula 0) :=
  [ .ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.var 1) (.succ (.succ (.var 0)))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.var 1) (.mul (.var 0) (.var 0))))
  , .ex (.and (.eq (.var 1) (.succ (.var 0))) (.eq (.succ (.var 0)) (.succ (.var 1))))
  , .ex (.and (.not (.eq .zero (.var 0))) (.eq (.var 1) (.add (.var 0) (.var 1))))
  , .ex (.and (.not (.eq (.var 0) (.var 1))) (.eq (.succ (.var 0)) (.succ (.var 1))))
  , .and (.not (.eq .zero (.var 0))) (.not (.ex (.eq (.var 1) (.succ (.var 0)))))
  , .and (.not (.eq .zero (.var 0))) (.ex (.eq .zero (.add (.var 0) (.var 1))))
  , .and (.not (.eq .zero (.var 0))) (.ex (.eq (.var 0) (.add (.var 0) (.var 1))))
  ]

theorem size11_chunk6_eq :
    holdouts11 (listSlice (enumPrunedFormulas 0 11) 19000 3800) = size11_chunk6_holdouts := by decide

end RayoFOA
