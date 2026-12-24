import RayoFOA.Proofs.Size14.Chunk7cDefs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_c7c_4_1_list : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.succ (.mul (.var 0) (.var 2))) (.succ (.mul (.var 1) (.add (.var 2) (.var 2)))))))
  , .ex (.not (.ex (.eq (.succ (.mul (.var 0) (.var 2))) (.succ (.mul (.var 2) (.add (.var 1) (.var 1)))))))
  ]

theorem s14_c7c_4_1_eq :
    holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 4 1 1 2 ++ s14EqsAtByTagMod 2 10 4 2 1 2 ++ s14EqsAtByTagMod 2 10 4 3 1 2)))) = s14_c7c_4_1_list := by
  decide +kernel

end RayoFOA
