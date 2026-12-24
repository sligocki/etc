import RayoFOA.Proofs.Size14.Chunk7cDefs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_c7c_5_1a_list : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 1) (.mul (.var 2) (.var 2)))))) ]

theorem s14_c7c_5_1a_eq :
    holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 5 1 1 2 ++ s14EqsAtByTagMod 2 10 5 2 1 2)))) = s14_c7c_5_1a_list := by
  decide +kernel

end RayoFOA
