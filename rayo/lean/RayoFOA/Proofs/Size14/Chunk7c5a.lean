import RayoFOA.Proofs.Size14.Chunk7cDefs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c7c_5_tag0 :
    holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAtByTag 2 10 5 0)))) = [] := by
  decide +kernel

def s14_c7c_5_0_list : List (Formula 0) :=
  [ .ex (.not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 2))) (.mul (.var 1) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 2))) (.mul (.var 1) (.mul (.var 2) (.var 2))))))
  , .ex (.not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 2))) (.mul (.var 2) (.mul (.var 1) (.var 1))))))
  , .ex (.not (.ex (.eq (.mul (.var 1) (.add (.var 0) (.var 2))) (.mul (.var 2) (.mul (.var 1) (.var 2))))))
  , .ex (.not (.ex (.eq (.mul (.var 1) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.add (.var 0) (.var 1))))))
  , .ex (.not (.ex (.eq (.mul (.var 1) (.mul (.var 2) (.var 2))) (.mul (.var 2) (.add (.var 0) (.var 1))))))
  , .ex (.not (.ex (.eq (.mul (.var 2) (.add (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 1) (.var 1))))))
  , .ex (.not (.ex (.eq (.mul (.var 2) (.add (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 1) (.var 2))))))
  ]

theorem s14_c7c_5_0_eq :
    holdoutsPipelineSafe ds14_c7c_35 .both 67
      (s14WrapEx (s14WrapNot (s14WrapEx (
        s14EqsAtByTagMod 2 10 5 1 0 2 ++ s14EqsAtByTagMod 2 10 5 2 0 2 ++ s14EqsAtByTagMod 2 10 5 3 0 2)))) = s14_c7c_5_0_list := by
  decide +kernel

end RayoFOA
