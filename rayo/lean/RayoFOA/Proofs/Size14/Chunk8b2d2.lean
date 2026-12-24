import RayoFOA.Proofs.Size14.Chunk8b2a

/-!
# Size 14 Chunk 8b2d2: `ex(ex(not(ex(eq))))` at `sa = 3..4` (`decide +kernel`, 4 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExNotExEq_3_list : List (Formula 0) :=
  [ .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 1) (.var 2)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 3) (.add (.var 1) (.var 2)))))))
  , .ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 3) (.mul (.var 1) (.var 2)))))))
  ]

theorem s14_exExNotExEq_3_eq :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAt 3 8 3))))) = s14_exExNotExEq_3_list := by
  decide +kernel

theorem s14_exExNotExEq_4 :
    holdoutsPipelineSafe ds14_exExNot .both 67
      (s14WrapEx (s14WrapEx (s14WrapNot (s14WrapEx (s14EqsAt 3 8 4))))) = [] := by
  decide +kernel

end RayoFOA
