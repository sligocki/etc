import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a4b1b: `not(ex(ex(eq)))` at `sa = 5`, `tag = 3`, bucket `5/8` (`decide +kernel`, 8 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_5_tag3_k5_8_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.succ (.succ (.mul (.var 0) (.var 0)))) (.mul (.var 0) (.add (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.succ (.succ (.mul (.var 0) (.var 0)))) (.mul (.var 1) (.add (.var 0) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.add (.var 0) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.add (.var 0) (.var 2))) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 0) (.add (.var 0) (.var 2))) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 2) (.add (.var 0) (.var 0))) (.mul (.var 0) (.mul (.var 1) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 2) (.add (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 0) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.add (.var 2) (.add (.var 0) (.var 0))) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))
  ]

theorem s14_notExExEq_5_tag3_k5_8_eq :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 5 8)))) = s14_notExExEq_5_tag3_k5_8_list := by
  decide +kernel

end RayoFOA
