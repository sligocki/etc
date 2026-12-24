import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a4b2: `not(ex(ex(eq)))` at `sa = 5`, `tag = 3`, bucket `2/4` (`decide +kernel`, 3 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_5_tag3_k2_4_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.succ (.mul (.var 2) (.succ (.var 0)))) (.mul (.var 1) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.add (.var 1) (.var 2))) (.mul (.succ (.var 0)) (.succ (.var 0)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.add (.var 1) (.var 2))) (.mul (.succ (.var 1)) (.succ (.var 1)))))))
  ]

theorem s14_notExExEq_5_tag3_k2_4_eq :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 5 3 2 4)))) = s14_notExExEq_5_tag3_k2_4_list := by
  decide +kernel

end RayoFOA
