import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a3b1a: `not(ex(ex(eq)))` at `sa = 3`, `tag = 2`, bucket `1/4` (`decide +kernel`, 6 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_3_tag2_k1_4_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.add (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.mul (.var 1) (.var 1))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 2) (.succ (.succ (.var 1)))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 2) (.add (.var 1) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.add (.var 2) (.mul (.var 1) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.add (.var 2) (.var 2)) (.mul (.var 1) (.var 2)))))))
  ]

theorem s14_notExExEq_3_tag2_k1_4_eq :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 2 1 4)))) = s14_notExExEq_3_tag2_k1_4_list := by
  decide +kernel

end RayoFOA
