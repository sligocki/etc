import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a3c5: `not(ex(ex(eq)))` at `sa = 3`, `tag = 3`, bucket `5/6` (`decide +kernel`, 12 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_3_tag3_k5_6_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.succ (.succ (.var 1))))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.mul (.var 0) (.var 1)))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.add (.var 1) (.var 2)))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.mul (.var 1) (.var 2)))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.add (.var 1) (.mul (.var 2) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.mul (.var 2) (.add (.var 1) (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.mul (.succ (.var 1)) (.succ (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.mul (.var 2) (.succ (.var 2))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 2)) (.succ (.succ (.succ (.var 1)))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 2)) (.mul (.var 2) (.succ (.var 1))))))))
  , (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.add (.var 1) (.var 2)) (.mul (.var 2) (.var 2)))))))
  , (.not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.mul (.var 2) (.succ (.succ (.mul (.var 0) (.var 1)))))))))
  ]

theorem s14_notExExEq_3_tag3_k5_6_eq :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 3 5 6)))) = s14_notExExEq_3_tag3_k5_6_list := by
  decide +kernel

end RayoFOA
