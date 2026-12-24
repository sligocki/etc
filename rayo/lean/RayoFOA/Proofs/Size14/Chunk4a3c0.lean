import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk4a3c0: `not(ex(ex(eq)))` at `sa = 3`, `tag = 3`, bucket `0/6` (`decide +kernel`, 1 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_3_tag3_k0_6_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))))))
  ]

theorem s14_notExExEq_3_tag3_k0_6_eq :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 3 0 6)))) = s14_notExExEq_3_tag3_k0_6_list := by
  decide +kernel

end RayoFOA
