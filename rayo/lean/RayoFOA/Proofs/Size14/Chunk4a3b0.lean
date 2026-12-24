import RayoFOA.Proofs.Size14.Split
import RayoFOA.Proofs.Size14.Chunk4a3

/-!
# Size 14 Chunk4a3b0: `not(ex(ex(eq)))` at `sa = 3`, `tag = 2`, bucket `0/2` (`decide +kernel`, 2 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_3_tag2_k0_list : List (Formula 0) :=
  [ (.not (.ex (.ex (.eq (.add (.var 0) (.var 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))
  , (.not (.ex (.ex (.eq (.add (.var 1) (.var 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))
  ]

theorem s14_notExExEq_3_tag2_k0_eq :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 10 3 2 0 2)))) = s14_notExExEq_3_tag2_k0_list := by
  decide +kernel

end RayoFOA
