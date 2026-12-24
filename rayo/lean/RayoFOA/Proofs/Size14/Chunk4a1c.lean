import RayoFOA.Proofs.Size14.Chunk4a1b

/-!
# Size 14 Chunk 4a1c: `not(ex(ex(eq)))` at `sa = 1`, `a = x`, `tag ∈ {0,1,2}` (`decide +kernel`, 1 holdout)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_1_v2_tag0 :
    holdoutsPipelineSafe ds14_notExExEq_1fast .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 1 (.var 2) 0)))) = [] := by
  decide +kernel

theorem s14_notExExEq_1_v2_tag1 :
    holdoutsPipelineSafe ds14_notExExEq_1fast .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 1 (.var 2) 1)))) = [] := by
  decide +kernel

def s14_notExExEq_1_v2_tag2_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.var 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.add (.var 1) (.var 1)))))))
  ]

theorem s14_notExExEq_1_v2_tag2_eq :
    holdoutsPipelineSafe ds14_notExExEq_1fast .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtFixedA 2 10 1 (.var 2) 2)))) = s14_notExExEq_1_v2_tag2_list := by
  decide +kernel

end RayoFOA
