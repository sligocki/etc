import RayoFOA.Proofs.Size14.Chunk4a3

/-!
# Size 14 Chunk 4a4: `not(ex(ex(eq)))` at `sa = 5`, `tag ∈ {0,1,2}` (`decide +kernel`, 4 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_notExExEq_5_tag0 :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 5 0)))) = [] := by
  decide +kernel

theorem s14_notExExEq_5_tag1 :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 5 1)))) = [] := by
  decide +kernel

def s14_notExExEq_5_tag2_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.succ (.succ (.mul (.var 0) (.var 0)))) (.add (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.succ (.succ (.mul (.var 1) (.var 1)))) (.add (.var 2) (.mul (.var 0) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.add (.var 0) (.var 0))) (.add (.var 1) (.mul (.var 2) (.var 2))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.mul (.var 2) (.var 2))) (.add (.var 1) (.add (.var 1) (.var 1))))))
  ]

theorem s14_notExExEq_5_tag2_eq :
    holdoutsPipelineSafe ds14_notExExEq_35 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 5 2)))) = s14_notExExEq_5_tag2_list := by
  decide +kernel

end RayoFOA
