import RayoFOA.Proofs.Size14.Chunk4a2b

/-!
# Size 14 Chunk 4a2c: `not(ex(ex(eq)))` at `sa = 4`, `tag = 3` (`decide +kernel`, 10 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_notExExEq_4_tag3_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 0) (.succ (.add (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.add (.var 0) (.var 2)))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.mul (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.succ (.var 1)) (.add (.var 0) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.succ (.var 0))) (.mul (.var 2) (.succ (.succ (.succ (.var 1))))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.succ (.var 0))) (.mul (.var 2) (.succ (.mul (.var 1) (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.var 1) (.mul (.var 1) (.succ (.var 2)))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.succ (.var 1)) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.mul (.var 2) (.succ (.var 0))) (.mul (.succ (.var 2)) (.mul (.var 1) (.var 1))))))
  ]

theorem s14_notExExEq_4_tag3_eq :
    holdoutsPipelineSafe ds14_notExExEq_4 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsAtByTag 2 10 4 3)))) = s14_notExExEq_4_tag3_list := by
  decide +kernel

end RayoFOA
