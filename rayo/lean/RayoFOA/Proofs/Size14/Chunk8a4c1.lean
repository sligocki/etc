import RayoFOA.Proofs.Size14.Chunk8aDefs
import RayoFOA.Proofs.Size14.Split

/-!
# Size 14 Chunk 8a4c1: `ex(ex(eq))` at `sa = 4`, `tag = 3`, `k = 1 mod 2` (`decide +kernel`, 19 holdouts)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_exExEq_4_tag3_1_list : List (Formula 0) :=
  [ .ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 2) (.succ (.succ (.var 1)))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 2) (.succ (.succ (.var 2)))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 2) (.mul (.var 1) (.succ (.succ (.var 1)))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 2) (.mul (.var 1) (.succ (.succ (.var 2)))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.succ (.succ (.var 1))) (.mul (.var 1) (.var 2)))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.succ (.succ (.var 2))) (.mul (.var 1) (.var 2)))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 2))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 2))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 1) (.mul (.var 0) (.var 2))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 2) (.mul (.var 0) (.var 1))))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))))
  , .ex (.ex (.eq (.succ (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))))
  , .ex (.ex (.eq (.succ (.mul (.var 2) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.succ (.succ (.var 0)))))))
  , .ex (.ex (.eq (.succ (.mul (.var 2) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.succ (.succ (.var 1)))))))
  , .ex (.ex (.eq (.succ (.mul (.var 2) (.var 2))) (.mul (.succ (.succ (.var 0))) (.mul (.var 0) (.var 1)))))
  , .ex (.ex (.eq (.succ (.mul (.var 2) (.var 2))) (.mul (.succ (.succ (.var 1))) (.mul (.var 0) (.var 1)))))
  ]

theorem s14_exExEq_4_tag3_1_eq :
    holdoutsPipelineSafe ds14_exExEq_4 .both 67
      (s14WrapEx (s14WrapEx (s14EqsAtByTagMod 2 11 4 3 1 2))) = s14_exExEq_4_tag3_1_list := by
  decide +kernel

end RayoFOA
