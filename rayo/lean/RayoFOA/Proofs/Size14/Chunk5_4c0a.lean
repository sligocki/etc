import RayoFOA.Proofs.Size14.Chunk5Defs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14_c5_4_t3_0a_list : List (Formula 0) :=
  [ RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))) (RayoFOA.Term.mul (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))
  ]

theorem s14_c5_4_t3_0a_eq :
    holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 4 3 0 4)) = s14_c5_4_t3_0a_list := by
  decide +kernel

end RayoFOA
