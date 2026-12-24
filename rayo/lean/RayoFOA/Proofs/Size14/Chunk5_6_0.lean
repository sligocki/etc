import RayoFOA.Proofs.Size14.Chunk5Defs
import RayoFOA.Proofs.Size14.Split

namespace RayoFOA
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_c5_6_tag0 :
    holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTag 1 12 6 0)) = [] := by
  decide +kernel

def s14_c5_6_0_list : List (Formula 0) :=
  [ RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))) (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))
  ]

theorem s14_c5_6_0_eq :
    holdoutsPipelineSafe ds14_c5_36 .both 67 (s14WrapEx (s14EqsAtByTagMod 1 12 6 1 0 3 ++ s14EqsAtByTagMod 1 12 6 2 0 3 ++ s14EqsAtByTagMod 1 12 6 3 0 3)) = s14_c5_6_0_list := by
  decide +kernel

end RayoFOA
