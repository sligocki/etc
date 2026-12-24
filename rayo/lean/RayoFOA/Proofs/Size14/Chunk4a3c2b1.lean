import RayoFOA.Proofs.Size14.Chunk4aNoG3

/-!
# Size 14 Chunk 4a3c2b1: `not(ex(ex(eq)))` at `a = y2 + x`, `b = u * v` (`u ∈ {y2, y1}`, `sv = 5`)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s14EqsMulU (d : Nat) (a0 u : Term d) (sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d sv).flatMap fun v =>
    if v.isZero || v.isOne then [] else [.eq a0 (.mul u v)]

def s14EqsMulLe4a (d : Nat) (a0 : Term d) (su sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d su).flatMap fun u =>
    if u.isZero || u.isOne then []
    else
      (enumPrunedTerms d sv).flatMap fun v =>
        if v.isZero || v.isOne then []
        else if su < sv || u.cmp v != .gt then [.eq a0 (.mul u v)] else []

theorem s14_notExExEq_3_a8_mul15_v0 :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulU 2 (.add (.var 0) (.var 2)) (.var 0) 5)))) = [] := by
  decide +kernel

theorem s14_notExExEq_3_a8_mul15_v1 :
    holdoutsPipelineSafe ds14_notExExEq_noG3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulU 2 (.add (.var 0) (.var 2)) (.var 1) 5)))) = [] := by
  decide +kernel

end RayoFOA
