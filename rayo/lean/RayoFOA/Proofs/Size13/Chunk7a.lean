import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 7a: `ex(ex(eq))` at `sa = 1`

Split by LHS term (`0`, `y2`, `y1`, `x`) so each `decide +kernel` call handles
≤ 10k formulas without memory pressure. 0 holdouts, 0 `sorry`.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def s13EqsLhs2 (a : Term 2) : List (Formula 2) :=
  (enumPrunedTerms 2 9).flatMap fun b =>
    if 1 < 9 || a.cmp b == .lt then [.eq a b] else []

private theorem s13_exExEqs_1_zero :
    holdouts13 (s13WrapEx (s13WrapEx (s13EqsLhs2 .zero))) = [] := by decide +kernel
private theorem s13_exExEqs_1_v0 :
    holdouts13 (s13WrapEx (s13WrapEx (s13EqsLhs2 (.var 0)))) = [] := by decide +kernel
private theorem s13_exExEqs_1_v1 :
    holdouts13 (s13WrapEx (s13WrapEx (s13EqsLhs2 (.var 1)))) = [] := by decide +kernel
private theorem s13_exExEqs_1_v2 :
    holdouts13 (s13WrapEx (s13WrapEx (s13EqsLhs2 (.var 2)))) = [] := by decide +kernel

private theorem holdouts13_append (l1 l2 : List (Formula 0)) :
    holdouts13 (l1 ++ l2) = holdouts13 l1 ++ holdouts13 l2 := by
  simp [holdouts13, holdoutsPipelineSafe, List.filter_append]

private theorem s13WrapEx_append {d : Nat} (l1 l2 : List (Formula (d + 1))) :
    s13WrapEx (l1 ++ l2) = s13WrapEx l1 ++ s13WrapEx l2 := by
  simp [s13WrapEx, List.flatMap_append]

private theorem enumPrunedTerms_2_1 :
    enumPrunedTerms 2 1 = [.zero, .var 0, .var 1, .var 2] := rfl

theorem s13_exExEqs_1 : holdouts13 (s13WrapEx (s13WrapEx (s13EqsAt 2 10 1))) = [] := by
  have heq : s13EqsAt 2 10 1 =
      s13EqsLhs2 .zero ++ (s13EqsLhs2 (.var 0) ++ (s13EqsLhs2 (.var 1) ++ s13EqsLhs2 (.var 2))) := by
    simp only [s13EqsAt, enumPrunedTerms_2_1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s13EqsLhs2]
  rw [heq]
  simp only [s13WrapEx_append, holdouts13_append,
    s13_exExEqs_1_zero, s13_exExEqs_1_v0, s13_exExEqs_1_v1, s13_exExEqs_1_v2, List.append_nil]

end RayoFOA
