import RayoFOA.Proofs.Size14.Common

/-!
# Size 14 Chunk 1a: `eq` and `not(eq)` (0 holdouts, 0 `sorry`)
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem s14_eqs_1 : holdoutsPipelineSafe ds14_qf .both 67 (s14EqsAt 0 13 1) = [] := by decide +kernel
theorem s14_eqs_2 : holdoutsPipelineSafe ds14_qf .both 67 (s14EqsAt 0 13 2) = [] := by decide +kernel
theorem s14_eqs_3 : holdoutsPipelineSafe ds14_qf .both 67 (s14EqsAt 0 13 3) = [] := by decide +kernel
theorem s14_eqs_4 : holdoutsPipelineSafe ds14_qf .both 67 (s14EqsAt 0 13 4) = [] := by decide +kernel
theorem s14_eqs_5 : holdoutsPipelineSafe ds14_qf .both 67 (s14EqsAt 0 13 5) = [] := by decide +kernel
theorem s14_eqs_6 : holdoutsPipelineSafe ds14_qf .both 67 (s14EqsAt 0 13 6) = [] := by decide +kernel

theorem s14_notEqs_1 : holdoutsPipelineSafe ds14_qf .both 67 (s14WrapNot (s14EqsAt 0 12 1)) = [] := by decide +kernel
theorem s14_notEqs_2 : holdoutsPipelineSafe ds14_qf .both 67 (s14WrapNot (s14EqsAt 0 12 2)) = [] := by decide +kernel
theorem s14_notEqs_3 : holdoutsPipelineSafe ds14_qf .both 67 (s14WrapNot (s14EqsAt 0 12 3)) = [] := by decide +kernel
theorem s14_notEqs_4 : holdoutsPipelineSafe ds14_qf .both 67 (s14WrapNot (s14EqsAt 0 12 4)) = [] := by decide +kernel
theorem s14_notEqs_5 : holdoutsPipelineSafe ds14_qf .both 67 (s14WrapNot (s14EqsAt 0 12 5)) = [] := by decide +kernel
theorem s14_notEqs_6 : holdoutsPipelineSafe ds14_qf .both 67 (s14WrapNot (s14EqsAt 0 12 6)) = [] := by decide +kernel

end RayoFOA
