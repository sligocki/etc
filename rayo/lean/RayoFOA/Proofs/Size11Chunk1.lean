import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size10Chunk1

/-!
# Size 11 — Constructor Sub-Slices (Zero-Holdout Slices)

Decomposes `enumPrunedFormulas 0 11` symbolically via `enumPrunedFormulas_step`.
All zero-holdout sub-slices are verified here by small, independent `rfl` lemmas.
-/

namespace RayoFOA

def wrapNotGen {d : Nat} (l : List (Formula d)) : List (Formula d) :=
  l.flatMap fun f => if f.isNot then [] else [.not f]

def wrapExGen {d : Nat} (l : List (Formula (d + 1))) : List (Formula d) :=
  l.flatMap fun f => if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []

def holdouts11 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsOf 9 (l.filter Formula.usesFreeVar)

-- Top-level `eq` (s' = 10, sa = 1..5)
set_option maxRecDepth 65536 in
theorem s11_eqs_1 : holdouts11 (eqsAt 0 10 1) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_eqs_2 : holdouts11 (eqsAt 0 10 2) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_eqs_3 : holdouts11 (eqsAt 0 10 3) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_eqs_4 : holdouts11 (eqsAt 0 10 4) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_eqs_5 : holdouts11 (eqsAt 0 10 5) = [] := rfl

-- Top-level `not` -> `eq` (s' = 9, sa = 1..4)
set_option maxRecDepth 65536 in
theorem s11_notEqs_1 : holdouts11 (wrapNotGen (eqsAt 0 9 1)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_notEqs_2 : holdouts11 (wrapNotGen (eqsAt 0 9 2)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_notEqs_3 : holdouts11 (wrapNotGen (eqsAt 0 9 3)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_notEqs_4 : holdouts11 (wrapNotGen (eqsAt 0 9 4)) = [] := rfl

-- Top-level `not` -> `ex` -> `eq` zero-holdout sa = 1, 2, 4
set_option maxRecDepth 65536 in
theorem s11_notExEqs_1 : holdouts11 (wrapNotGen (wrapExGen (eqsAt 1 8 1))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_notExEqs_2 : holdouts11 (wrapNotGen (wrapExGen (eqsAt 1 8 2))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_notExEqs_4 : holdouts11 (wrapNotGen (wrapExGen (eqsAt 1 8 4))) = [] := rfl

-- Top-level `not` -> `and` (s' = 9, sa = 3..4)
set_option maxRecDepth 65536 in
theorem s11_notAnds_3 : holdouts11 (wrapNotGen (andsAt 0 9 3)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_notAnds_4 : holdouts11 (wrapNotGen (andsAt 0 9 4)) = [] := rfl

-- Top-level `ex` -> `eq` (s' = 9, sa = 1, 2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem s11_exEqs_1 : holdouts11 (wrapExGen (eqsAt 1 9 1)) = [] := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
theorem s11_exEqs_2 : holdouts11 (wrapExGen (eqsAt 1 9 2)) = [] := rfl

-- Top-level `ex` -> `not` -> `eq` (s' = 8, sa = 1..4)
set_option maxRecDepth 65536 in
theorem s11_exNotEqs_1 : holdouts11 (wrapExGen (wrapNotGen (eqsAt 1 8 1))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_exNotEqs_2 : holdouts11 (wrapExGen (wrapNotGen (eqsAt 1 8 2))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_exNotEqs_3 : holdouts11 (wrapExGen (wrapNotGen (eqsAt 1 8 3))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_exNotEqs_4 : holdouts11 (wrapExGen (wrapNotGen (eqsAt 1 8 4))) = [] := rfl

-- Top-level `ex` -> `not` -> `and` (sa = 3)
set_option maxRecDepth 65536 in
theorem s11_exNotAnds_3 : holdouts11 (wrapExGen (wrapNotGen (andsAt 1 8 3))) = [] := rfl

-- Top-level `ex` -> `ex` -> `eq` (sa = 2, 3, 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem s11_exExEqs_2 : holdouts11 (wrapExGen (wrapExGen (eqsAt 2 8 2))) = [] := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem s11_exExEqs_3 : holdouts11 (wrapExGen (wrapExGen (eqsAt 2 8 3))) = [] := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem s11_exExEqs_4 : holdouts11 (wrapExGen (wrapExGen (eqsAt 2 8 4))) = [] := rfl

-- Top-level `ex` -> `ex` -> `not`, `ex`, `and`
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem s11_exExNots : holdouts11 (wrapExGen (wrapExGen (wrapNotGen (enumPrunedFormulas 2 8)))) = [] := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem s11_exExExs : holdouts11 (wrapExGen (wrapExGen (wrapExGen (enumPrunedFormulas 3 8)))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_exExAnds_3 : holdouts11 (wrapExGen (wrapExGen (andsAt 2 8 3))) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_exExAnds_4 : holdouts11 (wrapExGen (wrapExGen (andsAt 2 8 4))) = [] := rfl

-- Top-level `ex` -> `and` (sa = 3)
set_option maxRecDepth 65536 in
theorem s11_exAnds_3 : holdouts11 (wrapExGen (andsAt 1 9 3)) = [] := rfl

-- Top-level `and` (sa = 3, 5)
set_option maxRecDepth 65536 in
theorem s11_ands_3 : holdouts11 (andsAt 0 10 3) = [] := rfl
set_option maxRecDepth 65536 in
theorem s11_ands_5 : holdouts11 (andsAt 0 10 5) = [] := rfl

end RayoFOA
