import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined

/-!
# Size 10 — Constructor Sub-Slices (Zero-Holdout Slices)

Decomposes `enumPrunedFormulas 0 10` by its top-level constructors via
`enumPrunedFormulas_step`. Each sub-slice is verified by a small, independent
`rfl` so Lean's kernel frees its WHNF cache between lemmas and keeps peak RAM low.
-/

namespace RayoFOA

def eqsAt (d s' sa : Nat) : List (Formula d) :=
  (enumPrunedTerms d sa).flatMap fun a =>
    (enumPrunedTerms d (s' - sa)).flatMap fun b =>
      if sa < s' - sa || a.cmp b == .lt then [.eq a b] else []

def andsAt (d s' sa : Nat) : List (Formula d) :=
  (enumPrunedFormulas d sa).flatMap fun a =>
    if a.isTautZero then []
    else (enumPrunedFormulas d (s' - sa)).flatMap fun b =>
      if b.isTautZero then []
      else if sa < s' - sa || a.cmp b == .lt then [.and a b] else []

def wrapNot (l : List (Formula 0)) : List (Formula 0) :=
  l.flatMap fun f => if f.isNot then [] else [.not f]

def wrapEx (l : List (Formula 1)) : List (Formula 0) :=
  l.flatMap fun f => if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []

def holdouts10 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsOf 7 (l.filter Formula.usesFreeVar)

set_option maxRecDepth 65536 in
theorem s10_eqs_1 : holdouts10 (eqsAt 0 9 1) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_eqs_2 : holdouts10 (eqsAt 0 9 2) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_eqs_3 : holdouts10 (eqsAt 0 9 3) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_eqs_4 : holdouts10 (eqsAt 0 9 4) = [] := rfl

set_option maxRecDepth 65536 in
theorem s10_notEqs_1 : holdouts10 (wrapNot (eqsAt 0 8 1)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_notEqs_2 : holdouts10 (wrapNot (eqsAt 0 8 2)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_notEqs_3 : holdouts10 (wrapNot (eqsAt 0 8 3)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_notEqs_4 : holdouts10 (wrapNot (eqsAt 0 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
theorem s10_notAnds_3 : holdouts10 (wrapNot (andsAt 0 8 3)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_notAnds_4 : holdouts10 (wrapNot (andsAt 0 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
theorem s10_exEqs_1 : holdouts10 (wrapEx (eqsAt 1 8 1)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_exEqs_2 : holdouts10 (wrapEx (eqsAt 1 8 2)) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_exEqs_4 : holdouts10 (wrapEx (eqsAt 1 8 4)) = [] := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
theorem s10_exExs : holdouts10 (wrapEx ((enumPrunedFormulas 2 8).flatMap fun f =>
    if Formula.usesVarAt 0 f && !Formula.isSplittableAnd f then [.ex f] else [])) = [] := rfl

set_option maxRecDepth 65536 in
theorem s10_ands_3 : holdouts10 (andsAt 0 9 3) = [] := rfl
set_option maxRecDepth 65536 in
theorem s10_ands_4 : holdouts10 (andsAt 0 9 4) = [] := rfl

end RayoFOA
