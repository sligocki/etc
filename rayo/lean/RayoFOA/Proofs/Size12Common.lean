import RayoFOA.Deciders.All12

/-!
# Shared Sub-Slicing Helpers for `Size12Chunk*`
-/

namespace RayoFOA

def s12EqsAt (d s' sa : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedTerms d sa).flatMap fun a =>
    (enumPrunedTerms d sb).flatMap fun b =>
      if sa < sb || a.cmp b == .lt then [.eq a b] else []

def s12AndsAt (d s' sa : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedFormulas d sa).flatMap fun a =>
    if a.isTautZero then []
    else
      (enumPrunedFormulas d sb).flatMap fun b =>
        if b.isTautZero then []
        else if sa < sb || a.cmp b == .lt then [.and a b] else []

def s12WrapNot {d : Nat} (l : List (Formula d)) : List (Formula d) :=
  l.flatMap fun f => if f.isNot then [] else [.not f]

def s12WrapEx {d : Nat} (l : List (Formula (d + 1))) : List (Formula d) :=
  l.flatMap fun f => if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []

end RayoFOA
