import RayoFOA.Deciders.Size13Extra

/-!
# Shared Sub-Slicing Helpers for `Size13.Chunk*`
-/

namespace RayoFOA

def ds13 : List Decider :=
  standardDecidersV5 10 18

def holdouts13 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe ds13 .both 18 l

def s13EqsAt (d s' sa : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedTerms d sa).flatMap fun a =>
    (enumPrunedTerms d sb).flatMap fun b =>
      if sa < sb || a.cmp b == .lt then [.eq a b] else []

def s13AndsAt (d s' sa : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedFormulas d sa).flatMap fun a =>
    if a.isTautZero then []
    else
      (enumPrunedFormulas d sb).flatMap fun b =>
        if b.isTautZero then []
        else if sa < sb || a.cmp b == .lt then [.and a b] else []

def s13WrapNot {d : Nat} (l : List (Formula d)) : List (Formula d) :=
  l.flatMap fun f => if f.isNot then [] else [.not f]

def s13WrapEx {d : Nat} (l : List (Formula (d + 1))) : List (Formula d) :=
  l.flatMap fun f => if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []

theorem bound13_of_unsat {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  ⟨fun m hm => absurd hm.1 (h m), fun m hm => absurd hm.1 (h m)⟩

theorem bound13_of_witness {φ : Formula 0} (c : Nat) (hc : c ≤ 18) (hsat : Sat φ c) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  ⟨fun m hm => by have := hm.2 c hsat; omega,
   fun m hm => by have := hm.2 c hsat; omega⟩

theorem bound13_of_two_witnesses {φ : Formula 0} (c1 c2 : Nat) (_hne : c1 ≠ c2)
    (hc1 : c1 ≤ 18) (h1 : Sat φ c1) (h2 : Sat φ c2) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) :=
  ⟨fun m hm => by have e1 := hm.2 c1 h1; have e2 := hm.2 c2 h2; omega,
   fun m hm => by have := hm.2 c1 h1; omega⟩

end RayoFOA
