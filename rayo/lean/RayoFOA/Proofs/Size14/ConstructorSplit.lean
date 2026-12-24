import RayoFOA.Proofs.Size14.Common

/-!
# Constructor-Based Splitting Helpers for Size 14

Avoids enumerating huge `enumPrunedTerms d sb` lists (such as `d = 2, sb = 10` with
30,620 terms, or `d = 1, sb = 11` with 20,138 terms) inside a single `decide +kernel`
invocation by splitting `b` by its outer constructor (`succ`, `add (su, sv)`, `mul (su, sv)`).
-/

namespace RayoFOA

def s14EqsSucc (d : Nat) (a0 : Term d) (st : Nat) : List (Formula d) :=
  (enumPrunedTerms d st).map fun t => .eq a0 (.succ t)

def s14EqsAddLe (d : Nat) (a0 : Term d) (su sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d su).flatMap fun u =>
    if u.isZero || u.isSucc then []
    else
      (enumPrunedTerms d sv).flatMap fun v =>
        if v.isZero || v.isSucc then []
        else if su < sv || u.cmp v != .gt then [.eq a0 (.add u v)] else []

def s14EqsMulLe (d : Nat) (a0 : Term d) (su sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d su).flatMap fun u =>
    if u.isZero || u.isOne then []
    else
      (enumPrunedTerms d sv).flatMap fun v =>
        if v.isZero || v.isOne then []
        else if su < sv || u.cmp v != .gt then [.eq a0 (.mul u v)] else []

def s14EqsSuccSucc (d : Nat) (a0 : Term d) (st : Nat) : List (Formula d) :=
  (enumPrunedTerms d st).map fun t => .eq a0 (.succ (.succ t))

def s14EqsSuccAddLe (d : Nat) (a0 : Term d) (su sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d su).flatMap fun u =>
    if u.isZero || u.isSucc then []
    else
      (enumPrunedTerms d sv).flatMap fun v =>
        if v.isZero || v.isSucc then []
        else if su < sv || u.cmp v != .gt then [.eq a0 (.succ (.add u v))] else []

def s14EqsSuccMulLe (d : Nat) (a0 : Term d) (su sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d su).flatMap fun u =>
    if u.isZero || u.isOne then []
    else
      (enumPrunedTerms d sv).flatMap fun v =>
        if v.isZero || v.isOne then []
        else if su < sv || u.cmp v != .gt then [.eq a0 (.succ (.mul u v))] else []

end RayoFOA
