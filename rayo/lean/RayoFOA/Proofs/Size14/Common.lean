import RayoFOA.Deciders.Size14Extra

/-!
# Shared Sub-Slicing Helpers for `Size14.Chunk*`

Mirrors `Size13.Common` with finer sub-slicing (`s14EqsAtByTag`) so that every
`decide +kernel` call operates on ≤ ~15,000 formulas with low memory overhead.
-/

namespace RayoFOA

def ds14 : List Decider :=
  ds14Fast 67

def holdouts14 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe ds14 .both 67 l

def s14EqsAt (d s' sa : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedTerms d sa).flatMap fun a =>
    (enumPrunedTerms d sb).flatMap fun b =>
      if sa < sb || a.cmp b == .lt then [.eq a b] else []

/-- Outer constructor tag of a `Term` (for splitting large `s14EqsAt` slices):
    `0` = zero/var, `1` = succ, `2` = add, `3` = mul. -/
def termTag {d : Nat} : Term d → Nat
  | .zero => 0
  | .var _ => 0
  | .succ _ => 1
  | .add _ _ => 2
  | .mul _ _ => 3

/-- Sub-slice of `s14EqsAt d s' sa` filtered by `termTag b == tag`. -/
def s14EqsAtByTag (d s' sa tag : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedTerms d sa).flatMap fun a =>
    (enumPrunedTerms d sb).flatMap fun b =>
      if termTag b == tag && (sa < sb || a.cmp b == .lt) then [.eq a b] else []

/-- Sub-slice of `s14EqsAt d s' sa` filtered by `a == a0` and `termTag b == tag`. -/
def s14EqsAtFixedA (d s' sa : Nat) (a0 : Term d) (tag : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedTerms d sb).flatMap fun b =>
    if termTag b == tag && (sa < sb || a0.cmp b == .lt) then [.eq a0 b] else []

def s14AndsAt (d s' sa : Nat) : List (Formula d) :=
  let sb := s' - sa
  (enumPrunedFormulas d sa).flatMap fun a =>
    if a.isTautZero then []
    else
      (enumPrunedFormulas d sb).flatMap fun b =>
        if b.isTautZero then []
        else if sa < sb || a.cmp b == .lt then [.and a b] else []

def s14WrapNot {d : Nat} (l : List (Formula d)) : List (Formula d) :=
  l.flatMap fun f => if f.isNot then [] else [.not f]

def s14WrapEx {d : Nat} (l : List (Formula (d + 1))) : List (Formula d) :=
  l.flatMap fun f => if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []

theorem mem_s14EqsAtByTag {d s' sa : Nat} {a b : Term d}
    (ha : a ∈ enumPrunedTerms d sa) (hb : b ∈ enumPrunedTerms d (s' - sa))
    (hord : (sa < s' - sa || a.cmp b == .lt) = true) :
    Formula.eq a b ∈ s14EqsAtByTag d s' sa (termTag b) := by
  simp only [s14EqsAtByTag, List.mem_flatMap]
  exact ⟨a, ha, b, hb, by simp [hord]⟩

theorem bound14_of_unsat {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) :=
  ⟨fun m hm => absurd hm.1 (h m), fun m hm => absurd hm.1 (h m)⟩

theorem bound14_of_witness {φ : Formula 0} (c : Nat) (hc : c ≤ 67) (hsat : Sat φ c) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) :=
  ⟨fun m hm => by have := hm.2 c hsat; omega,
   fun m hm => by have := hm.2 c hsat; omega⟩

theorem bound14_of_two_witnesses {φ : Formula 0} (c1 c2 : Nat) (_hne : c1 ≠ c2)
    (hc1 : c1 ≤ 77) (h1 : Sat φ c1) (h2 : Sat φ c2) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) :=
  ⟨fun m hm => by have e1 := hm.2 c1 h1; have e2 := hm.2 c2 h2; omega,
   fun m hm => by have := hm.2 c1 h1; omega⟩

/-- Per-slice soundness bridge: any sound decider list `ds` can be used on any sub-slice `l`
    so each chunk only runs the deciders relevant to its formula shape in `decide +kernel`. -/
theorem bound14_of_slice_pipeline (ds : List Decider) (l : List (Formula 0))
    (h : ∀ φ ∈ holdoutsPipelineSafe ds .both 67 l,
      (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77)) :
    ∀ φ ∈ l, φ.usesFreeVar = true → (!φ.hasPrunableSafe) = true →
      (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  intro φ hmem hfree hprune
  cases hb : (runPipeline ds .both 67 φ).bounds .both 67 with
  | true =>
    simp only [Verdict.bounds, Bool.and_eq_true] at hb
    exact ⟨fun m hm => Verdict.boundsRayo_sound (runPipeline_sound ds .both 67 φ) hb.1 m hm,
           fun m hm => Nat.le_trans (Verdict.boundsMayo_sound (runPipeline_sound ds .both 67 φ) hb.2 m hm) (by omega)⟩
  | false =>
    apply h φ
    simp only [holdoutsPipelineSafe, List.mem_filter]
    exact ⟨⟨⟨hmem, hfree⟩, hprune⟩, by simp [hb]⟩

/-- Specialized fast decider list for quantifier-free `eq` and `not(eq)` slices. -/
def ds14_qf : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider ]

/-- Specialized fast decider list for top-level `and` and `not(and)` slices. -/
def ds14_and : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider
  , topAndRefuteDecider, topAndSubRefuteDecider 67, conjDecider 67
  , conjSubstDecider, conjCancelSubstDecider, evalExactDecider 3 12 67 ]

end RayoFOA
