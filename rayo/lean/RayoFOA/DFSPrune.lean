import RayoFOA.PrunedEnum

/-!
# Extended Pruning Rules & Completeness for `DFSEnum` (`RayoFOA.DFSPrune`)

Adds the remaining Rust (`enumerate.rs`) pruning rules to Lean's DFS enumerator
with 100% kernel-verified soundness (0 `sorry`, 0 `native_decide`, 0 `WellFounded.fix`):

1. **Sorted n-ary `+` / `*` chains**: `a + (b + c)` and `a * (b * c)` require
   `(a.size, a) ≤ (b.size, b)`.
2. **Conjunction right-associativity**: `(A ∧ B) ∧ C` forbidden.
3. **Strictly sorted `∧` chains**: `A ∧ (B ∧ C)` requires `(A.size, A) < (B.size, B)`.
4. **Immediate conjunction contradiction**: `A ∧ ¬A` and `¬A ∧ A` forbidden.
5. **Trivial negated existential equality**: `∃y. ¬(y = t)` and `∃y. ¬(t = y)` (`y ∉ t`).
6. **Deep scope extrusion**: `∃y. f` requires *every* top-level `∧`-conjunct of `f` to use `y`.
7. **Full AC-canonical `∃y1 ∃y2` swap symmetry**: `swapCanon` swaps `var 0 ↔ var 1` while
   re-sorting `+`, `*`, `=`, and `∧` chains via purely structural `insert`/`merge`.

All same-size rewrites strictly decrease the 4-tuple lexicographic order
`Formula.dfsLexLt := (exBodySize, dfsAssocWeight, dfsLeftSizeWeight, Formula.cmp)`.
-/

namespace RayoFOA

/-! ## 1. Basic Helpers & Pruning Predicates -/

def Term.isAdd {d : Nat} : Term d → Bool
  | .add _ _ => true
  | _ => false

def Term.isMul {d : Nat} : Term d → Bool
  | .mul _ _ => true
  | _ => false

def Formula.isAnd {d : Nat} : Formula d → Bool
  | .and _ _ => true
  | _ => false

/-- Non-strict `(size, cmp)` order used for commutative `+` and `*` chains. -/
def Term.chainOrdOk {d : Nat} (a b : Term d) : Bool :=
  a.size < b.size || (a.size == b.size && a.cmp b != .gt)

/-- Strict `(size, cmp)` order used for `∧` chains. -/
def Formula.andChainOrdOk {d : Nat} (a b : Formula d) : Bool :=
  a.size < b.size || (a.size == b.size && a.cmp b == .lt)

/-- Returns `true` if `t` contains a left-associated `(a + b) + c` or `(a * b) * c`. -/
def Term.hasLeftAssoc {d : Nat} : Term d → Bool
  | .zero | .var _ => false
  | .succ t => t.hasLeftAssoc
  | .add a b => a.isAdd || a.hasLeftAssoc || b.hasLeftAssoc
  | .mul a b => a.isMul || a.hasLeftAssoc || b.hasLeftAssoc

/-- Returns `true` if `t` contains an unsorted right-associated `+` or `*` chain. -/
def Term.hasUnsortedChain {d : Nat} : Term d → Bool
  | .zero | .var _ => false
  | .succ t => t.hasUnsortedChain
  | .add a b =>
    a.hasUnsortedChain || b.hasUnsortedChain ||
    match b with
    | .add b1 _ => !a.chainOrdOk b1
    | _ => false
  | .mul a b =>
    a.hasUnsortedChain || b.hasUnsortedChain ||
    match b with
    | .mul b1 _ => !a.chainOrdOk b1
    | _ => false

/-- Returns `true` if `φ` contains any left-associated `+`, `*`, or `∧`. -/
def Formula.hasLeftAssoc : {d : Nat} → Formula d → Bool
  | _, .eq a b => a.hasLeftAssoc || b.hasLeftAssoc
  | _, .not f => f.hasLeftAssoc
  | _, .and a b => a.isAnd || a.hasLeftAssoc || b.hasLeftAssoc
  | _, .ex f => f.hasLeftAssoc

/-- Returns `true` if `φ` contains any unsorted `+`, `*`, or `∧` chain. -/
def Formula.hasUnsortedChain : {d : Nat} → Formula d → Bool
  | _, .eq a b => a.hasUnsortedChain || b.hasUnsortedChain
  | _, .not f => f.hasUnsortedChain
  | _, .and a b =>
    a.hasUnsortedChain || b.hasUnsortedChain ||
    match b with
    | .and b1 _ => !a.andChainOrdOk b1
    | _ => false
  | _, .ex f => f.hasUnsortedChain

/-- Returns `true` if `φ` contains an immediate contradiction `a ∧ ¬a` or `¬a ∧ a`. -/
def Formula.hasAndContra : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasAndContra
  | _, .ex f => f.hasAndContra
  | _, .and a b => (a == .not b) || (b == .not a) || a.hasAndContra || b.hasAndContra

/-- Returns `true` if `f` is `¬(y = t)` or `¬(t = y)` with `y ∉ t`. -/
def Formula.isTrivialExNotEq {d : Nat} : Formula (d + 1) → Bool
  | .not (.eq a b) => (a.isVar0 && !b.usesVarAt 0) || (b.isVar0 && !a.usesVarAt 0)
  | _ => false

/-- Returns `true` if `φ` contains `∃y. ¬(y = t)` or `∃y. ¬(t = y)` with `y ∉ t`. -/
def Formula.hasTrivialExNotEq : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasTrivialExNotEq
  | _, .and a b => a.hasTrivialExNotEq || b.hasTrivialExNotEq
  | _, .ex f => f.isTrivialExNotEq || f.hasTrivialExNotEq

/-- Returns `true` iff every top-level `∧`-conjunct of `f` mentions `var k`. -/
def Formula.allConjunctsUseAt (k : Nat) : {d : Nat} → Formula d → Bool
  | _, .and a b => a.allConjunctsUseAt k && b.allConjunctsUseAt k
  | _, f => f.usesVarAt k

/-- Returns `true` iff every top-level `∧`-conjunct of `f` mentions `var 0`. -/
abbrev Formula.allConjunctsUse0 {d : Nat} (f : Formula (d + 1)) : Bool :=
  f.allConjunctsUseAt 0

/-- Returns `true` if `φ` contains `∃y. f` where some top-level `∧`-conjunct of `f` does not use `y`. -/
def Formula.hasDeepSplittableEx : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasDeepSplittableEx
  | _, .and a b => a.hasDeepSplittableEx || b.hasDeepSplittableEx
  | _, .ex f => !f.allConjunctsUse0 || f.hasDeepSplittableEx

theorem Formula.allConjunctsUse0_imp_usesVarAt0 {d : Nat} :
    ∀ (f : Formula (d + 1)), f.allConjunctsUse0 = true → f.usesVarAt 0 = true
  | .and a b, h => by
    simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h
    simp [Formula.usesVarAt, Formula.allConjunctsUse0_imp_usesVarAt0 a h.1]
  | .eq _ _, h | .not _, h | .ex _, h => by simpa [Formula.allConjunctsUse0, Formula.allConjunctsUseAt] using h

theorem Formula.allConjunctsUse0_imp_not_isSplittableAnd {d : Nat} :
    ∀ (f : Formula (d + 1)), f.allConjunctsUse0 = true → f.isSplittableAnd = false
  | .and a b, h => by
    simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h
    simp [Formula.isSplittableAnd,
      Formula.allConjunctsUse0_imp_usesVarAt0 a h.1,
      Formula.allConjunctsUse0_imp_usesVarAt0 b h.2]
  | .eq _ _, _ | .not _, _ | .ex _, _ => rfl

/-! ## 2. Exact Boolean Characterization of `enumPrunedTerms` / `enumPrunedFormulas` -/

def Term.inPruned {d : Nat} : Term d → Bool
  | .zero | .var _ => true
  | .succ t => t.inPruned
  | .add a b => !a.isZero && !b.isZero && !a.isSucc && !b.isSucc &&
      a.chainOrdOk b && a.inPruned && b.inPruned
  | .mul a b => !a.isZero && !b.isZero && !a.isOne && !b.isOne &&
      a.chainOrdOk b && a.inPruned && b.inPruned

def Formula.inPruned : {d : Nat} → Formula d → Bool
  | _, .eq a b =>
    ((a.isZero && b.isZero) || a.size < b.size || (a.size == b.size && a.cmp b == .lt)) &&
      a.inPruned && b.inPruned
  | _, .not f => !f.isNot && f.inPruned
  | _, .ex f => f.usesVarAt 0 && !f.isSplittableAnd && f.inPruned
  | _, .and a b => !a.isTautZero && !b.isTautZero &&
      a.andChainOrdOk b && a.inPruned && b.inPruned

private theorem pr_enumPrunedTermsTable_length (d : Nat) :
    ∀ s : Nat, (enumPrunedTermsTable d s).length = s + 1
  | 0 => rfl
  | 1 => rfl
  | s' + 2 => by simp [enumPrunedTermsTable, pr_enumPrunedTermsTable_length d (s' + 1)]

private theorem pr_enumPrunedTermsTable_prefix (d : Nat) :
    ∀ (s i : Nat), i ≤ s →
      (enumPrunedTermsTable d s).getD i [] = (enumPrunedTermsTable d i).getD i []
  | 0, i, hi => by
    have h0 : i = 0 := by omega
    subst h0; rfl
  | 1, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have h0 : i = 0 := by omega
      subst h0; rfl
  | s' + 2, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hle : i ≤ s' + 1 := Nat.le_of_lt_succ hlt
      have hlen : i < (enumPrunedTermsTable d (s' + 1)).length := by
        rw [pr_enumPrunedTermsTable_length]; omega
      simp only [enumPrunedTermsTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact pr_enumPrunedTermsTable_prefix d (s' + 1) i hle

private theorem pr_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem pr_enumPrunedTerms_step (d s' : Nat) :
    enumPrunedTerms d (s' + 2) =
      (enumPrunedTerms d (s' + 1)).map .succ ++
      (List.range ((s' + 1) / 2 + 1)).flatMap fun sa =>
        let sb := s' + 1 - sa
        (enumPrunedTerms d sa).flatMap fun a =>
          if a.isZero then []
          else
            (enumPrunedTerms d sb).flatMap fun b =>
              if b.isZero then []
              else if sa < sb || a.cmp b != .gt then
                let addList := if a.isSucc || b.isSucc then [] else [.add a b]
                let mulList := if a.isOne || b.isOne then [] else [.mul a b]
                addList ++ mulList
              else [] := by
  simp only [enumPrunedTerms, enumPrunedTermsTable]
  have hlen : (enumPrunedTermsTable d (s' + 1)).length = s' + 2 :=
    pr_enumPrunedTermsTable_length d (s' + 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  apply congrArg (List.map Term.succ ((enumPrunedTermsTable d (s' + 1)).getD (s' + 1) []) ++ ·)
  apply pr_flatMap_congr
  intro sa hsa
  rw [List.mem_range] at hsa
  rw [pr_enumPrunedTermsTable_prefix d (s' + 1) sa (by omega)]
  apply pr_flatMap_congr
  intro a _
  split
  · rfl
  · rw [pr_enumPrunedTermsTable_prefix d (s' + 1) (s' + 1 - sa) (by omega)]

theorem term_size_ge_one {d : Nat} (t : Term d) : 1 ≤ t.size := by
  cases t <;> simp [Term.size] <;> omega

theorem Term.inPruned_imp_mem {d : Nat} :
    ∀ (t : Term d), t.inPruned = true → t ∈ enumPrunedTerms d t.size
  | .zero, _ => by
    simp [Term.size, enumPrunedTerms, enumPrunedTermsTable]
  | .var i, _ => by
    simp only [Term.size, enumPrunedTerms, enumPrunedTermsTable, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.mem_map]
    right; exact ⟨i, List.mem_finRange i, rfl⟩
  | .succ u, h => by
    have hu := Term.inPruned_imp_mem u h
    have hpos := term_size_ge_one u
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u.size ≠ 0)
    simp only [Term.size]
    rw [show 1 + u.size = s' + 2 by omega, pr_enumPrunedTerms_step]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨u, by rwa [show s' + 1 = u.size by omega], rfl⟩)
  | .add a b, h => by
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨⟨haz, hbz⟩, has⟩, hbs⟩, hord⟩, ha⟩, hb⟩
    have ha_mem := Term.inPruned_imp_mem a ha
    have hb_mem := Term.inPruned_imp_mem b hb
    have ha1 := term_size_ge_one a
    have hb1 := term_size_ge_one b
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Term.size]
    rw [show 1 + a.size + b.size = (a.size + b.size - 1) + 2 by omega, pr_enumPrunedTerms_step]
    apply List.mem_append_right
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨a.size, by omega, a, ha_mem, ?_⟩
    simp only [haz, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨b, by rwa [show a.size + b.size - 1 + 1 - a.size = b.size by omega], ?_⟩
    simp only [hbz, Bool.false_eq_true, ↓reduceIte]
    have hord_b : (decide (a.size < a.size + b.size - 1 + 1 - a.size) || (a.cmp b != .gt)) = true := by
      rcases hord with hlt | ⟨_, hcmp⟩
      · simp [show a.size < a.size + b.size - 1 + 1 - a.size by omega]
      · simp [bne_iff_ne, hcmp]
    simp [hord_b, has, hbs]
  | .mul a b, h => by
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨⟨haz, hbz⟩, ha1⟩, hb1⟩, hord⟩, ha⟩, hb⟩
    have ha_mem := Term.inPruned_imp_mem a ha
    have hb_mem := Term.inPruned_imp_mem b hb
    have hsa1 := term_size_ge_one a
    have hsb1 := term_size_ge_one b
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Term.size]
    rw [show 1 + a.size + b.size = (a.size + b.size - 1) + 2 by omega, pr_enumPrunedTerms_step]
    apply List.mem_append_right
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨a.size, by omega, a, ha_mem, ?_⟩
    simp only [haz, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨b, by rwa [show a.size + b.size - 1 + 1 - a.size = b.size by omega], ?_⟩
    simp only [hbz, Bool.false_eq_true, ↓reduceIte]
    have hord_b : (decide (a.size < a.size + b.size - 1 + 1 - a.size) || (a.cmp b != .gt)) = true := by
      rcases hord with hlt | ⟨_, hcmp⟩
      · simp [show a.size < a.size + b.size - 1 + 1 - a.size by omega]
      · simp [bne_iff_ne, hcmp]
    simp [hord_b, ha1, hb1]

theorem Formula.inPruned_imp_mem :
    ∀ {d : Nat} (f : Formula d), f.inPruned = true → f ∈ enumPrunedFormulas d f.size
  | d, .eq a b, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨⟨hord, ha⟩, hb⟩
    have ha_mem := Term.inPruned_imp_mem a ha
    have hb_mem := Term.inPruned_imp_mem b hb
    simp only [Formula.size]
    rw [show 1 + a.size + b.size = (a.size + b.size) + 1 by omega, enumPrunedFormulas_step]
    rcases hord with (⟨hz1, hz2⟩ | hlt) | ⟨hseq, hcmp⟩
    · cases a <;> cases b <;> simp [Term.isZero] at hz1 hz2
      simp [Term.size]
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; right
      refine ⟨a.size, by omega, a, ha_mem, b, by rwa [show a.size + b.size - a.size = b.size by omega], ?_⟩
      simp [hlt]
    · simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; right
      refine ⟨a.size, by omega, a, ha_mem, b, by rwa [show a.size + b.size - a.size = b.size by omega], ?_⟩
      simp [hcmp]
  | d, .not g, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hg := Formula.inPruned_imp_mem g h.2
    simp only [Formula.size]
    rw [show 1 + g.size = g.size + 1 by omega, enumPrunedFormulas_step]
    simp only [List.mem_append, List.mem_flatMap]
    left; left; right
    exact ⟨g, hg, by simp [h.1]⟩
  | d, .ex g, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hg := Formula.inPruned_imp_mem g h.2
    simp only [Formula.size]
    rw [show 1 + g.size = g.size + 1 by omega, enumPrunedFormulas_step]
    simp only [List.mem_append, List.mem_flatMap]
    left; right
    exact ⟨g, hg, by simp [h.1.1, h.1.2]⟩
  | d, .and a b, h => by
    simp only [Formula.inPruned, Formula.andChainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hna, hnb⟩, hord⟩, ha⟩, hb⟩
    have ha_mem := Formula.inPruned_imp_mem a ha
    have hb_mem := Formula.inPruned_imp_mem b hb
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Formula.size]
    rw [show 1 + a.size + b.size = (a.size + b.size) + 1 by omega, enumPrunedFormulas_step]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    right
    refine ⟨a.size, by omega, a, ha_mem, ?_⟩
    simp only [hna, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨b, by rwa [show a.size + b.size - a.size = b.size by omega], ?_⟩
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    have hord_b : (decide (a.size < b.size) || (a.cmp b == .lt)) = true := by
      rcases hord with hlt | ⟨_, hcmp⟩
      · simp [hlt]
      · simp [hcmp]
    simp [hord_b]

theorem Term.mem_imp_inPruned :
    ∀ {d s : Nat} {t : Term d}, t ∈ enumPrunedTerms d s → t.size = s ∧ t.inPruned = true
  | _, 0, _, h => by simp [enumPrunedTerms, enumPrunedTermsTable] at h
  | d, 1, t, h => by
    simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  | d, s' + 2, t, h => by
    rw [pr_enumPrunedTerms_step] at h
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
    · obtain ⟨hsz, hin⟩ := Term.mem_imp_inPruned hu
      exact ⟨by simp [Term.size, hsz]; omega, hin⟩
    · split at hrest
      · simp at hrest
      · rename_i haz
        simp only [List.mem_flatMap] at hrest
        rcases hrest with ⟨b, hb, hrest2⟩
        split at hrest2
        · simp at hrest2
        · rename_i hbz
          split at hrest2
          · rename_i hord
            obtain ⟨hasz, hain⟩ := Term.mem_imp_inPruned ha
            obtain ⟨hbsz, hbin⟩ := Term.mem_imp_inPruned hb
            have hord' : a.chainOrdOk b = true := by
              simp only [Term.chainOrdOk, hasz, hbsz]
              simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hord
              rcases hord with hlt | hcmp
              · simp [hlt]
              · by_cases hlt : sa < s' + 1 - sa
                · simp [hlt]
                · have hseq : sa = s' + 1 - sa := by omega
                  rw [← hseq]; simp [hcmp]
            simp only [List.mem_append] at hrest2
            rcases hrest2 with hadd | hmul
            · split at hadd
              · simp at hadd
              · rename_i hns
                simp only [List.mem_singleton] at hadd; subst hadd
                simp only [Bool.or_eq_true, not_or] at hns
                exact ⟨by simp [Term.size, hasz, hbsz]; omega,
                  by simp [Term.inPruned, Bool.eq_false_iff.mpr haz, Bool.eq_false_iff.mpr hbz,
                    Bool.eq_false_iff.mpr hns.1, Bool.eq_false_iff.mpr hns.2, hord', hain, hbin]⟩
            · split at hmul
              · simp at hmul
              · rename_i hn1
                simp only [List.mem_singleton] at hmul; subst hmul
                simp only [Bool.or_eq_true, not_or] at hn1
                exact ⟨by simp [Term.size, hasz, hbsz]; omega,
                  by simp [Term.inPruned, Bool.eq_false_iff.mpr haz, Bool.eq_false_iff.mpr hbz,
                    Bool.eq_false_iff.mpr hn1.1, Bool.eq_false_iff.mpr hn1.2, hord', hain, hbin]⟩
          · simp at hrest2

theorem Formula.mem_imp_inPruned :
    ∀ {d s : Nat} {f : Formula d}, f ∈ enumPrunedFormulas d s → f.size = s ∧ f.inPruned = true
  | _, 0, _, h => by simp [enumPrunedFormulas, enumPrunedFormulasTable] at h
  | d, s' + 1, f, h => by
    rw [enumPrunedFormulas_step] at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at h
    rcases h with (((htaut | heq) | hnot) | hex) | hand
    · split at htaut
      · rename_i hs2
        simp only [beq_iff_eq] at hs2
        simp only [List.mem_singleton] at htaut; subst htaut
        exact ⟨by simp [Formula.size, Term.size, hs2], by simp [Formula.inPruned, Term.isZero, Term.inPruned]⟩
      · simp at htaut
    · rcases heq with ⟨sa, hsa, a, ha, b, hb, hrest⟩
      split at hrest
      · rename_i hord
        simp only [List.mem_singleton] at hrest; subst hrest
        obtain ⟨hasz, hain⟩ := Term.mem_imp_inPruned ha
        obtain ⟨hbsz, hbin⟩ := Term.mem_imp_inPruned hb
        have hord' : (decide (a.size < b.size) || (a.size == b.size && (a.cmp b == .lt))) = true := by
          rw [hasz, hbsz]
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
          rcases hord with hlt | hcmp
          · simp [hlt]
          · by_cases hlt : sa < s' - sa
            · simp [hlt]
            · have hseq : sa = s' - sa := by omega
              rw [← hseq]; simp [hcmp]
        exact ⟨by simp [Formula.size, hasz, hbsz]; omega,
          by simp only [Formula.inPruned, Bool.and_eq_true, hain, hbin, and_true]
             simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hord' ⊢
             rcases hord' with h1 | h2
             · exact Or.inl (Or.inr h1)
             · exact Or.inr h2⟩
      · simp at hrest
    · rcases hnot with ⟨g, hg, hrest⟩
      split at hrest
      · simp at hrest
      · rename_i hgn
        simp only [List.mem_singleton] at hrest; subst hrest
        obtain ⟨hgsz, hgin⟩ := Formula.mem_imp_inPruned hg
        exact ⟨by simp [Formula.size, hgsz]; omega,
          by simp [Formula.inPruned, Bool.eq_false_iff.mpr hgn, hgin]⟩
    · rcases hex with ⟨g, hg, hrest⟩
      split at hrest
      · rename_i hgood
        simp only [List.mem_singleton] at hrest; subst hrest
        obtain ⟨hgsz, hgin⟩ := Formula.mem_imp_inPruned hg
        exact ⟨by simp [Formula.size, hgsz]; omega, by simp [Formula.inPruned, hgood, hgin]⟩
      · simp at hrest
    · rcases hand with ⟨sa, hsa, a, ha, hrest⟩
      split at hrest
      · simp at hrest
      · rename_i hna
        simp only [List.mem_flatMap] at hrest
        rcases hrest with ⟨b, hb, hrest2⟩
        split at hrest2
        · simp at hrest2
        · rename_i hnb
          split at hrest2
          · rename_i hord
            simp only [List.mem_singleton] at hrest2; subst hrest2
            obtain ⟨hasz, hain⟩ := Formula.mem_imp_inPruned ha
            obtain ⟨hbsz, hbin⟩ := Formula.mem_imp_inPruned hb
            have hord' : a.andChainOrdOk b = true := by
              simp only [Formula.andChainOrdOk, hasz, hbsz]
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
              rcases hord with hlt | hcmp
              · simp [hlt]
              · by_cases hlt : sa < s' - sa
                · simp [hlt]
                · have hseq : sa = s' - sa := by omega
                  rw [← hseq]; simp [hcmp]
            exact ⟨by simp [Formula.size, hasz, hbsz]; omega,
              by simp [Formula.inPruned, Bool.eq_false_iff.mpr hna, Bool.eq_false_iff.mpr hnb,
                hord', hain, hbin]⟩
          · simp at hrest2

/-! ## 3. 4-Tuple Lexicographic Order `Formula.dfsLexLt` -/

/-- Sum of body sizes of all `∃` quantifiers in `f`. Strictly decreases when pulling a conjunct out of `∃`. -/
def Formula.exBodySize : {d : Nat} → Formula d → Nat
  | _, .eq _ _ => 0
  | _, .not f => f.exBodySize
  | _, .and a b => a.exBodySize + b.exBodySize
  | _, .ex f => f.size + f.exBodySize

/-- Associativity weight on `Term d`: strictly decreases under `(a ⊕ b) ⊕ c ↦ a ⊕ (b ⊕ c)`. -/
def Term.dfsAssocWeight {d : Nat} : Term d → Nat
  | .zero | .var _ => 0
  | .succ t => t.dfsAssocWeight
  | .add a b => a.size + a.dfsAssocWeight + b.dfsAssocWeight
  | .mul a b => a.size + a.dfsAssocWeight + b.dfsAssocWeight

/-- Associativity weight on `Formula d`: strictly decreases under left-assoc re-association of `+`, `*`, and `∧`. -/
def Formula.dfsAssocWeight : {d : Nat} → Formula d → Nat
  | _, .eq a b => a.dfsAssocWeight + b.dfsAssocWeight
  | _, .not f => f.dfsAssocWeight
  | _, .and a b => a.size + a.dfsAssocWeight + b.dfsAssocWeight
  | _, .ex f => f.dfsAssocWeight

/-- Left-size product weight on `Term d`: strictly decreases under `a ⊕ (b ⊕ c) ↦ b ⊕ (a ⊕ c)` when `b.size < a.size`. -/
def Term.dfsLeftSizeWeight {d : Nat} : Term d → Nat
  | .zero | .var _ => 0
  | .succ t => t.dfsLeftSizeWeight
  | .add a b => a.size * b.size + a.dfsLeftSizeWeight + b.dfsLeftSizeWeight
  | .mul a b => a.size * b.size + a.dfsLeftSizeWeight + b.dfsLeftSizeWeight

/-- Left-size product weight on `Formula d`: strictly decreases under `a ∧ (b ∧ c) ↦ b ∧ (a ∧ c)` when `b.size < a.size`. -/
def Formula.dfsLeftSizeWeight : {d : Nat} → Formula d → Nat
  | _, .eq a b => a.dfsLeftSizeWeight + b.dfsLeftSizeWeight
  | _, .not f => f.dfsLeftSizeWeight
  | _, .and a b => a.size * b.size + a.dfsLeftSizeWeight + b.dfsLeftSizeWeight
  | _, .ex f => f.dfsLeftSizeWeight

/-- 4-tuple lexicographic order `(exBodySize, dfsAssocWeight, dfsLeftSizeWeight, cmp)` on `Formula d`. -/
def Formula.dfsLexLt {d : Nat} (a b : Formula d) : Prop :=
  a.exBodySize < b.exBodySize ∨
  (a.exBodySize = b.exBodySize ∧ (
    a.dfsAssocWeight < b.dfsAssocWeight ∨
    (a.dfsAssocWeight = b.dfsAssocWeight ∧ (
      a.dfsLeftSizeWeight < b.dfsLeftSizeWeight ∨
      (a.dfsLeftSizeWeight = b.dfsLeftSizeWeight ∧ a.cmp b = .lt)))))

/-- Executable boolean version of `Formula.dfsLexLt`. -/
def Formula.dfsLexLtBool {d : Nat} (a b : Formula d) : Bool :=
  a.exBodySize < b.exBodySize ||
  (a.exBodySize == b.exBodySize && (
    a.dfsAssocWeight < b.dfsAssocWeight ||
    (a.dfsAssocWeight == b.dfsAssocWeight && (
      a.dfsLeftSizeWeight < b.dfsLeftSizeWeight ||
      (a.dfsLeftSizeWeight == b.dfsLeftSizeWeight && a.cmp b == .lt)))))

theorem Formula.dfsLexLtBool_sound {d : Nat} (a b : Formula d)
    (h : a.dfsLexLtBool b = true) : a.dfsLexLt b := by
  simp only [Formula.dfsLexLtBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  exact h

/-- 3-tuple lexicographic order `(dfsAssocWeight, dfsLeftSizeWeight, cmp)` on `Term d`. -/
def Term.dfsLexLt {d : Nat} (a b : Term d) : Prop :=
  a.dfsAssocWeight < b.dfsAssocWeight ∨
  (a.dfsAssocWeight = b.dfsAssocWeight ∧ (
    a.dfsLeftSizeWeight < b.dfsLeftSizeWeight ∨
    (a.dfsLeftSizeWeight = b.dfsLeftSizeWeight ∧ a.cmp b = .lt)))

theorem Formula.dfsLexLt_irrefl {d : Nat} (a : Formula d) : ¬ a.dfsLexLt a := by
  rintro (h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩)
  · omega
  · omega
  · omega
  · exact Formula.cmp_irrefl a h

theorem Formula.dfsLexLt_trans {d : Nat} {a b c : Formula d}
    (h1 : a.dfsLexLt b) (h2 : b.dfsLexLt c) : a.dfsLexLt c := by
  rcases h1 with h1 | ⟨e1, h1 | ⟨a1, h1 | ⟨l1, c1⟩⟩⟩ <;>
  rcases h2 with h2 | ⟨e2, h2 | ⟨a2, h2 | ⟨l2, c2⟩⟩⟩
  all_goals first
    | exact Or.inl (by omega)
    | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    | exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Formula.cmp_trans a b c c1 c2⟩⟩⟩

theorem exists_min_dfsLex (P : Formula 0 → Prop) (l : List (Formula 0))
    (hex : ∃ x ∈ l, P x) :
    ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → ¬ y.dfsLexLt x := by
  induction l with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a as ih =>
    by_cases has : ∃ x ∈ as, P x
    · obtain ⟨m, hm_mem, hm_P, hm_min⟩ := ih has
      by_cases ha : P a
      · by_cases hlt : a.dfsLexLt m
        · refine ⟨a, List.mem_cons_self .., ha, ?_⟩
          intro y hy hPy hy_lt
          rcases List.mem_cons.mp hy with rfl | hy_as
          · exact Formula.dfsLexLt_irrefl y hy_lt
          · exact hm_min y hy_as hPy (Formula.dfsLexLt_trans hy_lt hlt)
        · refine ⟨m, List.mem_cons_of_mem a hm_mem, hm_P, ?_⟩
          intro y hy hPy hy_lt
          rcases List.mem_cons.mp hy with rfl | hy_as
          · exact hlt hy_lt
          · exact hm_min y hy_as hPy hy_lt
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, hm_P, ?_⟩
        intro y hy hPy hy_lt
        rcases List.mem_cons.mp hy with rfl | hy_as
        · exact ha hPy
        · exact hm_min y hy_as hPy hy_lt
    · rcases hex with ⟨x, hx, hPx⟩
      rcases List.mem_cons.mp hx with rfl | hx_as
      · refine ⟨x, List.mem_cons_self .., hPx, ?_⟩
        intro y hy hPy hy_lt
        rcases List.mem_cons.mp hy with rfl | hy_as
        · exact Formula.dfsLexLt_irrefl y hy_lt
        · exact has ⟨y, hy_as, hPy⟩
      · exact absurd ⟨x, hx_as, hPx⟩ has

/-! ## 4. Structural AC-Canonical Swap (`swapCanon`) & `hasCanonSwapPrunable` -/

/-- Insert `x` into a right-associated `+`-chain `t` in `chainOrdOk` order. -/
def Term.insertAdd {d : Nat} (x : Term d) : Term d → Term d
  | .add b c => if x.chainOrdOk b then .add x (.add b c) else .add b (Term.insertAdd x c)
  | b => if x.chainOrdOk b then .add x b else .add b x

/-- Merge two right-associated `+`-chains. -/
def Term.mergeAdd {d : Nat} : Term d → Term d → Term d
  | .add a1 a2, b => Term.insertAdd a1 (Term.mergeAdd a2 b)
  | a, b => Term.insertAdd a b

/-- Insert `x` into a right-associated `*`-chain `t` in `chainOrdOk` order. -/
def Term.insertMul {d : Nat} (x : Term d) : Term d → Term d
  | .mul b c => if x.chainOrdOk b then .mul x (.mul b c) else .mul b (Term.insertMul x c)
  | b => if x.chainOrdOk b then .mul x b else .mul b x

/-- Merge two right-associated `*`-chains. -/
def Term.mergeMul {d : Nat} : Term d → Term d → Term d
  | .mul a1 a2, b => Term.insertMul a1 (Term.mergeMul a2 b)
  | a, b => Term.insertMul a b

/-- Swap `var k ↔ var (k+1)` in `t` and re-sort `+` and `*` chains canonically. -/
def Term.swapCanon {d : Nat} (k : Nat) (hk : k + 1 < d + 1) : Term d → Term d
  | .zero => .zero
  | .var i => (Term.var i).swapAt k hk
  | .succ t => .succ (t.swapCanon k hk)
  | .add a b => Term.mergeAdd (a.swapCanon k hk) (b.swapCanon k hk)
  | .mul a b => Term.mergeMul (a.swapCanon k hk) (b.swapCanon k hk)

/-- Insert `x` into a right-associated `∧`-chain `f` in `andChainOrdOk` order. -/
def Formula.insertAnd {d : Nat} (x : Formula d) : Formula d → Formula d
  | .and b c => if x.andChainOrdOk b then .and x (.and b c) else .and b (Formula.insertAnd x c)
  | b => if x.andChainOrdOk b then .and x b else .and b x

/-- Merge two right-associated `∧`-chains. -/
def Formula.mergeAnd {d : Nat} : Formula d → Formula d → Formula d
  | .and a1 a2, b => Formula.insertAnd a1 (Formula.mergeAnd a2 b)
  | a, b => Formula.insertAnd a b

/-- Swap `var k ↔ var (k+1)` in `f` and re-sort `+`, `*`, `=`, and `∧` canonically. -/
def Formula.swapCanon : {d : Nat} → (k : Nat) → k + 1 < d + 1 → Formula d → Formula d
  | _, k, hk, .eq a b =>
    let sa := a.swapCanon k hk
    let sb := b.swapCanon k hk
    if sa.size < sb.size || (sa.size == sb.size && sa.cmp sb == .lt) then .eq sa sb
    else .eq sb sa
  | _, k, hk, .not f => .not (f.swapCanon k hk)
  | _, k, hk, .and a b => Formula.mergeAnd (a.swapCanon k hk) (b.swapCanon k hk)
  | _, k, hk, .ex f => .ex (f.swapCanon (k + 1) (by omega))

/-- Full AC-canonical swap pruning predicate for adjacent `∃y1 ∃y2. g`. -/
def Formula.hasCanonSwapPrunable : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasCanonSwapPrunable
  | _, .and a b => a.hasCanonSwapPrunable || b.hasCanonSwapPrunable
  | _, .ex (.ex g) =>
    let g' := g.swapCanon 0 (by omega)
    if g'.inPruned && g'.usesVarAt 0 && g'.usesVarAt 1 && !g'.isSplittableAnd && g'.dfsLexLtBool g then
      true
    else
      (Formula.ex g).hasCanonSwapPrunable
  | _, .ex f => f.hasCanonSwapPrunable

/-- Combined leaf-level DFS pruning predicate (subsumes `hasPrunableSafe`). -/
def Formula.hasDFSPrunable {d : Nat} (f : Formula d) : Bool :=
  f.hasStrictPrunable || f.hasTrivialExNotEq || f.hasDeepSplittableEx || f.hasCanonSwapPrunable

/-! ## 5. Properties of `swapCanon` -/

private theorem Term.size_insertAdd {d : Nat} (x t : Term d) :
    (Term.insertAdd x t).size = 1 + x.size + t.size := by
  induction t with
  | add b c _ ihc =>
    simp only [Term.insertAdd]
    split
    · simp [Term.size]
    · simp [Term.size, ihc]; omega
  | zero | var _ | succ _ | mul _ _ =>
    simp only [Term.insertAdd]
    split <;> simp [Term.size] <;> omega

private theorem Term.eval_insertAdd {d : Nat} (x t : Term d) (env : Fin (d + 1) → Nat) :
    (Term.insertAdd x t).eval env = x.eval env + t.eval env := by
  induction t with
  | add b c _ ihc =>
    simp only [Term.insertAdd]
    split
    · rfl
    · simp [Term.eval, ihc]; omega
  | zero | var _ | succ _ | mul _ _ =>
    simp only [Term.insertAdd]
    split <;> simp [Term.eval, Nat.add_comm]

private theorem Term.usesVarAt_insertAdd {d : Nat} (x t : Term d) (j : Nat) :
    (Term.insertAdd x t).usesVarAt j = (x.usesVarAt j || t.usesVarAt j) := by
  induction t with
  | add b c _ ihc =>
    simp only [Term.insertAdd]
    split
    · rfl
    · simp only [Term.usesVarAt, ihc]
      cases x.usesVarAt j <;> cases b.usesVarAt j <;> cases c.usesVarAt j <;> rfl
  | zero | var _ | succ _ | mul _ _ =>
    simp only [Term.insertAdd]
    split <;> simp [Term.usesVarAt, Bool.or_comm]

private theorem Term.size_mergeAdd {d : Nat} (a b : Term d) :
    (Term.mergeAdd a b).size = 1 + a.size + b.size := by
  induction a with
  | add a1 a2 _ ih2 =>
    simp only [Term.mergeAdd, Term.size_insertAdd, ih2, Term.size]; omega
  | zero | var _ | succ _ | mul _ _ =>
    simp [Term.mergeAdd, Term.size_insertAdd]

private theorem Term.eval_mergeAdd {d : Nat} (a b : Term d) (env : Fin (d + 1) → Nat) :
    (Term.mergeAdd a b).eval env = a.eval env + b.eval env := by
  induction a with
  | add a1 a2 _ ih2 =>
    simp only [Term.mergeAdd, Term.eval_insertAdd, ih2, Term.eval]; omega
  | zero | var _ | succ _ | mul _ _ =>
    simp [Term.mergeAdd, Term.eval_insertAdd]

private theorem Term.usesVarAt_mergeAdd {d : Nat} (a b : Term d) (j : Nat) :
    (Term.mergeAdd a b).usesVarAt j = (a.usesVarAt j || b.usesVarAt j) := by
  induction a with
  | add a1 a2 _ ih2 =>
    simp only [Term.mergeAdd, Term.usesVarAt_insertAdd, ih2, Term.usesVarAt, Bool.or_assoc]
  | zero | var _ | succ _ | mul _ _ =>
    simp [Term.mergeAdd, Term.usesVarAt_insertAdd]

private theorem Term.size_insertMul {d : Nat} (x t : Term d) :
    (Term.insertMul x t).size = 1 + x.size + t.size := by
  induction t with
  | mul b c _ ihc =>
    simp only [Term.insertMul]
    split
    · simp [Term.size]
    · simp [Term.size, ihc]; omega
  | zero | var _ | succ _ | add _ _ =>
    simp only [Term.insertMul]
    split <;> simp [Term.size] <;> omega

private theorem Term.eval_insertMul {d : Nat} (x t : Term d) (env : Fin (d + 1) → Nat) :
    (Term.insertMul x t).eval env = x.eval env * t.eval env := by
  induction t with
  | mul b c _ ihc =>
    simp only [Term.insertMul]
    split
    · rfl
    · simp [Term.eval, ihc, Nat.mul_left_comm]
  | zero | var _ | succ _ | add _ _ =>
    simp only [Term.insertMul]
    split <;> simp [Term.eval, Nat.mul_comm]

private theorem Term.usesVarAt_insertMul {d : Nat} (x t : Term d) (j : Nat) :
    (Term.insertMul x t).usesVarAt j = (x.usesVarAt j || t.usesVarAt j) := by
  induction t with
  | mul b c _ ihc =>
    simp only [Term.insertMul]
    split
    · rfl
    · simp only [Term.usesVarAt, ihc]
      cases x.usesVarAt j <;> cases b.usesVarAt j <;> cases c.usesVarAt j <;> rfl
  | zero | var _ | succ _ | add _ _ =>
    simp only [Term.insertMul]
    split <;> simp [Term.usesVarAt, Bool.or_comm]

private theorem Term.size_mergeMul {d : Nat} (a b : Term d) :
    (Term.mergeMul a b).size = 1 + a.size + b.size := by
  induction a with
  | mul a1 a2 _ ih2 =>
    simp only [Term.mergeMul, Term.size_insertMul, ih2, Term.size]; omega
  | zero | var _ | succ _ | add _ _ =>
    simp [Term.mergeMul, Term.size_insertMul]

private theorem Term.eval_mergeMul {d : Nat} (a b : Term d) (env : Fin (d + 1) → Nat) :
    (Term.mergeMul a b).eval env = a.eval env * b.eval env := by
  induction a with
  | mul a1 a2 _ ih2 =>
    simp only [Term.mergeMul, Term.eval_insertMul, ih2, Term.eval, Nat.mul_assoc]
  | zero | var _ | succ _ | add _ _ =>
    simp [Term.mergeMul, Term.eval_insertMul]

private theorem Term.usesVarAt_mergeMul {d : Nat} (a b : Term d) (j : Nat) :
    (Term.mergeMul a b).usesVarAt j = (a.usesVarAt j || b.usesVarAt j) := by
  induction a with
  | mul a1 a2 _ ih2 =>
    simp only [Term.mergeMul, Term.usesVarAt_insertMul, ih2, Term.usesVarAt, Bool.or_assoc]
  | zero | var _ | succ _ | add _ _ =>
    simp [Term.mergeMul, Term.usesVarAt_insertMul]

private theorem Term.size_swapCanon {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapCanon k hk).size = t.size := by
  induction t with
  | zero => rfl
  | var i => exact Term.size_swapAt k hk (.var i)
  | succ t ih => simp [Term.swapCanon, Term.size, ih]
  | add a b iha ihb => simp [Term.swapCanon, Term.size_mergeAdd, Term.size, iha, ihb]
  | mul a b iha ihb => simp [Term.swapCanon, Term.size_mergeMul, Term.size, iha, ihb]

private theorem Term.eval_swapCanon {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d)
    (env : Fin (d + 1) → Nat) : (t.swapCanon k hk).eval env = t.eval (swapEnv k hk env) := by
  induction t with
  | zero => rfl
  | var i => exact Term.eval_swapAt k hk (.var i) env
  | succ t ih => simp [Term.swapCanon, Term.eval, ih]
  | add a b iha ihb => simp [Term.swapCanon, Term.eval_mergeAdd, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.swapCanon, Term.eval_mergeMul, Term.eval, iha, ihb]

private theorem Term.usesVarAt_swapCanon_ge {d : Nat} (j k : Nat) (hjk : k + 2 ≤ j)
    (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapCanon k hk).usesVarAt j = t.usesVarAt j := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapCanon, Term.swapAt, Term.usesVarAt]
    split
    · rename_i h1; simp only [beq_iff_eq] at h1
      simp only [Term.usesVarAt]
      rw [beq_eq_false_iff_ne.mpr (show k + 1 ≠ j by omega),
          beq_eq_false_iff_ne.mpr (show v ≠ j by omega)]
    · split
      · rename_i h2; simp only [beq_iff_eq] at h2
        simp only [Term.usesVarAt]
        rw [beq_eq_false_iff_ne.mpr (show k ≠ j by omega),
            beq_eq_false_iff_ne.mpr (show v ≠ j by omega)]
      · rfl
  | succ t ih => exact ih
  | add a b iha ihb => simp [Term.swapCanon, Term.usesVarAt_mergeAdd, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapCanon, Term.usesVarAt_mergeMul, Term.usesVarAt, iha, ihb]

private theorem Formula.size_insertAnd {d : Nat} (x f : Formula d) :
    (Formula.insertAnd x f).size = 1 + x.size + f.size := by
  induction f with
  | and b c _ ihc =>
    simp only [Formula.insertAnd]
    split
    · simp [Formula.size]
    · simp [Formula.size, ihc]; omega
  | eq _ _ | not _ | ex _ =>
    simp only [Formula.insertAnd]
    split <;> simp [Formula.size] <;> omega

private theorem Formula.eval_insertAnd {d : Nat} (x f : Formula d) (env : Fin (d + 1) → Nat) :
    (Formula.insertAnd x f).eval env ↔ x.eval env ∧ f.eval env := by
  induction f with
  | and b c _ ihc =>
    simp only [Formula.insertAnd]
    split
    · rfl
    · simp only [Formula.eval, ihc]
      exact ⟨fun ⟨hb, hx, hc⟩ => ⟨hx, hb, hc⟩, fun ⟨hx, hb, hc⟩ => ⟨hb, hx, hc⟩⟩
  | eq _ _ | not _ | ex _ =>
    simp only [Formula.insertAnd]
    split <;> simp [Formula.eval, and_comm]

private theorem Formula.usesVarAt_insertAnd {d : Nat} (x f : Formula d) (j : Nat) :
    (Formula.insertAnd x f).usesVarAt j = (x.usesVarAt j || f.usesVarAt j) := by
  induction f with
  | and b c _ ihc =>
    simp only [Formula.insertAnd]
    split
    · rfl
    · simp only [Formula.usesVarAt, ihc]
      cases x.usesVarAt j <;> cases b.usesVarAt j <;> cases c.usesVarAt j <;> rfl
  | eq _ _ | not _ | ex _ =>
    simp only [Formula.insertAnd]
    split <;> simp [Formula.usesVarAt, Bool.or_comm]

private theorem Formula.size_mergeAnd {d : Nat} (a b : Formula d) :
    (Formula.mergeAnd a b).size = 1 + a.size + b.size := by
  induction a with
  | and a1 a2 _ ih2 =>
    simp only [Formula.mergeAnd, Formula.size_insertAnd, ih2, Formula.size]; omega
  | eq _ _ | not _ | ex _ =>
    simp [Formula.mergeAnd, Formula.size_insertAnd]

private theorem Formula.eval_mergeAnd {d : Nat} (a b : Formula d) (env : Fin (d + 1) → Nat) :
    (Formula.mergeAnd a b).eval env ↔ a.eval env ∧ b.eval env := by
  induction a with
  | and a1 a2 _ ih2 =>
    simp only [Formula.mergeAnd, Formula.eval_insertAnd, ih2, Formula.eval, and_assoc]
  | eq _ _ | not _ | ex _ =>
    simp [Formula.mergeAnd, Formula.eval_insertAnd]

private theorem Formula.usesVarAt_mergeAnd {d : Nat} (a b : Formula d) (j : Nat) :
    (Formula.mergeAnd a b).usesVarAt j = (a.usesVarAt j || b.usesVarAt j) := by
  induction a with
  | and a1 a2 _ ih2 =>
    simp only [Formula.mergeAnd, Formula.usesVarAt_insertAnd, ih2, Formula.usesVarAt, Bool.or_assoc]
  | eq _ _ | not _ | ex _ =>
    simp [Formula.mergeAnd, Formula.usesVarAt_insertAnd]

theorem Formula.size_swapCanon :
    ∀ {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d),
      (f.swapCanon k hk).size = f.size
  | _, k, hk, .eq a b => by
    simp only [Formula.swapCanon]
    split <;> simp [Formula.size, Term.size_swapCanon] <;> omega
  | _, k, hk, .not f => by simp [Formula.swapCanon, Formula.size, Formula.size_swapCanon k hk f]
  | _, k, hk, .and a b => by
    simp [Formula.swapCanon, Formula.size_mergeAnd, Formula.size,
      Formula.size_swapCanon k hk a, Formula.size_swapCanon k hk b]
  | _, k, hk, .ex f => by
    simp [Formula.swapCanon, Formula.size, Formula.size_swapCanon (k + 1) (by omega) f]

theorem Formula.eval_swapCanon :
    ∀ {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) (env : Fin (d + 1) → Nat),
      (f.swapCanon k hk).eval env ↔ f.eval (swapEnv k hk env)
  | _, k, hk, .eq a b, env => by
    simp only [Formula.swapCanon]
    split <;> simp [Formula.eval, Term.eval_swapCanon, eq_comm]
  | _, k, hk, .not f, env => by
    simp [Formula.swapCanon, Formula.eval, Formula.eval_swapCanon k hk f env]
  | _, k, hk, .and a b, env => by
    simp [Formula.swapCanon, Formula.eval_mergeAnd, Formula.eval,
      Formula.eval_swapCanon k hk a env, Formula.eval_swapCanon k hk b env]
  | _, k, hk, .ex f, env => by
    simp only [Formula.swapCanon, Formula.eval]
    refine exists_congr fun v => ?_
    rw [Formula.eval_swapCanon (k + 1) (by omega) f (extendEnv v env)]
    have hswap : swapEnv (k + 1) (by omega) (extendEnv v env) = extendEnv v (swapEnv k hk env) := by
      funext ⟨i, hi⟩
      cases i with
      | zero => simp [swapEnv, extendEnv]
      | succ i' =>
        simp only [swapEnv, extendEnv]
        split
        · rename_i h1
          have h1' : (i' == k) = true := beq_iff_eq.mpr (by simp only [beq_iff_eq] at h1; omega)
          simp [h1']
        · split
          · rename_i h1 h2
            have hne : (i' == k) = false := beq_eq_false_iff_ne.mpr (by simp only [beq_iff_eq] at h1; omega)
            have h2' : (i' == k + 1) = true := beq_iff_eq.mpr (by simp only [beq_iff_eq] at h2; omega)
            simp [hne, h2']
          · rename_i h1 h2
            have hne1 : (i' == k) = false := beq_eq_false_iff_ne.mpr (by simp only [beq_iff_eq] at h1; omega)
            have hne2 : (i' == k + 1) = false := beq_eq_false_iff_ne.mpr (by simp only [beq_iff_eq] at h2; omega)
            simp [hne1, hne2]
    rw [hswap]

theorem Formula.usesVarAt_swapCanon_ge :
    ∀ {d : Nat} (j k : Nat) (hjk : k + 2 ≤ j) (hk : k + 1 < d + 1) (f : Formula d),
      (f.swapCanon k hk).usesVarAt j = f.usesVarAt j
  | _, j, k, hjk, hk, .eq a b => by
    simp only [Formula.swapCanon]
    split <;> simp [Formula.usesVarAt, Term.usesVarAt_swapCanon_ge j k hjk hk, Bool.or_comm]
  | _, j, k, hjk, hk, .not f => Formula.usesVarAt_swapCanon_ge j k hjk hk f
  | _, j, k, hjk, hk, .and a b => by
    simp [Formula.swapCanon, Formula.usesVarAt_mergeAnd, Formula.usesVarAt,
      Formula.usesVarAt_swapCanon_ge j k hjk hk a, Formula.usesVarAt_swapCanon_ge j k hjk hk b]
  | _, j, k, hjk, hk, .ex f =>
    Formula.usesVarAt_swapCanon_ge (j + 1) (k + 1) (by omega) (by omega) f

/-! ## 6. Strictly-Smaller Lemmas (`hasAndContra`, `hasTrivialExNotEq`) -/

theorem Formula.exists_smaller_of_hasAndContra :
    ∀ {d : Nat} (f : Formula d), f.hasAndContra = true →
      ∃ g : Formula d, g.size < f.size ∧ ∀ env, g.eval env ↔ f.eval env
  | _, .eq _ _, h => by simp [Formula.hasAndContra] at h
  | _, .not f, h => by
    obtain ⟨g, hsz, hev⟩ := Formula.exists_smaller_of_hasAndContra f h
    exact ⟨.not g, by simp [Formula.size]; omega, fun env => not_congr (hev env)⟩
  | _, .ex f, h => by
    obtain ⟨g, hsz, hev⟩ := Formula.exists_smaller_of_hasAndContra f h
    exact ⟨.ex g, by simp [Formula.size]; omega,
      fun env => exists_congr fun v => hev (extendEnv v env)⟩
  | _, .and a b, h => by
    simp only [Formula.hasAndContra, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | ha) | hb
    · refine ⟨.not (.eq .zero .zero), ?_, fun env => by simp [Formula.eval, Term.eval]⟩
      have := b.size_ge_three; simp [Formula.size, Term.size]; omega
    · refine ⟨.not (.eq .zero .zero), ?_, fun env => by simp [Formula.eval, Term.eval]⟩
      have := a.size_ge_three; simp [Formula.size, Term.size]; omega
    · obtain ⟨a', hsz, hev⟩ := Formula.exists_smaller_of_hasAndContra a ha
      exact ⟨.and a' b, by simp [Formula.size]; omega, fun env => and_congr (hev env) Iff.rfl⟩
    · obtain ⟨b', hsz, hev⟩ := Formula.exists_smaller_of_hasAndContra b hb
      exact ⟨.and a b', by simp [Formula.size]; omega, fun env => and_congr Iff.rfl (hev env)⟩

private theorem term_eval_extend_unused0 {d : Nat} (t : Term (d + 1))
    (h : t.usesVarAt 0 = false) (v1 v2 : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v1 env) = t.eval (extendEnv v2 env) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.usesVarAt] at h
    | succ idx' => rfl
  | succ u ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]

theorem Formula.exists_smaller_of_hasTrivialExNotEq :
    ∀ {d : Nat} (f : Formula d), f.hasTrivialExNotEq = true →
      ∃ g : Formula d, g.size < f.size ∧ ∀ env, g.eval env ↔ f.eval env
  | _, .eq _ _, h => by simp [Formula.hasTrivialExNotEq] at h
  | _, .not f, h => by
    obtain ⟨g, hsz, hev⟩ := Formula.exists_smaller_of_hasTrivialExNotEq f h
    exact ⟨.not g, by simp [Formula.size]; omega, fun env => not_congr (hev env)⟩
  | _, .and a b, h => by
    simp only [Formula.hasTrivialExNotEq, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨a', hsz, hev⟩ := Formula.exists_smaller_of_hasTrivialExNotEq a ha
      exact ⟨.and a' b, by simp [Formula.size]; omega, fun env => and_congr (hev env) Iff.rfl⟩
    · obtain ⟨b', hsz, hev⟩ := Formula.exists_smaller_of_hasTrivialExNotEq b hb
      exact ⟨.and a b', by simp [Formula.size]; omega, fun env => and_congr Iff.rfl (hev env)⟩
  | _, .ex f, h => by
    simp only [Formula.hasTrivialExNotEq, Bool.or_eq_true] at h
    rcases h with htriv | hf
    · cases f with
      | not inner =>
        cases inner with
        | eq a b =>
          simp only [Formula.isTrivialExNotEq, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true'] at htriv
          refine ⟨.eq .zero .zero, ?_, fun env => ?_⟩
          · have := term_size_ge_one a; have := term_size_ge_one b
            simp [Formula.size, Term.size]; omega
          · simp only [Formula.eval, Term.eval, true_iff]
            rcases htriv with ⟨ha0, hb⟩ | ⟨hb0, ha⟩
            · cases a with
              | var i =>
                rcases i with ⟨idx, hidx⟩
                cases idx with
                | zero =>
                  refine ⟨b.eval (extendEnv 0 env) + 1, ?_⟩
                  intro heq
                  simp only [Term.eval, extendEnv] at heq
                  rw [term_eval_extend_unused0 b hb (b.eval (extendEnv 0 env) + 1) 0 env] at heq
                  omega
                | succ _ => simp [Term.isVar0] at ha0
              | _ => simp [Term.isVar0] at ha0
            · cases b with
              | var i =>
                rcases i with ⟨idx, hidx⟩
                cases idx with
                | zero =>
                  refine ⟨a.eval (extendEnv 0 env) + 1, ?_⟩
                  intro heq
                  simp only [Term.eval, extendEnv] at heq
                  rw [term_eval_extend_unused0 a ha (a.eval (extendEnv 0 env) + 1) 0 env] at heq
                  omega
                | succ _ => simp [Term.isVar0] at hb0
              | _ => simp [Term.isVar0] at hb0
        | _ => simp [Formula.isTrivialExNotEq] at htriv
      | _ => simp [Formula.isTrivialExNotEq] at htriv
    · obtain ⟨g, hsz, hev⟩ := Formula.exists_smaller_of_hasTrivialExNotEq f hf
      exact ⟨.ex g, by simp [Formula.size]; omega,
        fun env => exists_congr fun v => hev (extendEnv v env)⟩

/-! ## 7. Term Re-Association & Chain-Sorting (`Term.dfsLexLt`) -/

private theorem lsw_swap_lt (a b1 b2 : Nat) (h : b1 < a) :
    b1 * (1 + a + b2) + a * b2 < a * (1 + b1 + b2) + b1 * b2 := by
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm b1 a]; omega

private theorem lsw_swap_eq (a b1 b2 : Nat) (h : b1 = a) :
    b1 * (1 + a + b2) + a * b2 = a * (1 + b1 + b2) + b1 * b2 := by
  subst h; simp only [Nat.mul_add, Nat.mul_one]

private theorem lsw_swap_flip_lt (a b1 b2 : Nat) (h : b1 < a) :
    b1 * (1 + b2 + a) + b2 * a < a * (1 + b1 + b2) + b1 * b2 := by
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm b1 a, Nat.mul_comm b2 a]; omega

private theorem lsw_swap_flip_eq (a b1 b2 : Nat) (h : b1 = a) :
    b1 * (1 + b2 + a) + b2 * a = a * (1 + b1 + b2) + b1 * b2 := by
  subst h; simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm b2 b1]; omega

theorem Term.exists_smaller_dfsLex_of_hasLeftAssoc :
    ∀ {d : Nat} (t : Term d), t.inPruned = true → t.hasLeftAssoc = true →
      ∃ t' : Term d, t'.size = t.size ∧ t'.inPruned = true ∧
        t'.dfsAssocWeight < t.dfsAssocWeight ∧
        (∀ env, t'.eval env = t.eval env) ∧
        (∀ j, t'.usesVarAt j = t.usesVarAt j) ∧
        t'.isZero = t.isZero ∧ t'.isSucc = t.isSucc ∧ t'.isOne = t.isOne
  | _, .zero, _, h | _, .var _, _, h => by simp [Term.hasLeftAssoc] at h
  | _, .succ u, hin, h => by
    obtain ⟨u', hsz, huin, haw, hev, huse, huz, _, _⟩ :=
      Term.exists_smaller_dfsLex_of_hasLeftAssoc u hin h
    refine ⟨.succ u', by simp [Term.size, hsz], huin, haw,
      fun env => by simp [Term.eval, hev env], huse, rfl, rfl, ?_⟩
    cases u <;> cases u' <;> simp [Term.isZero, Term.isOne] at huz ⊢
  | _, .add a b, hin, h => by
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hin
    rcases hin with ⟨⟨⟨⟨⟨⟨haz, hbz⟩, has⟩, hbs⟩, hord⟩, hain⟩, hbin⟩
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Term.hasLeftAssoc, Bool.or_eq_true] at h
    rcases h with (his | ha_la) | hb_la
    · cases a with
      | add a1 a2 =>
        simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hain
        rcases hain with ⟨⟨⟨⟨⟨⟨ha1z, ha2z⟩, ha1s⟩, ha2s⟩, _⟩, ha1in⟩, ha2in⟩
        have ha1p := term_size_ge_one a1
        have ha2p := term_size_ge_one a2
        have hlt2b : a2.size < b.size := by simp [Term.size] at hle; omega
        have hlt1 : a1.size < (Term.add a2 b).size := by simp [Term.size] at hle ⊢; omega
        refine ⟨.add a1 (.add a2 b), by simp [Term.size]; omega, ?_, ?_,
          fun env => by simp [Term.eval, Nat.add_assoc],
          fun j => by simp [Term.usesVarAt, Bool.or_assoc], rfl, rfl, rfl⟩
        · simp only [Term.inPruned, Bool.and_eq_true, Bool.not_eq_true',
            ha1z, ha2z, hbz, ha1s, ha2s, hbs, ha1in, ha2in, hbin, and_true, true_and]
          exact ⟨⟨⟨rfl, rfl⟩, by simp [Term.chainOrdOk, hlt1]⟩, by simp [Term.chainOrdOk, hlt2b]⟩
        · simp [Term.dfsAssocWeight, Term.size]; omega
      | _ => simp [Term.isAdd] at his
    · obtain ⟨a', hsz, ha'in, haw, hev, huse, ha'z, ha's, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasLeftAssoc a hain ha_la
      by_cases hlt : a'.size < b.size
      · refine ⟨.add a' b, by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha's, has, hbs, hlt, ha'in, hbin],
          by simp [Term.dfsAssocWeight, hsz]; omega,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a'.size = b.size := by omega
        cases hcmp : a'.cmp b with
        | lt | eq =>
          refine ⟨.add a' b, by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha's, has, hbs, hseq, hcmp, ha'in, hbin],
            by simp [Term.dfsAssocWeight, hsz]; omega,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a' b hcmp
          refine ⟨.add b a', by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha's, has, hbs, hseq, hba, ha'in, hbin],
            by simp [Term.dfsAssocWeight, hsz, hseq]; omega,
            fun env => by simp [Term.eval, hev env, Nat.add_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
    · obtain ⟨b', hsz, hb'in, haw, hev, huse, hb'z, hb's, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasLeftAssoc b hbin hb_la
      by_cases hlt : a.size < b'.size
      · refine ⟨.add a b', by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, has, hb's, hbs, hlt, hain, hb'in],
          by simp [Term.dfsAssocWeight]; omega,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a.size = b'.size := by omega
        cases hcmp : a.cmp b' with
        | lt | eq =>
          refine ⟨.add a b', by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, has, hb's, hbs, hseq, hcmp, hain, hb'in],
            by simp [Term.dfsAssocWeight]; omega,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a b' hcmp
          refine ⟨.add b' a, by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, has, hb's, hbs, hseq, hba, hain, hb'in],
            by simp [Term.dfsAssocWeight, hseq]; omega,
            fun env => by simp [Term.eval, hev env, Nat.add_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
  | _, .mul a b, hin, h => by
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hin
    rcases hin with ⟨⟨⟨⟨⟨⟨haz, hbz⟩, ha1⟩, hb1⟩, hord⟩, hain⟩, hbin⟩
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Term.hasLeftAssoc, Bool.or_eq_true] at h
    rcases h with (his | ha_la) | hb_la
    · cases a with
      | mul a1 a2 =>
        simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hain
        rcases hain with ⟨⟨⟨⟨⟨⟨ha1z, ha2z⟩, ha11⟩, ha21⟩, _⟩, ha1in⟩, ha2in⟩
        have ha1p := term_size_ge_one a1
        have ha2p := term_size_ge_one a2
        have hlt2b : a2.size < b.size := by simp [Term.size] at hle; omega
        have hlt1 : a1.size < (Term.mul a2 b).size := by simp [Term.size] at hle ⊢; omega
        refine ⟨.mul a1 (.mul a2 b), by simp [Term.size]; omega, ?_, ?_,
          fun env => by simp [Term.eval, Nat.mul_assoc],
          fun j => by simp [Term.usesVarAt, Bool.or_assoc], rfl, rfl, rfl⟩
        · simp only [Term.inPruned, Bool.and_eq_true, Bool.not_eq_true',
            ha1z, ha2z, hbz, ha11, ha21, hb1, ha1in, ha2in, hbin, and_true, true_and]
          exact ⟨⟨⟨rfl, rfl⟩, by simp [Term.chainOrdOk, hlt1]⟩, by simp [Term.chainOrdOk, hlt2b]⟩
        · simp [Term.dfsAssocWeight, Term.size]; omega
      | _ => simp [Term.isMul] at his
    · obtain ⟨a', hsz, ha'in, haw, hev, huse, ha'z, _, ha'1⟩ :=
        Term.exists_smaller_dfsLex_of_hasLeftAssoc a hain ha_la
      by_cases hlt : a'.size < b.size
      · refine ⟨.mul a' b, by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha'1, ha1, hb1, hlt, ha'in, hbin],
          by simp [Term.dfsAssocWeight, hsz]; omega,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a'.size = b.size := by omega
        cases hcmp : a'.cmp b with
        | lt | eq =>
          refine ⟨.mul a' b, by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha'1, ha1, hb1, hseq, hcmp, ha'in, hbin],
            by simp [Term.dfsAssocWeight, hsz]; omega,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a' b hcmp
          refine ⟨.mul b a', by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha'1, ha1, hb1, hseq, hba, ha'in, hbin],
            by simp [Term.dfsAssocWeight, hsz, hseq]; omega,
            fun env => by simp [Term.eval, hev env, Nat.mul_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
    · obtain ⟨b', hsz, hb'in, haw, hev, huse, hb'z, _, hb'1⟩ :=
        Term.exists_smaller_dfsLex_of_hasLeftAssoc b hbin hb_la
      by_cases hlt : a.size < b'.size
      · refine ⟨.mul a b', by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, ha1, hb'1, hb1, hlt, hain, hb'in],
          by simp [Term.dfsAssocWeight]; omega,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a.size = b'.size := by omega
        cases hcmp : a.cmp b' with
        | lt | eq =>
          refine ⟨.mul a b', by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, ha1, hb'1, hb1, hseq, hcmp, hain, hb'in],
            by simp [Term.dfsAssocWeight]; omega,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a b' hcmp
          refine ⟨.mul b' a, by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, ha1, hb'1, hb1, hseq, hba, hain, hb'in],
            by simp [Term.dfsAssocWeight, hseq]; omega,
            fun env => by simp [Term.eval, hev env, Nat.mul_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩

private theorem term_dfsLex_add_left {d : Nat} {a a' b : Term d}
    (hsz : a'.size = a.size) (h : a'.dfsLexLt a) :
    (Term.add a' b).dfsLexLt (Term.add a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight, hsz]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, e1],
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz]; omega)⟩
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, e1],
      Or.inr ⟨by simp [Term.dfsLeftSizeWeight, hsz, e2], by simp [Term.cmp, h3]⟩⟩

private theorem term_dfsLex_add_right {d : Nat} {a b b' : Term d}
    (hsz : b'.size = b.size) (h : b'.dfsLexLt b) :
    (Term.add a b').dfsLexLt (Term.add a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, e1],
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz]; omega)⟩
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, e1],
      Or.inr ⟨by simp [Term.dfsLeftSizeWeight, hsz, e2], by simp [Term.cmp, Term.cmp_refl, h3]⟩⟩

private theorem term_dfsLex_mul_left {d : Nat} {a a' b : Term d}
    (hsz : a'.size = a.size) (h : a'.dfsLexLt a) :
    (Term.mul a' b).dfsLexLt (Term.mul a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight, hsz]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, e1],
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz]; omega)⟩
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, e1],
      Or.inr ⟨by simp [Term.dfsLeftSizeWeight, hsz, e2], by simp [Term.cmp, h3]⟩⟩

private theorem term_dfsLex_mul_right {d : Nat} {a b b' : Term d}
    (hsz : b'.size = b.size) (h : b'.dfsLexLt b) :
    (Term.mul a b').dfsLexLt (Term.mul a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, e1],
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz]; omega)⟩
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, e1],
      Or.inr ⟨by simp [Term.dfsLeftSizeWeight, hsz, e2], by simp [Term.cmp, Term.cmp_refl, h3]⟩⟩

private theorem term_dfsLex_comm_add_left {d : Nat} {a a' b : Term d}
    (hsz : a'.size = a.size) (hseq : a'.size = b.size) (hba : b.cmp a' = .lt)
    (hord : a.cmp b ≠ .gt) (h : a'.dfsLexLt a) :
    (Term.add b a').dfsLexLt (Term.add a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight, hsz, hseq]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, hseq, e1]; omega,
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz, hseq, Nat.mul_comm]; omega)⟩
  · exfalso
    have hlt : b.cmp a = .lt := Term.cmp_trans b a' a hba h3
    cases hab : a.cmp b with
    | gt => exact hord hab
    | eq => have := Term.cmp_eq_iff a b hab; subst this; exact Term.cmp_irrefl a hlt
    | lt => exact Term.cmp_irrefl a (Term.cmp_trans a b a hab hlt)

private theorem term_dfsLex_comm_add_right {d : Nat} {a b b' : Term d}
    (hsz : b'.size = b.size) (hseq : a.size = b'.size) (hba : b'.cmp a = .lt)
    (h : b'.dfsLexLt b) :
    (Term.add b' a).dfsLexLt (Term.add a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight, hsz, hseq]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, hseq, e1]; omega,
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz, hseq, Nat.mul_comm]; omega)⟩
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, hseq, e1]; omega,
      Or.inr ⟨by simp [Term.dfsLeftSizeWeight, hsz, hseq, e2, Nat.mul_comm]; omega, by simp [Term.cmp, hba]⟩⟩

private theorem term_dfsLex_comm_mul_left {d : Nat} {a a' b : Term d}
    (hsz : a'.size = a.size) (hseq : a'.size = b.size) (hba : b.cmp a' = .lt)
    (hord : a.cmp b ≠ .gt) (h : a'.dfsLexLt a) :
    (Term.mul b a').dfsLexLt (Term.mul a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight, hsz, hseq]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, hseq, e1]; omega,
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz, hseq, Nat.mul_comm]; omega)⟩
  · exfalso
    have hlt : b.cmp a = .lt := Term.cmp_trans b a' a hba h3
    cases hab : a.cmp b with
    | gt => exact hord hab
    | eq => have := Term.cmp_eq_iff a b hab; subst this; exact Term.cmp_irrefl a hlt
    | lt => exact Term.cmp_irrefl a (Term.cmp_trans a b a hab hlt)

private theorem term_dfsLex_comm_mul_right {d : Nat} {a b b' : Term d}
    (hsz : b'.size = b.size) (hseq : a.size = b'.size) (hba : b'.cmp a = .lt)
    (h : b'.dfsLexLt b) :
    (Term.mul b' a).dfsLexLt (Term.mul a b) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · exact Or.inl (by simp [Term.dfsAssocWeight, hsz, hseq]; omega)
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, hseq, e1]; omega,
      Or.inl (by simp [Term.dfsLeftSizeWeight, hsz, hseq, Nat.mul_comm]; omega)⟩
  · exact Or.inr ⟨by simp [Term.dfsAssocWeight, hsz, hseq, e1]; omega,
      Or.inr ⟨by simp [Term.dfsLeftSizeWeight, hsz, hseq, e2, Nat.mul_comm]; omega, by simp [Term.cmp, hba]⟩⟩

theorem Term.exists_smaller_dfsLex_of_hasUnsortedChain :
    ∀ {d : Nat} (t : Term d), t.inPruned = true → t.hasUnsortedChain = true →
      ∃ t' : Term d, t'.size = t.size ∧ t'.inPruned = true ∧
        t'.dfsLexLt t ∧
        (∀ env, t'.eval env = t.eval env) ∧
        (∀ j, t'.usesVarAt j = t.usesVarAt j) ∧
        t'.isZero = t.isZero ∧ t'.isSucc = t.isSucc ∧ t'.isOne = t.isOne
  | _, .zero, _, h | _, .var _, _, h => by simp [Term.hasUnsortedChain] at h
  | _, .succ u, hin, h => by
    obtain ⟨u', hsz, huin, hlt, hev, huse, huz, _, _⟩ :=
      Term.exists_smaller_dfsLex_of_hasUnsortedChain u hin h
    refine ⟨.succ u', by simp [Term.size, hsz], huin, ?_,
      fun env => by simp [Term.eval, hev env], huse, rfl, rfl, ?_⟩
    · rcases hlt with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e1, Or.inl h2⟩
      · exact Or.inr ⟨e1, Or.inr ⟨e2, h3⟩⟩
    · cases u <;> cases u' <;> simp [Term.isZero, Term.isOne] at huz ⊢
  | _, .add a b, hin, h => by
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hin
    rcases hin with ⟨⟨⟨⟨⟨⟨haz, hbz⟩, has⟩, hbs⟩, hord⟩, hain⟩, hbin⟩
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Term.hasUnsortedChain, Bool.or_eq_true] at h
    rcases h with (ha_u | hb_u) | hchain
    · obtain ⟨a', hsz, ha'in, hlt_a, hev, huse, ha'z, ha's, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasUnsortedChain a hain ha_u
      by_cases hlt : a'.size < b.size
      · exact ⟨.add a' b, by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha's, has, hbs, hlt, ha'in, hbin],
          term_dfsLex_add_left hsz hlt_a,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a'.size = b.size := by omega
        have hord_cmp : a.cmp b ≠ .gt := by
          rcases hord with h1 | ⟨_, h2⟩
          · omega
          · exact h2
        cases hcmp : a'.cmp b with
        | lt | eq =>
          exact ⟨.add a' b, by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha's, has, hbs, hseq, hcmp, ha'in, hbin],
            term_dfsLex_add_left hsz hlt_a,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a' b hcmp
          exact ⟨.add b a', by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha's, has, hbs, hseq, hba, ha'in, hbin],
            term_dfsLex_comm_add_left hsz hseq hba hord_cmp hlt_a,
            fun env => by simp [Term.eval, hev env, Nat.add_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
    · obtain ⟨b', hsz, hb'in, hlt_b, hev, huse, hb'z, hb's, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasUnsortedChain b hbin hb_u
      by_cases hlt : a.size < b'.size
      · exact ⟨.add a b', by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, has, hb's, hbs, hlt, hain, hb'in],
          term_dfsLex_add_right hsz hlt_b,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a.size = b'.size := by omega
        cases hcmp : a.cmp b' with
        | lt | eq =>
          exact ⟨.add a b', by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, has, hb's, hbs, hseq, hcmp, hain, hb'in],
            term_dfsLex_add_right hsz hlt_b,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a b' hcmp
          exact ⟨.add b' a, by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, has, hb's, hbs, hseq, hba, hain, hb'in],
            term_dfsLex_comm_add_right hsz hseq hba hlt_b,
            fun env => by simp [Term.eval, hev env, Nat.add_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
    · cases b with
      | add b1 b2 =>
        simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hbin
        rcases hbin with ⟨⟨⟨⟨⟨⟨hb1z, hb2z⟩, hb1s⟩, hb2s⟩, _⟩, hb1in⟩, hb2in⟩
        simp only [Term.chainOrdOk, Bool.not_eq_true', Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
          bne_eq_false_iff_eq] at hchain
        have hinv : b1.size < a.size ∨ (b1.size = a.size ∧ b1.cmp a = .lt) := by
          rcases hchain with ⟨hnlt, h2⟩
          by_cases hlt : b1.size < a.size
          · exact Or.inl hlt
          · have hseq : a.size = b1.size := by omega
            rcases h2 with hne | hgt
            · exact absurd hseq hne
            · exact Or.inr ⟨hseq.symm, Term.cmp_gt_iff_lt a b1 hgt⟩
        have ha_p := term_size_ge_one a
        have hb2_p := term_size_ge_one b2
        have hlt_b1 : b1.size < 1 + a.size + b2.size := by rcases hinv with h1 | ⟨h1, _⟩ <;> omega
        by_cases hac : a.chainOrdOk b2 = true
        · refine ⟨.add b1 (.add a b2), by simp [Term.size]; omega, ?_, ?_,
            fun env => by simp [Term.eval]; omega,
            fun j => by simp only [Term.usesVarAt]; cases a.usesVarAt j <;> cases b1.usesVarAt j <;> cases b2.usesVarAt j <;> rfl,
            rfl, rfl, rfl⟩
          · simp only [Term.inPruned, Bool.and_eq_true, Bool.not_eq_true',
              hb1z, haz, hb2z, hb1s, has, hb2s, hb1in, hain, hb2in, hac, and_true, true_and]
            exact ⟨⟨rfl, rfl⟩, by simp [Term.chainOrdOk, Term.size, hlt_b1]⟩
          · have haw : (Term.add b1 (.add a b2)).dfsAssocWeight = (Term.add a (.add b1 b2)).dfsAssocWeight := by
              simp [Term.dfsAssocWeight]; omega
            rcases hinv with hszlt | ⟨hszeq, hcmp⟩
            · refine Or.inr ⟨haw, Or.inl ?_⟩
              simp only [Term.dfsLeftSizeWeight, Term.size]
              have := lsw_swap_lt a.size b1.size b2.size hszlt; omega
            · refine Or.inr ⟨haw, Or.inr ⟨?_, by simp [Term.cmp, hcmp]⟩⟩
              simp only [Term.dfsLeftSizeWeight, Term.size]
              have := lsw_swap_eq a.size b1.size b2.size hszeq; omega
        · have hca : b2.chainOrdOk a = true := by
            simp only [Term.chainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
              Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
              bne_eq_false_iff_eq] at hac
            simp only [Term.chainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
              Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
            rcases hac with ⟨hnlt, h2⟩
            by_cases hlt : b2.size < a.size
            · exact Or.inl hlt
            · have hseq : a.size = b2.size := by omega
              rcases h2 with hne | hgt
              · exact absurd hseq hne
              · exact Or.inr ⟨hseq.symm, by rw [Term.cmp_gt_iff_lt a b2 hgt]; decide⟩
          refine ⟨.add b1 (.add b2 a), by simp [Term.size]; omega, ?_, ?_,
            fun env => by simp [Term.eval]; omega,
            fun j => by simp only [Term.usesVarAt]; cases a.usesVarAt j <;> cases b1.usesVarAt j <;> cases b2.usesVarAt j <;> rfl,
            rfl, rfl, rfl⟩
          · simp only [Term.inPruned, Bool.and_eq_true, Bool.not_eq_true',
              hb1z, haz, hb2z, hb1s, has, hb2s, hb1in, hain, hb2in, hca, and_true, true_and]
            exact ⟨⟨rfl, rfl⟩, by simp [Term.chainOrdOk, Term.size, show b1.size < 1 + b2.size + a.size by omega]⟩
          · by_cases hb2lt : b2.size < a.size
            · exact Or.inl (by simp [Term.dfsAssocWeight]; omega)
            · have hb2eq : b2.size = a.size := by
                simp only [Term.chainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                  decide_eq_false_iff_not] at hac
                omega
              have haw : (Term.add b1 (.add b2 a)).dfsAssocWeight = (Term.add a (.add b1 b2)).dfsAssocWeight := by
                simp [Term.dfsAssocWeight, hb2eq]; omega
              rcases hinv with hszlt | ⟨hszeq, hcmp⟩
              · refine Or.inr ⟨haw, Or.inl ?_⟩
                simp only [Term.dfsLeftSizeWeight, Term.size]
                have := lsw_swap_flip_lt a.size b1.size b2.size hszlt; omega
              · refine Or.inr ⟨haw, Or.inr ⟨?_, by simp [Term.cmp, hcmp]⟩⟩
                simp only [Term.dfsLeftSizeWeight, Term.size]
                have := lsw_swap_flip_eq a.size b1.size b2.size hszeq; omega
      | zero | var _ | succ _ | mul _ _ => simp at hchain
  | _, .mul a b, hin, h => by
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hin
    rcases hin with ⟨⟨⟨⟨⟨⟨haz, hbz⟩, ha1⟩, hb1⟩, hord⟩, hain⟩, hbin⟩
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    simp only [Term.hasUnsortedChain, Bool.or_eq_true] at h
    rcases h with (ha_u | hb_u) | hchain
    · obtain ⟨a', hsz, ha'in, hlt_a, hev, huse, ha'z, _, ha'1⟩ :=
        Term.exists_smaller_dfsLex_of_hasUnsortedChain a hain ha_u
      by_cases hlt : a'.size < b.size
      · exact ⟨.mul a' b, by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha'1, ha1, hb1, hlt, ha'in, hbin],
          term_dfsLex_mul_left hsz hlt_a,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a'.size = b.size := by omega
        have hord_cmp : a.cmp b ≠ .gt := by
          rcases hord with h1 | ⟨_, h2⟩
          · omega
          · exact h2
        cases hcmp : a'.cmp b with
        | lt | eq =>
          exact ⟨.mul a' b, by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha'1, ha1, hb1, hseq, hcmp, ha'in, hbin],
            term_dfsLex_mul_left hsz hlt_a,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a' b hcmp
          exact ⟨.mul b a', by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, ha'z, haz, hbz, ha'1, ha1, hb1, hseq, hba, ha'in, hbin],
            term_dfsLex_comm_mul_left hsz hseq hba hord_cmp hlt_a,
            fun env => by simp [Term.eval, hev env, Nat.mul_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
    · obtain ⟨b', hsz, hb'in, hlt_b, hev, huse, hb'z, _, hb'1⟩ :=
        Term.exists_smaller_dfsLex_of_hasUnsortedChain b hbin hb_u
      by_cases hlt : a.size < b'.size
      · exact ⟨.mul a b', by simp [Term.size, hsz],
          by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, ha1, hb'1, hb1, hlt, hain, hb'in],
          term_dfsLex_mul_right hsz hlt_b,
          fun env => by simp [Term.eval, hev env],
          fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
      · have hseq : a.size = b'.size := by omega
        cases hcmp : a.cmp b' with
        | lt | eq =>
          exact ⟨.mul a b', by simp [Term.size, hsz],
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, ha1, hb'1, hb1, hseq, hcmp, hain, hb'in],
            term_dfsLex_mul_right hsz hlt_b,
            fun env => by simp [Term.eval, hev env],
            fun j => by simp [Term.usesVarAt, huse j], rfl, rfl, rfl⟩
        | gt =>
          have hba := Term.cmp_gt_iff_lt a b' hcmp
          exact ⟨.mul b' a, by simp [Term.size, hsz]; omega,
            by simp [Term.inPruned, Term.chainOrdOk, haz, hb'z, hbz, ha1, hb'1, hb1, hseq, hba, hain, hb'in],
            term_dfsLex_comm_mul_right hsz hseq hba hlt_b,
            fun env => by simp [Term.eval, hev env, Nat.mul_comm],
            fun j => by simp [Term.usesVarAt, huse j, Bool.or_comm], rfl, rfl, rfl⟩
    · cases b with
      | mul b1 b2 =>
        simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hbin
        rcases hbin with ⟨⟨⟨⟨⟨⟨hb1z, hb2z⟩, hb11⟩, hb21⟩, _⟩, hb1in⟩, hb2in⟩
        simp only [Term.chainOrdOk, Bool.not_eq_true', Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
          bne_eq_false_iff_eq] at hchain
        have hinv : b1.size < a.size ∨ (b1.size = a.size ∧ b1.cmp a = .lt) := by
          rcases hchain with ⟨hnlt, h2⟩
          by_cases hlt : b1.size < a.size
          · exact Or.inl hlt
          · have hseq : a.size = b1.size := by omega
            rcases h2 with hne | hgt
            · exact absurd hseq hne
            · exact Or.inr ⟨hseq.symm, Term.cmp_gt_iff_lt a b1 hgt⟩
        have ha_p := term_size_ge_one a
        have hb2_p := term_size_ge_one b2
        have hlt_b1 : b1.size < 1 + a.size + b2.size := by rcases hinv with h1 | ⟨h1, _⟩ <;> omega
        by_cases hac : a.chainOrdOk b2 = true
        · refine ⟨.mul b1 (.mul a b2), by simp [Term.size]; omega, ?_, ?_,
            fun env => by simp [Term.eval, Nat.mul_left_comm],
            fun j => by simp only [Term.usesVarAt]; cases a.usesVarAt j <;> cases b1.usesVarAt j <;> cases b2.usesVarAt j <;> rfl,
            rfl, rfl, rfl⟩
          · simp only [Term.inPruned, Bool.and_eq_true, Bool.not_eq_true',
              hb1z, haz, hb2z, hb11, ha1, hb21, hb1in, hain, hb2in, hac, and_true, true_and]
            exact ⟨⟨rfl, rfl⟩, by simp [Term.chainOrdOk, Term.size, hlt_b1]⟩
          · have haw : (Term.mul b1 (.mul a b2)).dfsAssocWeight = (Term.mul a (.mul b1 b2)).dfsAssocWeight := by
              simp [Term.dfsAssocWeight]; omega
            rcases hinv with hszlt | ⟨hszeq, hcmp⟩
            · refine Or.inr ⟨haw, Or.inl ?_⟩
              simp only [Term.dfsLeftSizeWeight, Term.size]
              have := lsw_swap_lt a.size b1.size b2.size hszlt; omega
            · refine Or.inr ⟨haw, Or.inr ⟨?_, by simp [Term.cmp, hcmp]⟩⟩
              simp only [Term.dfsLeftSizeWeight, Term.size]
              have := lsw_swap_eq a.size b1.size b2.size hszeq; omega
        · have hca : b2.chainOrdOk a = true := by
            simp only [Term.chainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
              Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
              bne_eq_false_iff_eq] at hac
            simp only [Term.chainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
              Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
            rcases hac with ⟨hnlt, h2⟩
            by_cases hlt : b2.size < a.size
            · exact Or.inl hlt
            · have hseq : a.size = b2.size := by omega
              rcases h2 with hne | hgt
              · exact absurd hseq hne
              · exact Or.inr ⟨hseq.symm, by rw [Term.cmp_gt_iff_lt a b2 hgt]; decide⟩
          refine ⟨.mul b1 (.mul b2 a), by simp [Term.size]; omega, ?_, ?_,
            fun env => by simp only [Term.eval]; rw [Nat.mul_comm (b2.eval env), Nat.mul_left_comm],
            fun j => by simp only [Term.usesVarAt]; cases a.usesVarAt j <;> cases b1.usesVarAt j <;> cases b2.usesVarAt j <;> rfl,
            rfl, rfl, rfl⟩
          · simp only [Term.inPruned, Bool.and_eq_true, Bool.not_eq_true',
              hb1z, haz, hb2z, hb11, ha1, hb21, hb1in, hain, hb2in, hca, and_true, true_and]
            exact ⟨⟨rfl, rfl⟩, by simp [Term.chainOrdOk, Term.size, show b1.size < 1 + b2.size + a.size by omega]⟩
          · by_cases hb2lt : b2.size < a.size
            · exact Or.inl (by simp [Term.dfsAssocWeight]; omega)
            · have hb2eq : b2.size = a.size := by
                simp only [Term.chainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                  decide_eq_false_iff_not] at hac
                omega
              have haw : (Term.mul b1 (.mul b2 a)).dfsAssocWeight = (Term.mul a (.mul b1 b2)).dfsAssocWeight := by
                simp [Term.dfsAssocWeight, hb2eq]; omega
              rcases hinv with hszlt | ⟨hszeq, hcmp⟩
              · refine Or.inr ⟨haw, Or.inl ?_⟩
                simp only [Term.dfsLeftSizeWeight, Term.size]
                have := lsw_swap_flip_lt a.size b1.size b2.size hszlt; omega
              · refine Or.inr ⟨haw, Or.inr ⟨?_, by simp [Term.cmp, hcmp]⟩⟩
                simp only [Term.dfsLeftSizeWeight, Term.size]
                have := lsw_swap_flip_eq a.size b1.size b2.size hszeq; omega
      | zero | var _ | succ _ | add _ _ => simp at hchain

/-! ## 8. Generic Context-Lifting Helpers for `Formula.dfsLexLt` -/

/-- A same-size or strictly-smaller rewrite result on `Formula d` that preserves
    structural metadata needed to lift through enclosing `.not`, `.ex`, and `.and`. -/
def Formula.Better {d : Nat} (f : Formula d) : Prop :=
  (∃ g : Formula d, g.size < f.size ∧ ∀ env, g.eval env ↔ f.eval env) ∨
  (∃ g : Formula d, g.size = f.size ∧ g.inPruned = true ∧ g.dfsLexLt f ∧
    (∀ env, g.eval env ↔ f.eval env) ∧
    (∀ j, g.usesVarAt j = f.usesVarAt j) ∧
    g.isNot = f.isNot ∧ g.isTautZero = f.isTautZero ∧
    (match d, f, g with
     | _ + 1, f', g' => f'.allConjunctsUse0 = true → g'.allConjunctsUse0 = true
     | 0, _, _ => True))

private theorem Formula.better_not {d : Nat} {f : Formula d}
    (hnn : f.isNot = false) (hb : f.Better) : (Formula.not f).Better := by
  rcases hb with ⟨g, hsz, hev⟩ | ⟨g, hsz, hgin, hlt, hev, huse, hisN, _, _⟩
  · exact Or.inl ⟨.not g, by simp [Formula.size]; omega, fun env => not_congr (hev env)⟩
  · refine Or.inr ⟨.not g, by simp [Formula.size, hsz],
      by simp [Formula.inPruned, hisN, hnn, hgin], ?_,
      fun env => not_congr (hev env), huse, rfl, rfl, ?_⟩
    · rcases hlt with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e1, Or.inl h2⟩
      · exact Or.inr ⟨e1, Or.inr ⟨e2, Or.inl h3⟩⟩
      · exact Or.inr ⟨e1, Or.inr ⟨e2, Or.inr ⟨e3, h4⟩⟩⟩
    · cases d with
      | zero => trivial
      | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0] at h ⊢; exact h

private theorem Formula.better_ex {d : Nat} {f : Formula (d + 1)}
    (hall : f.allConjunctsUse0 = true) (hb : f.Better) : (Formula.ex f).Better := by
  rcases hb with ⟨g, hsz, hev⟩ | ⟨g, hsz, hgin, hlt, hev, huse, _, _, hall_g⟩
  · exact Or.inl ⟨.ex g, by simp [Formula.size]; omega,
      fun env => exists_congr fun v => hev (extendEnv v env)⟩
  · have hg_all : g.allConjunctsUse0 = true := hall_g hall
    have hg_u0 := Formula.allConjunctsUse0_imp_usesVarAt0 g hg_all
    have hg_nsp := Formula.allConjunctsUse0_imp_not_isSplittableAnd g hg_all
    refine Or.inr ⟨.ex g, by simp [Formula.size, hsz],
      by simp [Formula.inPruned, hg_u0, hg_nsp, hgin], ?_,
      fun env => exists_congr fun v => hev (extendEnv v env),
      fun j => huse (j + 1), rfl, rfl, ?_⟩
    · rcases hlt with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
      · exact Or.inl (by simp [Formula.exBodySize, hsz]; omega)
      · exact Or.inr ⟨by simp [Formula.exBodySize, hsz, e1], Or.inl h2⟩
      · exact Or.inr ⟨by simp [Formula.exBodySize, hsz, e1], Or.inr ⟨e2, Or.inl h3⟩⟩
      · exact Or.inr ⟨by simp [Formula.exBodySize, hsz, e1], Or.inr ⟨e2, Or.inr ⟨e3, h4⟩⟩⟩
    · cases d with
      | zero => trivial
      | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 1] at h ⊢; exact h

private theorem Formula.better_and_left {d : Nat} {a b : Formula d}
    (hbin : b.inPruned = true) (hna : a.isTautZero = false) (hnb : b.isTautZero = false)
    (hord : a.andChainOrdOk b = true) (hb : a.Better) : (Formula.and a b).Better := by
  rcases hb with ⟨a', hsz, hev⟩ | ⟨a', hsz, ha'in, hlt_a, hev, huse, _, ha'tz, hall_a⟩
  · exact Or.inl ⟨.and a' b, by simp [Formula.size]; omega, fun env => and_congr (hev env) Iff.rfl⟩
  · simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq] at hord
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    by_cases hlt : a'.size < b.size
    · refine Or.inr ⟨.and a' b, by simp [Formula.size, hsz],
        by simp [Formula.inPruned, Formula.andChainOrdOk, ha'tz, hna, hnb, hlt, ha'in, hbin], ?_,
        fun env => and_congr (hev env) Iff.rfl,
        fun j => by simp [Formula.usesVarAt, huse j], rfl, rfl, ?_⟩
      · rcases hlt_a with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
        · exact Or.inl (by simp [Formula.exBodySize]; omega)
        · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inl (by simp [Formula.dfsAssocWeight, hsz]; omega)⟩
        · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, e2],
            Or.inl (by simp [Formula.dfsLeftSizeWeight, hsz]; omega)⟩⟩
        · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, e2],
            Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, hsz, e3], by simp [Formula.cmp, h4]⟩⟩⟩
      · cases d with
        | zero => trivial
        | succ d' =>
          intro h; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h ⊢
          exact ⟨hall_a h.1, h.2⟩
    · have hseq : a'.size = b.size := by omega
      have hab_lt : a.cmp b = .lt := by
        rcases hord with h1 | ⟨_, h2⟩
        · omega
        · exact h2
      rcases Formula.cmp_trichotomy a' b with rfl | hlt_ab | hlt_ba
      · exact Or.inl ⟨a', by have := a'.size_ge_three; simp [Formula.size, hsz]; omega,
          fun env => by simp only [Formula.eval]; rw [hev env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
      · refine Or.inr ⟨.and a' b, by simp [Formula.size, hsz],
          by simp [Formula.inPruned, Formula.andChainOrdOk, ha'tz, hna, hnb, hseq, hlt_ab, ha'in, hbin], ?_,
          fun env => and_congr (hev env) Iff.rfl,
          fun j => by simp [Formula.usesVarAt, huse j], rfl, rfl, ?_⟩
        · rcases hlt_a with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
          · exact Or.inl (by simp [Formula.exBodySize]; omega)
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inl (by simp [Formula.dfsAssocWeight, hsz]; omega)⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, e2],
              Or.inl (by simp [Formula.dfsLeftSizeWeight, hsz]; omega)⟩⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, e2],
              Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, hsz, e3], by simp [Formula.cmp, h4]⟩⟩⟩
        · cases d with
          | zero => trivial
          | succ d' =>
            intro h; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h ⊢
            exact ⟨hall_a h.1, h.2⟩
      · refine Or.inr ⟨.and b a', by simp [Formula.size, hsz]; omega,
          by simp [Formula.inPruned, Formula.andChainOrdOk, ha'tz, hna, hnb, hseq, hlt_ba, ha'in, hbin], ?_,
          fun env => by simp only [Formula.eval]; rw [hev env]; exact and_comm,
          fun j => by simp [Formula.usesVarAt, huse j, Bool.or_comm], rfl, rfl, ?_⟩
        · rcases hlt_a with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
          · exact Or.inl (by simp [Formula.exBodySize]; omega)
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1]; omega, Or.inl (by simp [Formula.dfsAssocWeight, hsz, hseq]; omega)⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1]; omega, Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, hseq, e2]; omega,
              Or.inl (by simp [Formula.dfsLeftSizeWeight, hsz, hseq, Nat.mul_comm]; omega)⟩⟩
          · exfalso
            exact Formula.cmp_irrefl a (Formula.cmp_trans a b a hab_lt (Formula.cmp_trans b a' a hlt_ba h4))
        · cases d with
          | zero => trivial
          | succ d' =>
            intro h; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h ⊢
            exact ⟨h.2, hall_a h.1⟩

private theorem Formula.better_and_right {d : Nat} {a b : Formula d}
    (hain : a.inPruned = true) (hna : a.isTautZero = false) (hnb : b.isTautZero = false)
    (hord : a.andChainOrdOk b = true) (hb : b.Better) : (Formula.and a b).Better := by
  rcases hb with ⟨b', hsz, hev⟩ | ⟨b', hsz, hb'in, hlt_b, hev, huse, _, hb'tz, hall_b⟩
  · exact Or.inl ⟨.and a b', by simp [Formula.size]; omega, fun env => and_congr Iff.rfl (hev env)⟩
  · simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq] at hord
    have hle : a.size ≤ b.size := by rcases hord with h1 | ⟨h1, _⟩ <;> omega
    by_cases hlt : a.size < b'.size
    · refine Or.inr ⟨.and a b', by simp [Formula.size, hsz],
        by simp [Formula.inPruned, Formula.andChainOrdOk, hna, hb'tz, hnb, hlt, hain, hb'in], ?_,
        fun env => and_congr Iff.rfl (hev env),
        fun j => by simp [Formula.usesVarAt, huse j], rfl, rfl, ?_⟩
      · rcases hlt_b with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
        · exact Or.inl (by simp [Formula.exBodySize]; omega)
        · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
        · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, e2],
            Or.inl (by simp [Formula.dfsLeftSizeWeight, hsz]; omega)⟩⟩
        · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, e2],
            Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, hsz, e3], by simp [Formula.cmp, Formula.cmp_refl, h4]⟩⟩⟩
      · cases d with
        | zero => trivial
        | succ d' =>
          intro h; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, hall_b h.2⟩
    · have hseq : a.size = b'.size := by omega
      rcases Formula.cmp_trichotomy a b' with rfl | hlt_ab | hlt_ba
      · exact Or.inl ⟨a, by have := a.size_ge_three; simp [Formula.size, hsz]; omega,
          fun env => by simp only [Formula.eval]; rw [← hev env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
      · refine Or.inr ⟨.and a b', by simp [Formula.size, hsz],
          by simp [Formula.inPruned, Formula.andChainOrdOk, hna, hb'tz, hnb, hseq, hlt_ab, hain, hb'in], ?_,
          fun env => and_congr Iff.rfl (hev env),
          fun j => by simp [Formula.usesVarAt, huse j], rfl, rfl, ?_⟩
        · rcases hlt_b with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
          · exact Or.inl (by simp [Formula.exBodySize]; omega)
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, e2],
              Or.inl (by simp [Formula.dfsLeftSizeWeight, hsz]; omega)⟩⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1], Or.inr ⟨by simp [Formula.dfsAssocWeight, e2],
              Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, hsz, e3], by simp [Formula.cmp, Formula.cmp_refl, h4]⟩⟩⟩
        · cases d with
          | zero => trivial
          | succ d' =>
            intro h; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, hall_b h.2⟩
      · refine Or.inr ⟨.and b' a, by simp [Formula.size, hsz]; omega,
          by simp [Formula.inPruned, Formula.andChainOrdOk, hna, hb'tz, hnb, hseq, hlt_ba, hain, hb'in], ?_,
          fun env => by simp only [Formula.eval]; rw [hev env]; exact and_comm,
          fun j => by simp [Formula.usesVarAt, huse j, Bool.or_comm], rfl, rfl, ?_⟩
        · rcases hlt_b with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
          · exact Or.inl (by simp [Formula.exBodySize]; omega)
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1]; omega, Or.inl (by simp [Formula.dfsAssocWeight, hsz, hseq]; omega)⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1]; omega, Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, hseq, e2]; omega,
              Or.inl (by simp [Formula.dfsLeftSizeWeight, hsz, hseq, Nat.mul_comm]; omega)⟩⟩
          · exact Or.inr ⟨by simp [Formula.exBodySize, e1]; omega, Or.inr ⟨by simp [Formula.dfsAssocWeight, hsz, hseq, e2]; omega,
              Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, hsz, hseq, e3]; omega, by simp [Formula.cmp, hlt_ba]⟩⟩⟩
        · cases d with
          | zero => trivial
          | succ d' =>
            intro h; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at h ⊢
            exact ⟨hall_b h.2, h.1⟩

private theorem Formula.better_eq_left {d : Nat} {a a' b : Term d}
    (hbin : b.inPruned = true)
    (hord : ((a.isZero && b.isZero) || a.size < b.size || (a.size == b.size && a.cmp b == .lt)) = true)
    (hsz : a'.size = a.size) (ha'in : a'.inPruned = true) (hlt_a : a'.dfsLexLt a)
    (hev : ∀ env, a'.eval env = a.eval env) (huse : ∀ j, a'.usesVarAt j = a.usesVarAt j)
    (ha'z : a'.isZero = a.isZero) (hge5 : 5 ≤ a.size + b.size) :
    (Formula.eq a b).Better := by
  have hle : a.size ≤ b.size := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
    rcases hord with (⟨hz1, hz2⟩ | h1) | ⟨h1, _⟩
    · cases a <;> cases b <;> simp [Term.isZero, Term.size] at hz1 hz2 ⊢
    · omega
    · omega
  by_cases hlt : a'.size < b.size
  · refine Or.inr ⟨.eq a' b, by simp [Formula.size, hsz],
      by simp [Formula.inPruned, hlt, ha'in, hbin], ?_,
      fun env => by simp [Formula.eval, hev env],
      fun j => by simp [Formula.usesVarAt, huse j], rfl,
      by cases a <;> cases a' <;> simp [Term.isZero, Formula.isTautZero] at ha'z ⊢, ?_⟩
    · rcases hlt_a with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
      · exact Or.inr ⟨rfl, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inl (by simp [Formula.dfsLeftSizeWeight]; omega)⟩⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, e2], by simp [Formula.cmp, h3]⟩⟩⟩
    · cases d with
      | zero => trivial
      | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0] at h ⊢; exact h
  · have hseq : a'.size = b.size := by omega
    rcases Term.cmp_trichotomy a' b with rfl | hlt_ab | hlt_ba
    · exact Or.inl ⟨.eq .zero .zero, by simp [Formula.size, Term.size]; omega,
        fun env => by simp [Formula.eval, Term.eval, hev env]⟩
    · refine Or.inr ⟨.eq a' b, by simp [Formula.size, hsz],
        by simp [Formula.inPruned, hseq, hlt_ab, ha'in, hbin], ?_,
        fun env => by simp [Formula.eval, hev env],
        fun j => by simp [Formula.usesVarAt, huse j], rfl,
        by cases a <;> cases a' <;> simp [Term.isZero, Formula.isTautZero] at ha'z ⊢, ?_⟩
      · rcases hlt_a with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
        · exact Or.inr ⟨rfl, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inl (by simp [Formula.dfsLeftSizeWeight]; omega)⟩⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, e2], by simp [Formula.cmp, h3]⟩⟩⟩
      · cases d with
        | zero => trivial
        | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0] at h ⊢; exact h
    · refine Or.inr ⟨.eq b a', by simp [Formula.size, hsz]; omega,
        by simp [Formula.inPruned, hseq, hlt_ba, ha'in, hbin], ?_,
        fun env => by simp [Formula.eval, hev env, eq_comm],
        fun j => by simp [Formula.usesVarAt, huse j, Bool.or_comm], rfl,
        by cases a <;> cases a' <;> cases b <;> simp [Term.isZero, Formula.isTautZero] at ha'z ⊢, ?_⟩
      · rcases hlt_a with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
        · exact Or.inr ⟨rfl, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1]; omega, Or.inl (by simp [Formula.dfsLeftSizeWeight]; omega)⟩⟩
        · exfalso
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
          rcases hord with (⟨hz1, hz2⟩ | h1) | ⟨_, hab⟩
          · cases a <;> cases b <;> simp [Term.isZero, Term.size] at hz1 hz2 hge5
          · omega
          · exact Term.cmp_irrefl a (Term.cmp_trans a b a hab (Term.cmp_trans b a' a hlt_ba h3))
      · cases d with
        | zero => trivial
        | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0, Bool.or_comm] at h ⊢; exact h

private theorem Formula.better_eq_right {d : Nat} {a b b' : Term d}
    (hain : a.inPruned = true)
    (hord : ((a.isZero && b.isZero) || a.size < b.size || (a.size == b.size && a.cmp b == .lt)) = true)
    (hsz : b'.size = b.size) (hb'in : b'.inPruned = true) (hlt_b : b'.dfsLexLt b)
    (hev : ∀ env, b'.eval env = b.eval env) (huse : ∀ j, b'.usesVarAt j = b.usesVarAt j)
    (hb'z : b'.isZero = b.isZero) (hge5 : 5 ≤ a.size + b.size) :
    (Formula.eq a b).Better := by
  have hle : a.size ≤ b.size := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
    rcases hord with (⟨hz1, hz2⟩ | h1) | ⟨h1, _⟩
    · cases a <;> cases b <;> simp [Term.isZero, Term.size] at hz1 hz2 ⊢
    · omega
    · omega
  by_cases hlt : a.size < b'.size
  · refine Or.inr ⟨.eq a b', by simp [Formula.size, hsz],
      by simp [Formula.inPruned, hlt, hain, hb'in], ?_,
      fun env => by simp [Formula.eval, hev env],
      fun j => by simp [Formula.usesVarAt, huse j], rfl,
      by cases b <;> cases b' <;> simp [Term.isZero, Formula.isTautZero] at hb'z ⊢, ?_⟩
    · rcases hlt_b with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
      · exact Or.inr ⟨rfl, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inl (by simp [Formula.dfsLeftSizeWeight]; omega)⟩⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, e2], by simp [Formula.cmp, Term.cmp_refl, h3]⟩⟩⟩
    · cases d with
      | zero => trivial
      | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0] at h ⊢; exact h
  · have hseq : a.size = b'.size := by omega
    rcases Term.cmp_trichotomy a b' with rfl | hlt_ab | hlt_ba
    · exact Or.inl ⟨.eq .zero .zero, by simp [Formula.size, Term.size]; omega,
        fun env => by simp [Formula.eval, Term.eval, hev env]⟩
    · refine Or.inr ⟨.eq a b', by simp [Formula.size, hsz],
        by simp [Formula.inPruned, hseq, hlt_ab, hain, hb'in], ?_,
        fun env => by simp [Formula.eval, hev env],
        fun j => by simp [Formula.usesVarAt, huse j], rfl,
        by cases b <;> cases b' <;> simp [Term.isZero, Formula.isTautZero] at hb'z ⊢, ?_⟩
      · rcases hlt_b with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
        · exact Or.inr ⟨rfl, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inl (by simp [Formula.dfsLeftSizeWeight]; omega)⟩⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1], Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, e2], by simp [Formula.cmp, Term.cmp_refl, h3]⟩⟩⟩
      · cases d with
        | zero => trivial
        | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0] at h ⊢; exact h
    · refine Or.inr ⟨.eq b' a, by simp [Formula.size, hsz]; omega,
        by simp [Formula.inPruned, hseq, hlt_ba, hain, hb'in], ?_,
        fun env => by simp [Formula.eval, hev env, eq_comm],
        fun j => by simp [Formula.usesVarAt, huse j, Bool.or_comm], rfl,
        by cases a <;> cases b <;> cases b' <;> simp [Term.isZero, Formula.isTautZero] at hb'z ⊢, ?_⟩
      · rcases hlt_b with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
        · exact Or.inr ⟨rfl, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1]; omega, Or.inl (by simp [Formula.dfsLeftSizeWeight]; omega)⟩⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨by simp [Formula.dfsAssocWeight, e1]; omega, Or.inr ⟨by simp [Formula.dfsLeftSizeWeight, e2]; omega, by simp [Formula.cmp, hlt_ba]⟩⟩⟩
      · cases d with
        | zero => trivial
        | succ d' => intro h; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Formula.usesVarAt, huse 0, Bool.or_comm] at h ⊢; exact h

private theorem term_size_ge_five_of_hasLeftAssoc' {d : Nat} :
    ∀ (t : Term d), t.hasLeftAssoc = true → 5 ≤ t.size
  | .zero, h | .var _, h => by simp [Term.hasLeftAssoc] at h
  | .succ t, h => by have := term_size_ge_five_of_hasLeftAssoc' t h; simp [Term.size]; omega
  | .add a b, h => by
    simp only [Term.hasLeftAssoc, Bool.or_eq_true] at h
    rcases h with (his | ha) | hb
    · cases a with
      | add a1 a2 =>
        have := term_size_ge_one a1; have := term_size_ge_one a2; have := term_size_ge_one b
        simp [Term.size]; omega
      | _ => simp [Term.isAdd] at his
    · have := term_size_ge_five_of_hasLeftAssoc' a ha; simp [Term.size]; omega
    · have := term_size_ge_five_of_hasLeftAssoc' b hb; simp [Term.size]; omega
  | .mul a b, h => by
    simp only [Term.hasLeftAssoc, Bool.or_eq_true] at h
    rcases h with (his | ha) | hb
    · cases a with
      | mul a1 a2 =>
        have := term_size_ge_one a1; have := term_size_ge_one a2; have := term_size_ge_one b
        simp [Term.size]; omega
      | _ => simp [Term.isMul] at his
    · have := term_size_ge_five_of_hasLeftAssoc' a ha; simp [Term.size]; omega
    · have := term_size_ge_five_of_hasLeftAssoc' b hb; simp [Term.size]; omega

private theorem term_size_ge_five_of_hasUnsortedChain {d : Nat} :
    ∀ (t : Term d), t.hasUnsortedChain = true → 5 ≤ t.size
  | .zero, h | .var _, h => by simp [Term.hasUnsortedChain] at h
  | .succ t, h => by have := term_size_ge_five_of_hasUnsortedChain t h; simp [Term.size]; omega
  | .add a b, h => by
    simp only [Term.hasUnsortedChain, Bool.or_eq_true] at h
    rcases h with (ha | hb) | hch
    · have := term_size_ge_five_of_hasUnsortedChain a ha; simp [Term.size]; omega
    · have := term_size_ge_five_of_hasUnsortedChain b hb; simp [Term.size]; omega
    · cases b with
      | add b1 b2 =>
        have := term_size_ge_one a; have := term_size_ge_one b1; have := term_size_ge_one b2
        simp [Term.size]; omega
      | _ => simp at hch
  | .mul a b, h => by
    simp only [Term.hasUnsortedChain, Bool.or_eq_true] at h
    rcases h with (ha | hb) | hch
    · have := term_size_ge_five_of_hasUnsortedChain a ha; simp [Term.size]; omega
    · have := term_size_ge_five_of_hasUnsortedChain b hb; simp [Term.size]; omega
    · cases b with
      | mul b1 b2 =>
        have := term_size_ge_one a; have := term_size_ge_one b1; have := term_size_ge_one b2
        simp [Term.size]; omega
      | _ => simp at hch

/-! ## 9. Formula `hasLeftAssoc`, `hasUnsortedChain`, `hasDeepSplittableEx`, `hasCanonSwapPrunable` -/

theorem Formula.better_of_hasLeftAssoc :
    ∀ {d : Nat} (f : Formula d), f.inPruned = true → f.hasDeepSplittableEx = false →
      f.hasLeftAssoc = true → f.Better
  | _, .eq a b, hin, _, h => by
    simp only [Formula.inPruned, Bool.and_eq_true] at hin
    rcases hin with ⟨⟨hord, hain⟩, hbin⟩
    simp only [Formula.hasLeftAssoc, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨a', hsz, ha'in, haw, hev, huse, ha'z, _, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasLeftAssoc a hain ha
      have hge5 : 5 ≤ a.size + b.size := by have := term_size_ge_five_of_hasLeftAssoc' a ha; omega
      exact Formula.better_eq_left hbin hord hsz ha'in (Or.inl haw) hev huse ha'z hge5
    · obtain ⟨b', hsz, hb'in, haw, hev, huse, hb'z, _, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasLeftAssoc b hbin hb
      have hge5 : 5 ≤ a.size + b.size := by have := term_size_ge_five_of_hasLeftAssoc' b hb; omega
      exact Formula.better_eq_right hain hord hsz hb'in (Or.inl haw) hev huse hb'z hge5
  | _, .not g, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    exact Formula.better_not hin.1 (Formula.better_of_hasLeftAssoc g hin.2 hdeep h)
  | _, .ex g, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff, Bool.not_eq_false'] at hdeep
    exact Formula.better_ex hdeep.1 (Formula.better_of_hasLeftAssoc g hin.2 hdeep.2 h)
  | d, .and a b, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases hin with ⟨⟨⟨⟨hna, hnb⟩, hord⟩, hain⟩, hbin⟩
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff] at hdeep
    simp only [Formula.hasLeftAssoc, Bool.or_eq_true] at h
    rcases h with (his | ha) | hb
    · cases a with
      | and a1 a2 =>
        simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hain
        rcases hain with ⟨⟨⟨⟨ha1n, ha2n⟩, _⟩, ha1in⟩, ha2in⟩
        have hle : (Formula.and a1 a2).size ≤ b.size := by
          simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
            Bool.and_eq_true, beq_iff_eq] at hord
          rcases hord with h1 | ⟨h1, _⟩ <;> omega
        have ha1p := a1.size_ge_three
        have ha2p := a2.size_ge_three
        have hlt2b : a2.size < b.size := by simp [Formula.size] at hle; omega
        have hlt1 : a1.size < (Formula.and a2 b).size := by simp [Formula.size] at hle ⊢; omega
        refine Or.inr ⟨.and a1 (.and a2 b), by simp [Formula.size]; omega, ?_, ?_,
          fun env => by simp [Formula.eval, and_assoc],
          fun j => by simp [Formula.usesVarAt, Bool.or_assoc], rfl, rfl, ?_⟩
        · simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true',
            ha1n, ha2n, hnb, ha1in, ha2in, hbin, and_true, true_and]
          exact ⟨⟨rfl, by simp [Formula.andChainOrdOk, hlt1]⟩, by simp [Formula.andChainOrdOk, hlt2b]⟩
        · refine Or.inr ⟨by simp [Formula.exBodySize]; omega, Or.inl ?_⟩
          simp [Formula.dfsAssocWeight, Formula.size]; omega
        · cases d with
          | zero => trivial
          | succ d' => intro hall; simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_assoc] at hall ⊢; exact hall
      | _ => simp [Formula.isAnd] at his
    · exact Formula.better_and_left hbin hna hnb hord (Formula.better_of_hasLeftAssoc a hain hdeep.1 ha)
    · exact Formula.better_and_right hain hna hnb hord (Formula.better_of_hasLeftAssoc b hbin hdeep.2 hb)

theorem Formula.better_of_hasUnsortedChain :
    ∀ {d : Nat} (f : Formula d), f.inPruned = true → f.hasDeepSplittableEx = false →
      f.hasUnsortedChain = true → f.Better
  | _, .eq a b, hin, _, h => by
    simp only [Formula.inPruned, Bool.and_eq_true] at hin
    rcases hin with ⟨⟨hord, hain⟩, hbin⟩
    simp only [Formula.hasUnsortedChain, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨a', hsz, ha'in, hlt, hev, huse, ha'z, _, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasUnsortedChain a hain ha
      have hge5 : 5 ≤ a.size + b.size := by have := term_size_ge_five_of_hasUnsortedChain a ha; omega
      exact Formula.better_eq_left hbin hord hsz ha'in hlt hev huse ha'z hge5
    · obtain ⟨b', hsz, hb'in, hlt, hev, huse, hb'z, _, _⟩ :=
        Term.exists_smaller_dfsLex_of_hasUnsortedChain b hbin hb
      have hge5 : 5 ≤ a.size + b.size := by have := term_size_ge_five_of_hasUnsortedChain b hb; omega
      exact Formula.better_eq_right hain hord hsz hb'in hlt hev huse hb'z hge5
  | _, .not g, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    exact Formula.better_not hin.1 (Formula.better_of_hasUnsortedChain g hin.2 hdeep h)
  | _, .ex g, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff, Bool.not_eq_false'] at hdeep
    exact Formula.better_ex hdeep.1 (Formula.better_of_hasUnsortedChain g hin.2 hdeep.2 h)
  | d, .and a b, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases hin with ⟨⟨⟨⟨hna, hnb⟩, hord⟩, hain⟩, hbin⟩
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff] at hdeep
    simp only [Formula.hasUnsortedChain, Bool.or_eq_true] at h
    rcases h with (ha | hb) | hchain
    · exact Formula.better_and_left hbin hna hnb hord (Formula.better_of_hasUnsortedChain a hain hdeep.1 ha)
    · exact Formula.better_and_right hain hna hnb hord (Formula.better_of_hasUnsortedChain b hbin hdeep.2 hb)
    · cases b with
      | and b1 b2 =>
        simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hbin
        rcases hbin with ⟨⟨⟨⟨hb1n, hb2n⟩, _⟩, hb1in⟩, hb2in⟩
        simp only [Formula.andChainOrdOk, Bool.not_eq_true', Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchain
        rcases hchain with ⟨hnlt, h2⟩
        by_cases heq1 : a = b1
        · subst heq1
          exact Or.inl ⟨.and a b2, by have := a.size_ge_three; simp [Formula.size]; omega,
            fun env => by simp only [Formula.eval]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩⟩
        · have hinv : b1.size < a.size ∨ (b1.size = a.size ∧ b1.cmp a = .lt) := by
            by_cases hlt : b1.size < a.size
            · exact Or.inl hlt
            · have hseq : a.size = b1.size := by omega
              rcases h2 with hne | hncmp
              · exact absurd hseq hne
              · rcases Formula.cmp_trichotomy a b1 with heq | hlt1 | hlt2
                · exact absurd heq heq1
                · exact absurd hlt1 hncmp
                · exact Or.inr ⟨hseq.symm, hlt2⟩
          by_cases heq2 : a = b2
          · subst heq2
            exact Or.inl ⟨.and b1 a, by have := a.size_ge_three; simp [Formula.size]; omega,
              fun env => by simp only [Formula.eval]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩⟩
          · have ha_p := a.size_ge_three
            have hb2_p := b2.size_ge_three
            have hlt_b1 : b1.size < 1 + a.size + b2.size := by rcases hinv with h1 | ⟨h1, _⟩ <;> omega
            by_cases hac : a.andChainOrdOk b2 = true
            · refine Or.inr ⟨.and b1 (.and a b2), by simp [Formula.size]; omega, ?_, ?_,
                fun env => by simp only [Formula.eval]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩,
                fun j => by simp only [Formula.usesVarAt]; cases a.usesVarAt j <;> cases b1.usesVarAt j <;> cases b2.usesVarAt j <;> rfl,
                rfl, rfl, ?_⟩
              · simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true',
                  hb1n, hna, hb2n, hb1in, hain, hb2in, hac, and_true, true_and]
                exact ⟨rfl, by simp [Formula.andChainOrdOk, Formula.size, hlt_b1]⟩
              · have hex : (Formula.and b1 (.and a b2)).exBodySize = (Formula.and a (.and b1 b2)).exBodySize := by
                  simp [Formula.exBodySize]; omega
                have haw : (Formula.and b1 (.and a b2)).dfsAssocWeight = (Formula.and a (.and b1 b2)).dfsAssocWeight := by
                  simp [Formula.dfsAssocWeight]; omega
                rcases hinv with hszlt | ⟨hszeq, hcmp⟩
                · refine Or.inr ⟨hex, Or.inr ⟨haw, Or.inl ?_⟩⟩
                  simp only [Formula.dfsLeftSizeWeight, Formula.size]
                  have := lsw_swap_lt a.size b1.size b2.size hszlt; omega
                · refine Or.inr ⟨hex, Or.inr ⟨haw, Or.inr ⟨?_, by simp [Formula.cmp, hcmp]⟩⟩⟩
                  simp only [Formula.dfsLeftSizeWeight, Formula.size]
                  have := lsw_swap_eq a.size b1.size b2.size hszeq; omega
              · cases d with
                | zero => trivial
                | succ d' =>
                  intro hall
                  simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at hall ⊢
                  exact ⟨hall.2.1, hall.1, hall.2.2⟩
            · have hca : b2.andChainOrdOk a = true := by
                simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                  Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hac
                simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                  Bool.and_eq_true, beq_iff_eq]
                rcases hac with ⟨hnlt, h2'⟩
                by_cases hlt : b2.size < a.size
                · exact Or.inl hlt
                · have hseq : a.size = b2.size := by omega
                  rcases h2' with hne | hncmp
                  · exact absurd hseq hne
                  · rcases Formula.cmp_trichotomy a b2 with heq | hlt1 | hlt2
                    · exact absurd heq heq2
                    · exact absurd hlt1 hncmp
                    · exact Or.inr ⟨hseq.symm, hlt2⟩
              refine Or.inr ⟨.and b1 (.and b2 a), by simp [Formula.size]; omega, ?_, ?_,
                fun env => by simp only [Formula.eval]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩⟩,
                fun j => by simp only [Formula.usesVarAt]; cases a.usesVarAt j <;> cases b1.usesVarAt j <;> cases b2.usesVarAt j <;> rfl,
                rfl, rfl, ?_⟩
              · simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true',
                  hb1n, hna, hb2n, hb1in, hain, hb2in, hca, and_true, true_and]
                exact ⟨rfl, by simp [Formula.andChainOrdOk, Formula.size, show b1.size < 1 + b2.size + a.size by omega]⟩
              · have hex : (Formula.and b1 (.and b2 a)).exBodySize = (Formula.and a (.and b1 b2)).exBodySize := by
                  simp [Formula.exBodySize]; omega
                by_cases hb2lt : b2.size < a.size
                · exact Or.inr ⟨hex, Or.inl (by simp [Formula.dfsAssocWeight]; omega)⟩
                · have hb2eq : b2.size = a.size := by
                    simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                      decide_eq_false_iff_not] at hac
                    omega
                  have haw : (Formula.and b1 (.and b2 a)).dfsAssocWeight = (Formula.and a (.and b1 b2)).dfsAssocWeight := by
                    simp [Formula.dfsAssocWeight, hb2eq]; omega
                  rcases hinv with hszlt | ⟨hszeq, hcmp⟩
                  · refine Or.inr ⟨hex, Or.inr ⟨haw, Or.inl ?_⟩⟩
                    simp only [Formula.dfsLeftSizeWeight, Formula.size]
                    have := lsw_swap_flip_lt a.size b1.size b2.size hszlt; omega
                  · refine Or.inr ⟨hex, Or.inr ⟨haw, Or.inr ⟨?_, by simp [Formula.cmp, hcmp]⟩⟩⟩
                    simp only [Formula.dfsLeftSizeWeight, Formula.size]
                    have := lsw_swap_flip_eq a.size b1.size b2.size hszeq; omega
              · cases d with
                | zero => trivial
                | succ d' =>
                  intro hall
                  simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_true] at hall ⊢
                  exact ⟨hall.2.1, hall.2.2, hall.1⟩
      | eq _ _ | not _ | ex _ => simp at hchain

/-! ## 10. Deep Scope Extrusion (`hasDeepSplittableEx`) -/

private theorem tlower_succ {d : Nat} {k : Nat} {u : Term (d + 1)} {t' : Term d}
    (h : (Term.succ u).lowerAt k = some t') :
    ∃ u', u.lowerAt k = some u' ∧ t' = .succ u' := by
  simp only [Term.lowerAt] at h
  cases hu : u.lowerAt k with
  | none => simp [hu] at h
  | some u' => simp [hu] at h; exact ⟨u', rfl, h.symm⟩

private theorem tlower_add {d : Nat} {k : Nat} {a b : Term (d + 1)} {t' : Term d}
    (h : (Term.add a b).lowerAt k = some t') :
    ∃ a' b', a.lowerAt k = some a' ∧ b.lowerAt k = some b' ∧ t' = .add a' b' := by
  simp only [Term.lowerAt] at h
  cases ha : a.lowerAt k with
  | none => simp [ha] at h
  | some a' =>
    cases hb : b.lowerAt k with
    | none => simp [ha, hb] at h
    | some b' => simp [ha, hb] at h; exact ⟨a', b', rfl, rfl, h.symm⟩

private theorem tlower_mul {d : Nat} {k : Nat} {a b : Term (d + 1)} {t' : Term d}
    (h : (Term.mul a b).lowerAt k = some t') :
    ∃ a' b', a.lowerAt k = some a' ∧ b.lowerAt k = some b' ∧ t' = .mul a' b' := by
  simp only [Term.lowerAt] at h
  cases ha : a.lowerAt k with
  | none => simp [ha] at h
  | some a' =>
    cases hb : b.lowerAt k with
    | none => simp [ha, hb] at h
    | some b' => simp [ha, hb] at h; exact ⟨a', b', rfl, rfl, h.symm⟩

private theorem tlower_var {d : Nat} {k : Nat} {i : Fin (d + 2)} {t' : Term d}
    (h : (Term.var i).lowerAt k = some t') :
    ∃ j : Fin (d + 1), t' = .var j ∧
      ((i.val < k ∧ j.val = i.val) ∨ (k < i.val ∧ j.val = i.val - 1)) := by
  rcases i with ⟨v, hv⟩
  simp only [Term.lowerAt] at h
  split at h
  · rename_i hlt
    split at h
    · simp only [Option.some.injEq] at h; exact ⟨⟨v, _⟩, h.symm, Or.inl ⟨hlt, rfl⟩⟩
    · simp at h
  · rename_i hnlt
    split at h
    · simp at h
    · rename_i hne
      simp only [Option.some.injEq] at h
      have hgt : k < v := by simp only [beq_iff_eq] at hne; omega
      exact ⟨⟨v - 1, by omega⟩, h.symm, Or.inr ⟨hgt, rfl⟩⟩

private theorem flower_eq {d : Nat} {k : Nat} {a b : Term (d + 1)} {f' : Formula d}
    (h : (Formula.eq a b).lowerAt k = some f') :
    ∃ a' b', a.lowerAt k = some a' ∧ b.lowerAt k = some b' ∧ f' = .eq a' b' := by
  simp only [Formula.lowerAt] at h
  cases ha : a.lowerAt k with
  | none => simp [ha] at h
  | some a' =>
    cases hb : b.lowerAt k with
    | none => simp [ha, hb] at h
    | some b' => simp [ha, hb] at h; exact ⟨a', b', rfl, rfl, h.symm⟩

private theorem flower_not {d : Nat} {k : Nat} {g : Formula (d + 1)} {f' : Formula d}
    (h : (Formula.not g).lowerAt k = some f') :
    ∃ g', g.lowerAt k = some g' ∧ f' = .not g' := by
  simp only [Formula.lowerAt] at h
  cases hg : g.lowerAt k with
  | none => simp [hg] at h
  | some g' => simp [hg] at h; exact ⟨g', rfl, h.symm⟩

private theorem flower_and {d : Nat} {k : Nat} {a b : Formula (d + 1)} {f' : Formula d}
    (h : (Formula.and a b).lowerAt k = some f') :
    ∃ a' b', a.lowerAt k = some a' ∧ b.lowerAt k = some b' ∧ f' = .and a' b' := by
  simp only [Formula.lowerAt] at h
  cases ha : a.lowerAt k with
  | none => simp [ha] at h
  | some a' =>
    cases hb : b.lowerAt k with
    | none => simp [ha, hb] at h
    | some b' => simp [ha, hb] at h; exact ⟨a', b', rfl, rfl, h.symm⟩

private theorem flower_ex {d : Nat} {k : Nat} {g : Formula (d + 2)} {f' : Formula d}
    (h : (Formula.ex g).lowerAt k = some f') :
    ∃ g', g.lowerAt (k + 1) = some g' ∧ f' = .ex g' := by
  simp only [Formula.lowerAt] at h
  cases hg : g.lowerAt (k + 1) with
  | none => simp [hg] at h
  | some g' => simp [hg] at h; exact ⟨g', rfl, h.symm⟩

private theorem Term.lowerAt_cmp {d : Nat} (k : Nat) :
    ∀ (a b : Term (d + 1)) (a' b' : Term d),
      a.lowerAt k = some a' → b.lowerAt k = some b' → a'.cmp b' = a.cmp b
  | .zero, .zero, _, _, ha, hb => by simp [Term.lowerAt] at ha hb; subst ha; subst hb; rfl
  | .zero, .var _, _, _, ha, hb => by
    simp [Term.lowerAt] at ha; subst ha; obtain ⟨_, rfl, _⟩ := tlower_var hb; rfl
  | .zero, .succ _, _, _, ha, hb => by
    simp [Term.lowerAt] at ha; subst ha; obtain ⟨_, _, rfl⟩ := tlower_succ hb; rfl
  | .zero, .add _ _, _, _, ha, hb => by
    simp [Term.lowerAt] at ha; subst ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_add hb; rfl
  | .zero, .mul _ _, _, _, ha, hb => by
    simp [Term.lowerAt] at ha; subst ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_mul hb; rfl
  | .var _, .zero, _, _, ha, hb => by
    simp [Term.lowerAt] at hb; subst hb; obtain ⟨_, rfl, _⟩ := tlower_var ha; rfl
  | .succ _, .zero, _, _, ha, hb => by
    simp [Term.lowerAt] at hb; subst hb; obtain ⟨_, _, rfl⟩ := tlower_succ ha; rfl
  | .add _ _, .zero, _, _, ha, hb => by
    simp [Term.lowerAt] at hb; subst hb; obtain ⟨_, _, _, _, rfl⟩ := tlower_add ha; rfl
  | .mul _ _, .zero, _, _, ha, hb => by
    simp [Term.lowerAt] at hb; subst hb; obtain ⟨_, _, _, _, rfl⟩ := tlower_mul ha; rfl
  | .var i, .var j, _, _, ha, hb => by
    obtain ⟨i', rfl, hi⟩ := tlower_var ha
    obtain ⟨j', rfl, hj⟩ := tlower_var hb
    simp only [Term.cmp, compare, compareOfLessAndEq]
    have hlt_iff : i'.val < j'.val ↔ i.val < j.val := by rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have heq_iff : i'.val = j'.val ↔ i.val = j.val := by rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    by_cases h1 : i.val < j.val
    · simp [h1, hlt_iff.mpr h1]
    · by_cases h2 : i.val = j.val
      · simp [h1, h2, mt hlt_iff.mp h1, heq_iff.mpr h2]
      · simp [h1, h2, mt hlt_iff.mp h1, mt heq_iff.mp h2]
  | .var _, .succ _, _, _, ha, hb => by
    obtain ⟨_, rfl, _⟩ := tlower_var ha; obtain ⟨_, _, rfl⟩ := tlower_succ hb; rfl
  | .var _, .add _ _, _, _, ha, hb => by
    obtain ⟨_, rfl, _⟩ := tlower_var ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_add hb; rfl
  | .var _, .mul _ _, _, _, ha, hb => by
    obtain ⟨_, rfl, _⟩ := tlower_var ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_mul hb; rfl
  | .succ _, .var _, _, _, ha, hb => by
    obtain ⟨_, _, rfl⟩ := tlower_succ ha; obtain ⟨_, rfl, _⟩ := tlower_var hb; rfl
  | .add _ _, .var _, _, _, ha, hb => by
    obtain ⟨_, _, _, _, rfl⟩ := tlower_add ha; obtain ⟨_, rfl, _⟩ := tlower_var hb; rfl
  | .mul _ _, .var _, _, _, ha, hb => by
    obtain ⟨_, _, _, _, rfl⟩ := tlower_mul ha; obtain ⟨_, rfl, _⟩ := tlower_var hb; rfl
  | .succ _, .add _ _, _, _, ha, hb => by
    obtain ⟨_, _, rfl⟩ := tlower_succ ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_add hb; rfl
  | .succ _, .mul _ _, _, _, ha, hb => by
    obtain ⟨_, _, rfl⟩ := tlower_succ ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_mul hb; rfl
  | .add _ _, .succ _, _, _, ha, hb => by
    obtain ⟨_, _, _, _, rfl⟩ := tlower_add ha; obtain ⟨_, _, rfl⟩ := tlower_succ hb; rfl
  | .mul _ _, .succ _, _, _, ha, hb => by
    obtain ⟨_, _, _, _, rfl⟩ := tlower_mul ha; obtain ⟨_, _, rfl⟩ := tlower_succ hb; rfl
  | .add _ _, .mul _ _, _, _, ha, hb => by
    obtain ⟨_, _, _, _, rfl⟩ := tlower_add ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_mul hb; rfl
  | .mul _ _, .add _ _, _, _, ha, hb => by
    obtain ⟨_, _, _, _, rfl⟩ := tlower_mul ha; obtain ⟨_, _, _, _, rfl⟩ := tlower_add hb; rfl
  | .succ a, .succ b, _, _, ha, hb => by
    obtain ⟨a1, ha1, rfl⟩ := tlower_succ ha; obtain ⟨b1, hb1, rfl⟩ := tlower_succ hb
    exact Term.lowerAt_cmp k a b a1 b1 ha1 hb1
  | .add a1 a2, .add b1 b2, _, _, ha, hb => by
    obtain ⟨u1, u2, hu1, hu2, rfl⟩ := tlower_add ha; obtain ⟨v1, v2, hv1, hv2, rfl⟩ := tlower_add hb
    simp [Term.cmp, Term.lowerAt_cmp k a1 b1 u1 v1 hu1 hv1, Term.lowerAt_cmp k a2 b2 u2 v2 hu2 hv2]
  | .mul a1 a2, .mul b1 b2, _, _, ha, hb => by
    obtain ⟨u1, u2, hu1, hu2, rfl⟩ := tlower_mul ha; obtain ⟨v1, v2, hv1, hv2, rfl⟩ := tlower_mul hb
    simp [Term.cmp, Term.lowerAt_cmp k a1 b1 u1 v1 hu1 hv1, Term.lowerAt_cmp k a2 b2 u2 v2 hu2 hv2]

private theorem Term.lowerAt_isZero {d : Nat} (k : Nat) (t : Term (d + 1)) (t' : Term d)
    (h : t.lowerAt k = some t') : t'.isZero = t.isZero := by
  cases t with
  | zero => simp [Term.lowerAt] at h; subst h; rfl
  | var _ => obtain ⟨_, rfl, _⟩ := tlower_var h; rfl
  | succ _ => obtain ⟨_, _, rfl⟩ := tlower_succ h; rfl
  | add _ _ => obtain ⟨_, _, _, _, rfl⟩ := tlower_add h; rfl
  | mul _ _ => obtain ⟨_, _, _, _, rfl⟩ := tlower_mul h; rfl

private theorem Term.lowerAt_isSucc {d : Nat} (k : Nat) (t : Term (d + 1)) (t' : Term d)
    (h : t.lowerAt k = some t') : t'.isSucc = t.isSucc := by
  cases t with
  | zero => simp [Term.lowerAt] at h; subst h; rfl
  | var _ => obtain ⟨_, rfl, _⟩ := tlower_var h; rfl
  | succ _ => obtain ⟨_, _, rfl⟩ := tlower_succ h; rfl
  | add _ _ => obtain ⟨_, _, _, _, rfl⟩ := tlower_add h; rfl
  | mul _ _ => obtain ⟨_, _, _, _, rfl⟩ := tlower_mul h; rfl

private theorem Term.lowerAt_isOne {d : Nat} (k : Nat) (t : Term (d + 1)) (t' : Term d)
    (h : t.lowerAt k = some t') : t'.isOne = t.isOne := by
  cases t with
  | zero => simp [Term.lowerAt] at h; subst h; rfl
  | var _ => obtain ⟨_, rfl, _⟩ := tlower_var h; rfl
  | succ u =>
    obtain ⟨u', hu', rfl⟩ := tlower_succ h
    have hz := Term.lowerAt_isZero k u u' hu'
    cases u <;> cases u' <;> simp [Term.isZero, Term.isOne] at hz ⊢
  | add _ _ => obtain ⟨_, _, _, _, rfl⟩ := tlower_add h; rfl
  | mul _ _ => obtain ⟨_, _, _, _, rfl⟩ := tlower_mul h; rfl

private theorem Term.lowerAt_inPruned {d : Nat} (k : Nat) :
    ∀ (t : Term (d + 1)) (t' : Term d),
      t.lowerAt k = some t' → t.inPruned = true → t'.inPruned = true
  | .zero, _, h, _ => by simp [Term.lowerAt] at h; subst h; rfl
  | .var _, _, h, _ => by obtain ⟨_, rfl, _⟩ := tlower_var h; rfl
  | .succ u, _, h, hin => by
    obtain ⟨u', hu', rfl⟩ := tlower_succ h
    exact Term.lowerAt_inPruned k u u' hu' hin
  | .add a b, _, h, hin => by
    obtain ⟨a', b', ha', hb', rfl⟩ := tlower_add h
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true'] at hin ⊢
    rw [Term.lowerAt_isZero k a a' ha', Term.lowerAt_isZero k b b' hb',
        Term.lowerAt_isSucc k a a' ha', Term.lowerAt_isSucc k b b' hb',
        Term.lowerAt_size k a a' ha', Term.lowerAt_size k b b' hb',
        Term.lowerAt_cmp k a b a' b' ha' hb']
    exact ⟨⟨⟨⟨⟨⟨hin.1.1.1.1.1.1, hin.1.1.1.1.1.2⟩, hin.1.1.1.1.2⟩, hin.1.1.1.2⟩, hin.1.1.2⟩,
      Term.lowerAt_inPruned k a a' ha' hin.1.2⟩, Term.lowerAt_inPruned k b b' hb' hin.2⟩
  | .mul a b, _, h, hin => by
    obtain ⟨a', b', ha', hb', rfl⟩ := tlower_mul h
    simp only [Term.inPruned, Term.chainOrdOk, Bool.and_eq_true, Bool.not_eq_true'] at hin ⊢
    rw [Term.lowerAt_isZero k a a' ha', Term.lowerAt_isZero k b b' hb',
        Term.lowerAt_isOne k a a' ha', Term.lowerAt_isOne k b b' hb',
        Term.lowerAt_size k a a' ha', Term.lowerAt_size k b b' hb',
        Term.lowerAt_cmp k a b a' b' ha' hb']
    exact ⟨⟨⟨⟨⟨⟨hin.1.1.1.1.1.1, hin.1.1.1.1.1.2⟩, hin.1.1.1.1.2⟩, hin.1.1.1.2⟩, hin.1.1.2⟩,
      Term.lowerAt_inPruned k a a' ha' hin.1.2⟩, Term.lowerAt_inPruned k b b' hb' hin.2⟩

private theorem Formula.lowerAt_cmp :
    ∀ {d : Nat} (k : Nat) (a b : Formula (d + 1)) (a' b' : Formula d),
      a.lowerAt k = some a' → b.lowerAt k = some b' → a'.cmp b' = a.cmp b
  | _, k, .eq a1 a2, .eq b1 b2, _, _, ha, hb => by
    obtain ⟨u1, u2, hu1, hu2, rfl⟩ := flower_eq ha; obtain ⟨v1, v2, hv1, hv2, rfl⟩ := flower_eq hb
    simp [Formula.cmp, Term.lowerAt_cmp k a1 b1 u1 v1 hu1 hv1, Term.lowerAt_cmp k a2 b2 u2 v2 hu2 hv2]
  | _, k, .not a, .not b, _, _, ha, hb => by
    obtain ⟨u, hu, rfl⟩ := flower_not ha; obtain ⟨v, hv, rfl⟩ := flower_not hb
    exact Formula.lowerAt_cmp k a b u v hu hv
  | _, k, .and a1 a2, .and b1 b2, _, _, ha, hb => by
    obtain ⟨u1, u2, hu1, hu2, rfl⟩ := flower_and ha; obtain ⟨v1, v2, hv1, hv2, rfl⟩ := flower_and hb
    simp [Formula.cmp, Formula.lowerAt_cmp k a1 b1 u1 v1 hu1 hv1, Formula.lowerAt_cmp k a2 b2 u2 v2 hu2 hv2]
  | _, k, .ex a, .ex b, _, _, ha, hb => by
    obtain ⟨u, hu, rfl⟩ := flower_ex ha; obtain ⟨v, hv, rfl⟩ := flower_ex hb
    exact Formula.lowerAt_cmp (k + 1) a b u v hu hv
  | _, _, .eq _ _, .not _, _, _, ha, hb => by obtain ⟨_, _, _, _, rfl⟩ := flower_eq ha; obtain ⟨_, _, rfl⟩ := flower_not hb; rfl
  | _, _, .eq _ _, .and _ _, _, _, ha, hb => by obtain ⟨_, _, _, _, rfl⟩ := flower_eq ha; obtain ⟨_, _, _, _, rfl⟩ := flower_and hb; rfl
  | _, _, .eq _ _, .ex _, _, _, ha, hb => by obtain ⟨_, _, _, _, rfl⟩ := flower_eq ha; obtain ⟨_, _, rfl⟩ := flower_ex hb; rfl
  | _, _, .not _, .eq _ _, _, _, ha, hb => by obtain ⟨_, _, rfl⟩ := flower_not ha; obtain ⟨_, _, _, _, rfl⟩ := flower_eq hb; rfl
  | _, _, .not _, .and _ _, _, _, ha, hb => by obtain ⟨_, _, rfl⟩ := flower_not ha; obtain ⟨_, _, _, _, rfl⟩ := flower_and hb; rfl
  | _, _, .not _, .ex _, _, _, ha, hb => by obtain ⟨_, _, rfl⟩ := flower_not ha; obtain ⟨_, _, rfl⟩ := flower_ex hb; rfl
  | _, _, .and _ _, .eq _ _, _, _, ha, hb => by obtain ⟨_, _, _, _, rfl⟩ := flower_and ha; obtain ⟨_, _, _, _, rfl⟩ := flower_eq hb; rfl
  | _, _, .and _ _, .not _, _, _, ha, hb => by obtain ⟨_, _, _, _, rfl⟩ := flower_and ha; obtain ⟨_, _, rfl⟩ := flower_not hb; rfl
  | _, _, .and _ _, .ex _, _, _, ha, hb => by obtain ⟨_, _, _, _, rfl⟩ := flower_and ha; obtain ⟨_, _, rfl⟩ := flower_ex hb; rfl
  | _, _, .ex _, .eq _ _, _, _, ha, hb => by obtain ⟨_, _, rfl⟩ := flower_ex ha; obtain ⟨_, _, _, _, rfl⟩ := flower_eq hb; rfl
  | _, _, .ex _, .not _, _, _, ha, hb => by obtain ⟨_, _, rfl⟩ := flower_ex ha; obtain ⟨_, _, rfl⟩ := flower_not hb; rfl
  | _, _, .ex _, .and _ _, _, _, ha, hb => by obtain ⟨_, _, rfl⟩ := flower_ex ha; obtain ⟨_, _, _, _, rfl⟩ := flower_and hb; rfl

private theorem Term.lowerAt_usesVarAt_lt {d : Nat} (j k : Nat) (hjk : j < k) :
    ∀ (t : Term (d + 1)) (t' : Term d), t.lowerAt k = some t' → t'.usesVarAt j = t.usesVarAt j
  | .zero, _, h => by simp [Term.lowerAt] at h; subst h; rfl
  | .var i, _, h => by
    obtain ⟨j', rfl, hi⟩ := tlower_var h
    simp only [Term.usesVarAt]
    rcases hi with ⟨_, heq⟩ | ⟨hgt, heq⟩
    · rw [heq]
    · simp [beq_eq_false_iff_ne.mpr (show j'.val ≠ j by omega),
            beq_eq_false_iff_ne.mpr (show i.val ≠ j by omega)]
  | .succ u, _, h => by obtain ⟨u', hu', rfl⟩ := tlower_succ h; exact Term.lowerAt_usesVarAt_lt j k hjk u u' hu'
  | .add a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := tlower_add h
    simp [Term.usesVarAt, Term.lowerAt_usesVarAt_lt j k hjk a a' ha', Term.lowerAt_usesVarAt_lt j k hjk b b' hb']
  | .mul a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := tlower_mul h
    simp [Term.usesVarAt, Term.lowerAt_usesVarAt_lt j k hjk a a' ha', Term.lowerAt_usesVarAt_lt j k hjk b b' hb']

private theorem Term.lowerAt_usesVarAt_ge {d : Nat} (j k : Nat) (hjk : k ≤ j) :
    ∀ (t : Term (d + 1)) (t' : Term d), t.lowerAt k = some t' → t'.usesVarAt j = t.usesVarAt (j + 1)
  | .zero, _, h => by simp [Term.lowerAt] at h; subst h; rfl
  | .var i, _, h => by
    obtain ⟨j', rfl, hi⟩ := tlower_var h
    simp only [Term.usesVarAt]
    rcases hi with ⟨hlt, heq⟩ | ⟨hgt, heq⟩
    · simp [beq_eq_false_iff_ne.mpr (show j'.val ≠ j by omega),
            beq_eq_false_iff_ne.mpr (show i.val ≠ j + 1 by omega)]
    · by_cases h1 : i.val = j + 1
      · simp [beq_iff_eq.mpr (show j'.val = j by omega), beq_iff_eq.mpr h1]
      · simp [beq_eq_false_iff_ne.mpr (show j'.val ≠ j by omega), beq_eq_false_iff_ne.mpr h1]
  | .succ u, _, h => by obtain ⟨u', hu', rfl⟩ := tlower_succ h; exact Term.lowerAt_usesVarAt_ge j k hjk u u' hu'
  | .add a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := tlower_add h
    simp [Term.usesVarAt, Term.lowerAt_usesVarAt_ge j k hjk a a' ha', Term.lowerAt_usesVarAt_ge j k hjk b b' hb']
  | .mul a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := tlower_mul h
    simp [Term.usesVarAt, Term.lowerAt_usesVarAt_ge j k hjk a a' ha', Term.lowerAt_usesVarAt_ge j k hjk b b' hb']

private theorem Formula.lowerAt_usesVarAt_lt :
    ∀ {d : Nat} (j k : Nat) (_ : j < k) (f : Formula (d + 1)) (f' : Formula d),
      f.lowerAt k = some f' → f'.usesVarAt j = f.usesVarAt j
  | _, j, k, hjk, .eq a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_eq h
    simp [Formula.usesVarAt, Term.lowerAt_usesVarAt_lt j k hjk a a' ha', Term.lowerAt_usesVarAt_lt j k hjk b b' hb']
  | _, j, k, hjk, .not g, _, h => by obtain ⟨g', hg', rfl⟩ := flower_not h; exact Formula.lowerAt_usesVarAt_lt j k hjk g g' hg'
  | _, j, k, hjk, .and a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_and h
    simp [Formula.usesVarAt, Formula.lowerAt_usesVarAt_lt j k hjk a a' ha', Formula.lowerAt_usesVarAt_lt j k hjk b b' hb']
  | _, j, k, hjk, .ex g, _, h => by obtain ⟨g', hg', rfl⟩ := flower_ex h; exact Formula.lowerAt_usesVarAt_lt (j + 1) (k + 1) (by omega) g g' hg'

private theorem Formula.lowerAt_usesVarAt_ge :
    ∀ {d : Nat} (j k : Nat) (_ : k ≤ j) (f : Formula (d + 1)) (f' : Formula d),
      f.lowerAt k = some f' → f'.usesVarAt j = f.usesVarAt (j + 1)
  | _, j, k, hjk, .eq a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_eq h
    simp [Formula.usesVarAt, Term.lowerAt_usesVarAt_ge j k hjk a a' ha', Term.lowerAt_usesVarAt_ge j k hjk b b' hb']
  | _, j, k, hjk, .not g, _, h => by obtain ⟨g', hg', rfl⟩ := flower_not h; exact Formula.lowerAt_usesVarAt_ge j k hjk g g' hg'
  | _, j, k, hjk, .and a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_and h
    simp [Formula.usesVarAt, Formula.lowerAt_usesVarAt_ge j k hjk a a' ha', Formula.lowerAt_usesVarAt_ge j k hjk b b' hb']
  | _, j, k, hjk, .ex g, _, h => by obtain ⟨g', hg', rfl⟩ := flower_ex h; exact Formula.lowerAt_usesVarAt_ge (j + 1) (k + 1) (by omega) g g' hg'

private theorem Formula.lowerAt_isNot {d : Nat} (k : Nat) (f : Formula (d + 1)) (f' : Formula d)
    (h : f.lowerAt k = some f') : f'.isNot = f.isNot := by
  cases f with
  | eq _ _ => obtain ⟨_, _, _, _, rfl⟩ := flower_eq h; rfl
  | not _ => obtain ⟨_, _, rfl⟩ := flower_not h; rfl
  | and _ _ => obtain ⟨_, _, _, _, rfl⟩ := flower_and h; rfl
  | ex _ => obtain ⟨_, _, rfl⟩ := flower_ex h; rfl

private theorem Formula.lowerAt_isTautZero {d : Nat} (k : Nat) (f : Formula (d + 1)) (f' : Formula d)
    (h : f.lowerAt k = some f') : f'.isTautZero = f.isTautZero := by
  cases f with
  | eq a b =>
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_eq h
    have ha := Term.lowerAt_isZero k a a' ha'
    have hb := Term.lowerAt_isZero k b b' hb'
    cases a <;> cases a' <;> cases b <;> cases b' <;> simp [Term.isZero, Formula.isTautZero] at ha hb ⊢
  | not _ => obtain ⟨_, _, rfl⟩ := flower_not h; rfl
  | and _ _ => obtain ⟨_, _, _, _, rfl⟩ := flower_and h; rfl
  | ex _ => obtain ⟨_, _, rfl⟩ := flower_ex h; rfl

private theorem Formula.lowerAt_isSplittableAnd {d : Nat} (k : Nat)
    (f : Formula (d + 2)) (f' : Formula (d + 1)) (h : f.lowerAt (k + 1) = some f') :
    f'.isSplittableAnd = f.isSplittableAnd := by
  cases f with
  | and a b =>
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_and h
    simp [Formula.isSplittableAnd,
      Formula.lowerAt_usesVarAt_lt 0 (k + 1) (by omega) a a' ha',
      Formula.lowerAt_usesVarAt_lt 0 (k + 1) (by omega) b b' hb']
  | eq _ _ => obtain ⟨_, _, _, _, rfl⟩ := flower_eq h; rfl
  | not _ => obtain ⟨_, _, rfl⟩ := flower_not h; rfl
  | ex _ => obtain ⟨_, _, rfl⟩ := flower_ex h; rfl

private theorem Formula.lowerAt_exBodySize :
    ∀ {d : Nat} (k : Nat) (f : Formula (d + 1)) (f' : Formula d),
      f.lowerAt k = some f' → f'.exBodySize = f.exBodySize
  | _, _, .eq _ _, _, h => by obtain ⟨_, _, _, _, rfl⟩ := flower_eq h; rfl
  | _, k, .not g, _, h => by obtain ⟨g', hg', rfl⟩ := flower_not h; exact Formula.lowerAt_exBodySize k g g' hg'
  | _, k, .and a b, _, h => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_and h
    simp [Formula.exBodySize, Formula.lowerAt_exBodySize k a a' ha', Formula.lowerAt_exBodySize k b b' hb']
  | _, k, .ex g, _, h => by
    obtain ⟨g', hg', rfl⟩ := flower_ex h
    simp [Formula.exBodySize, Formula.lowerAt_size (k + 1) g g' hg', Formula.lowerAt_exBodySize (k + 1) g g' hg']

private theorem Formula.lowerAt_inPruned :
    ∀ {d : Nat} (k : Nat) (f : Formula (d + 1)) (f' : Formula d),
      f.lowerAt k = some f' → f.inPruned = true → f'.inPruned = true
  | _, k, .eq a b, _, h, hin => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_eq h
    simp only [Formula.inPruned, Bool.and_eq_true] at hin ⊢
    rw [Term.lowerAt_isZero k a a' ha', Term.lowerAt_isZero k b b' hb',
        Term.lowerAt_size k a a' ha', Term.lowerAt_size k b b' hb',
        Term.lowerAt_cmp k a b a' b' ha' hb']
    exact ⟨⟨hin.1.1, Term.lowerAt_inPruned k a a' ha' hin.1.2⟩, Term.lowerAt_inPruned k b b' hb' hin.2⟩
  | _, k, .not g, _, h, hin => by
    obtain ⟨g', hg', rfl⟩ := flower_not h
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin ⊢
    rw [Formula.lowerAt_isNot k g g' hg']
    exact ⟨hin.1, Formula.lowerAt_inPruned k g g' hg' hin.2⟩
  | _, k, .ex g, _, h, hin => by
    obtain ⟨g', hg', rfl⟩ := flower_ex h
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin ⊢
    rw [Formula.lowerAt_usesVarAt_lt 0 (k + 1) (by omega) g g' hg',
        Formula.lowerAt_isSplittableAnd k g g' hg']
    exact ⟨hin.1, Formula.lowerAt_inPruned (k + 1) g g' hg' hin.2⟩
  | _, k, .and a b, _, h, hin => by
    obtain ⟨a', b', ha', hb', rfl⟩ := flower_and h
    simp only [Formula.inPruned, Formula.andChainOrdOk, Bool.and_eq_true, Bool.not_eq_true'] at hin ⊢
    rw [Formula.lowerAt_isTautZero k a a' ha', Formula.lowerAt_isTautZero k b b' hb',
        Formula.lowerAt_size k a a' ha', Formula.lowerAt_size k b b' hb',
        Formula.lowerAt_cmp k a b a' b' ha' hb']
    exact ⟨⟨⟨hin.1.1.1, hin.1.1.2⟩,
      Formula.lowerAt_inPruned k a a' ha' hin.1.2⟩, Formula.lowerAt_inPruned k b b' hb' hin.2⟩

/-- Extract a top-level conjunct `c` not using `var 0` from an `∧`-tree `f` that uses `var 0`
    but fails `allConjunctsUse0`, yielding either a strictly smaller equivalent formula or
    `(c, rest)` in `inPruned` with `rest` using `var 0` and not `isSplittableAnd`. -/
private theorem extract_unused0_conjunct {d : Nat} :
    ∀ (f : Formula (d + 1)), f.inPruned = true → f.usesVarAt 0 = true → f.allConjunctsUse0 = false →
      (∃ g : Formula (d + 1), g.size < f.size ∧ ∀ env, g.eval env ↔ f.eval env) ∨
      (∃ c rest : Formula (d + 1),
        c.inPruned = true ∧ rest.inPruned = true ∧
        c.isTautZero = false ∧
        c.usesVarAt 0 = false ∧ rest.usesVarAt 0 = true ∧ rest.isSplittableAnd = false ∧
        1 + c.size + rest.size = f.size ∧
        c.exBodySize + rest.exBodySize = f.exBodySize ∧
        (∀ env, f.eval env ↔ c.eval env ∧ rest.eval env) ∧
        (∀ j, f.usesVarAt j = (c.usesVarAt j || rest.usesVarAt j)))
  | .eq _ _, _, hu, hall | .not _, _, hu, hall | .ex _, _, hu, hall => by
    simp [Formula.allConjunctsUse0, Formula.allConjunctsUseAt] at hall; rw [hu] at hall; cases hall
  | .and a b, hin, hu, hall => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases hin with ⟨⟨⟨⟨hna, hnb⟩, _⟩, hain⟩, hbin⟩
    simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt, Bool.and_eq_false_iff] at hall
    by_cases hau : a.usesVarAt 0 = false
    · have hbu : b.usesVarAt 0 = true := by
        simp [Formula.usesVarAt, hau] at hu; exact hu
      by_cases hbsp : b.isSplittableAnd = false
      · exact Or.inr ⟨a, b, hain, hbin, hna, hau, hbu, hbsp, rfl, rfl, fun _ => Iff.rfl, fun _ => rfl⟩
      · have hb_all : b.allConjunctsUse0 = false := by
          cases hba : b.allConjunctsUse0 with
          | false => rfl
          | true => exact absurd (Formula.allConjunctsUse0_imp_not_isSplittableAnd b hba) hbsp
        rcases extract_unused0_conjunct b hbin hbu hb_all with ⟨b', hsz, hev⟩ | ⟨c, r, hcin, hrin, hctz, hcu, hru, hrsp, hsz, hex, hev, huse⟩
        · exact Or.inl ⟨.and a b', by simp [Formula.size]; omega, fun env => and_congr Iff.rfl (hev env)⟩
        · -- `a ∧ b ≡ (a ∧ c) ∧ r` where `a` and `c` both don't use 0, and `r` uses 0!
          by_cases heq : a = c
          · subst heq
            exact Or.inl ⟨.and a r, by simp [Formula.size]; omega,
              fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩⟩
          · by_cases hord : a.andChainOrdOk c = true
            · exact Or.inr ⟨.and a c, r,
                by simp [Formula.inPruned, hna, hctz, hord, hain, hcin], hrin, rfl,
                by simp [Formula.usesVarAt, hau, hcu], hru, hrsp,
                by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                fun env => by simp only [Formula.eval, hev env, and_assoc],
                fun j => by simp [Formula.usesVarAt, huse j, Bool.or_assoc]⟩
            · have hca : c.andChainOrdOk a = true := by
                simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                  Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord
                simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                  Bool.and_eq_true, beq_iff_eq]
                by_cases hlt : c.size < a.size
                · exact Or.inl hlt
                · have hseq : a.size = c.size := by omega
                  rcases hord.2 with hne | hncmp
                  · exact absurd hseq hne
                  · rcases Formula.cmp_trichotomy a c with h1 | h2 | h3
                    · exact absurd h1 heq
                    · exact absurd h2 hncmp
                    · exact Or.inr ⟨hseq.symm, h3⟩
              exact Or.inr ⟨.and c a, r,
                by simp [Formula.inPruned, hctz, hna, hca, hcin, hain], hrin, rfl,
                by simp [Formula.usesVarAt, hcu, hau], hru, hrsp,
                by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨ha, hc, hr⟩ => ⟨⟨hc, ha⟩, hr⟩, fun ⟨⟨hc, ha⟩, hr⟩ => ⟨ha, hc, hr⟩⟩,
                fun j => by simp only [Formula.usesVarAt, huse j]; cases a.usesVarAt j <;> cases c.usesVarAt j <;> cases r.usesVarAt j <;> rfl⟩
    · have hau' : a.usesVarAt 0 = true := by cases h : a.usesVarAt 0 <;> simp_all
      by_cases hbu : b.usesVarAt 0 = false
      · by_cases hasp : a.isSplittableAnd = false
        · exact Or.inr ⟨b, a, hbin, hain, hnb, hbu, hau', hasp,
            by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
            fun env => by simp [Formula.eval, and_comm],
            fun j => by simp [Formula.usesVarAt, Bool.or_comm]⟩
        · have ha_all : a.allConjunctsUse0 = false := by
            cases haa : a.allConjunctsUse0 with
            | false => rfl
            | true => exact absurd (Formula.allConjunctsUse0_imp_not_isSplittableAnd a haa) hasp
          rcases extract_unused0_conjunct a hain hau' ha_all with ⟨a', hsz, hev⟩ | ⟨c, r, hcin, hrin, hctz, hcu, hru, hrsp, hsz, hex, hev, huse⟩
          · exact Or.inl ⟨.and a' b, by simp [Formula.size]; omega, fun env => and_congr (hev env) Iff.rfl⟩
          · by_cases heq : b = c
            · subst heq
              exact Or.inl ⟨.and r b, by simp [Formula.size]; omega,
                fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨hr, hb⟩ => ⟨⟨hb, hr⟩, hb⟩, fun ⟨⟨_, hr⟩, hb⟩ => ⟨hr, hb⟩⟩⟩
            · by_cases hord : b.andChainOrdOk c = true
              · exact Or.inr ⟨.and b c, r,
                  by simp [Formula.inPruned, hnb, hctz, hord, hbin, hcin], hrin, rfl,
                  by simp [Formula.usesVarAt, hbu, hcu], hru, hrsp,
                  by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                  fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨⟨hc, hr⟩, hb⟩ => ⟨⟨hb, hc⟩, hr⟩, fun ⟨⟨hb, hc⟩, hr⟩ => ⟨⟨hc, hr⟩, hb⟩⟩,
                  fun j => by simp only [Formula.usesVarAt, huse j]; cases b.usesVarAt j <;> cases c.usesVarAt j <;> cases r.usesVarAt j <;> rfl⟩
              · have hcb : c.andChainOrdOk b = true := by
                  simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord
                  simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                    Bool.and_eq_true, beq_iff_eq]
                  by_cases hlt : c.size < b.size
                  · exact Or.inl hlt
                  · have hseq : b.size = c.size := by omega
                    rcases hord.2 with hne | hncmp
                    · exact absurd hseq hne
                    · rcases Formula.cmp_trichotomy b c with h1 | h2 | h3
                      · exact absurd h1 heq
                      · exact absurd h2 hncmp
                      · exact Or.inr ⟨hseq.symm, h3⟩
                exact Or.inr ⟨.and c b, r,
                  by simp [Formula.inPruned, hctz, hnb, hcb, hcin, hbin], hrin, rfl,
                  by simp [Formula.usesVarAt, hcu, hbu], hru, hrsp,
                  by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                  fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨⟨hc, hr⟩, hb⟩ => ⟨⟨hc, hb⟩, hr⟩, fun ⟨⟨hc, hb⟩, hr⟩ => ⟨⟨hc, hr⟩, hb⟩⟩,
                  fun j => by simp only [Formula.usesVarAt, huse j]; cases b.usesVarAt j <;> cases c.usesVarAt j <;> cases r.usesVarAt j <;> rfl⟩
      · have hbu' : b.usesVarAt 0 = true := by cases h : b.usesVarAt 0 <;> simp_all
        rcases hall with ha_all | hb_all
        · rcases extract_unused0_conjunct a hain hau' ha_all with ⟨a', hsz, hev⟩ | ⟨c, r, hcin, hrin, hctz, hcu, hru, _, hsz, hex, hev, huse⟩
          · exact Or.inl ⟨.and a' b, by simp [Formula.size]; omega, fun env => and_congr (hev env) Iff.rfl⟩
          · have hrtz : r.isTautZero = false := by
              cases r with
              | eq t1 t2 => cases t1 <;> cases t2 <;> simp [Formula.usesVarAt, Term.usesVarAt, Formula.isTautZero] at hru ⊢
              | _ => rfl
            by_cases heq : r = b
            · subst heq
              exact Or.inl ⟨.and c r, by simp [Formula.size]; omega,
                fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨hc, hr⟩ => ⟨⟨hc, hr⟩, hr⟩, fun ⟨⟨hc, hr⟩, _⟩ => ⟨hc, hr⟩⟩⟩
            · by_cases hord : r.andChainOrdOk b = true
              · exact Or.inr ⟨c, .and r b, hcin,
                  by simp [Formula.inPruned, hrtz, hnb, hord, hrin, hbin], hctz, hcu,
                  by simp [Formula.usesVarAt, hru],
                  by simp [Formula.isSplittableAnd, hru, hbu'],
                  by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                  fun env => by simp only [Formula.eval, hev env, and_assoc],
                  fun j => by simp [Formula.usesVarAt, huse j, Bool.or_assoc]⟩
              · have hbr : b.andChainOrdOk r = true := by
                  simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord
                  simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                    Bool.and_eq_true, beq_iff_eq]
                  by_cases hlt : b.size < r.size
                  · exact Or.inl hlt
                  · have hseq : r.size = b.size := by omega
                    rcases hord.2 with hne | hncmp
                    · exact absurd hseq hne
                    · rcases Formula.cmp_trichotomy r b with h1 | h2 | h3
                      · exact absurd h1 heq
                      · exact absurd h2 hncmp
                      · exact Or.inr ⟨hseq.symm, h3⟩
                exact Or.inr ⟨c, .and b r, hcin,
                  by simp [Formula.inPruned, hnb, hrtz, hbr, hbin, hrin], hctz, hcu,
                  by simp [Formula.usesVarAt, hbu'],
                  by simp [Formula.isSplittableAnd, hbu', hru],
                  by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                  fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨⟨hc, hr⟩, hb⟩ => ⟨hc, hb, hr⟩, fun ⟨hc, hb, hr⟩ => ⟨⟨hc, hr⟩, hb⟩⟩,
                  fun j => by simp only [Formula.usesVarAt, huse j]; cases b.usesVarAt j <;> cases c.usesVarAt j <;> cases r.usesVarAt j <;> rfl⟩
        · rcases extract_unused0_conjunct b hbin hbu' hb_all with ⟨b', hsz, hev⟩ | ⟨c, r, hcin, hrin, hctz, hcu, hru, _, hsz, hex, hev, huse⟩
          · exact Or.inl ⟨.and a b', by simp [Formula.size]; omega, fun env => and_congr Iff.rfl (hev env)⟩
          · have hrtz : r.isTautZero = false := by
              cases r with
              | eq t1 t2 => cases t1 <;> cases t2 <;> simp [Formula.usesVarAt, Term.usesVarAt, Formula.isTautZero] at hru ⊢
              | _ => rfl
            by_cases heq : a = r
            · subst heq
              exact Or.inl ⟨.and c a, by simp [Formula.size]; omega,
                fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨hc, ha⟩ => ⟨ha, hc, ha⟩, fun ⟨ha, hc, _⟩ => ⟨hc, ha⟩⟩⟩
            · by_cases hord : a.andChainOrdOk r = true
              · exact Or.inr ⟨c, .and a r, hcin,
                  by simp [Formula.inPruned, hna, hrtz, hord, hain, hrin], hctz, hcu,
                  by simp [Formula.usesVarAt, hau'],
                  by simp [Formula.isSplittableAnd, hau', hru],
                  by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                  fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨ha, hc, hr⟩ => ⟨hc, ha, hr⟩, fun ⟨hc, ha, hr⟩ => ⟨ha, hc, hr⟩⟩,
                  fun j => by simp only [Formula.usesVarAt, huse j]; cases a.usesVarAt j <;> cases c.usesVarAt j <;> cases r.usesVarAt j <;> rfl⟩
              · have hra : r.andChainOrdOk a = true := by
                  simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord
                  simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                    Bool.and_eq_true, beq_iff_eq]
                  by_cases hlt : r.size < a.size
                  · exact Or.inl hlt
                  · have hseq : a.size = r.size := by omega
                    rcases hord.2 with hne | hncmp
                    · exact absurd hseq hne
                    · rcases Formula.cmp_trichotomy a r with h1 | h2 | h3
                      · exact absurd h1 heq
                      · exact absurd h2 hncmp
                      · exact Or.inr ⟨hseq.symm, h3⟩
                exact Or.inr ⟨c, .and r a, hcin,
                  by simp [Formula.inPruned, hrtz, hna, hra, hrin, hain], hctz, hcu,
                  by simp [Formula.usesVarAt, hru],
                  by simp [Formula.isSplittableAnd, hru, hau'],
                  by simp [Formula.size]; omega, by simp [Formula.exBodySize]; omega,
                  fun env => by simp only [Formula.eval, hev env]; exact ⟨fun ⟨ha, hc, hr⟩ => ⟨hc, hr, ha⟩, fun ⟨hc, hr, ha⟩ => ⟨ha, hc, hr⟩⟩,
                  fun j => by simp only [Formula.usesVarAt, huse j]; cases a.usesVarAt j <;> cases c.usesVarAt j <;> cases r.usesVarAt j <;> rfl⟩

/-- `Better` for `hasDeepSplittableEx`: lifts through `.not`, `.ex`, `.and` with strictly smaller `exBodySize`! -/
private def Formula.BetterEx {d : Nat} (f : Formula d) : Prop :=
  (∃ g : Formula d, g.size < f.size ∧ ∀ env, g.eval env ↔ f.eval env) ∨
  (∃ g : Formula d, g.size = f.size ∧ g.inPruned = true ∧ g.exBodySize < f.exBodySize ∧
    (∀ env, g.eval env ↔ f.eval env) ∧
    (∀ j, g.usesVarAt j = f.usesVarAt j) ∧
    g.isNot = f.isNot ∧ g.isTautZero = f.isTautZero)

theorem Formula.betterEx_of_hasDeepSplittableEx :
    ∀ {d : Nat} (f : Formula d), f.inPruned = true → f.hasDeepSplittableEx = true → f.BetterEx
  | _, .eq _ _, _, h => by simp [Formula.hasDeepSplittableEx] at h
  | _, .not g, hin, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases Formula.betterEx_of_hasDeepSplittableEx g hin.2 h with ⟨g', hsz, hev⟩ | ⟨g', hsz, hg'in, hex, hev, huse, hisN, _⟩
    · exact Or.inl ⟨.not g', by simp [Formula.size]; omega, fun env => not_congr (hev env)⟩
    · exact Or.inr ⟨.not g', by simp [Formula.size, hsz],
        by simp [Formula.inPruned, hisN, hin.1, hg'in], hex,
        fun env => not_congr (hev env), huse, rfl, rfl⟩
  | _, .and a b, hin, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases hin with ⟨⟨⟨⟨hna, hnb⟩, hord⟩, hain⟩, hbin⟩
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_true] at h
    rcases h with ha | hb
    · rcases Formula.betterEx_of_hasDeepSplittableEx a hain ha with ⟨a', hsz, hev⟩ | ⟨a', hsz, ha'in, hex, hev, huse, _, ha'tz⟩
      · exact Or.inl ⟨.and a' b, by simp [Formula.size]; omega, fun env => and_congr (hev env) Iff.rfl⟩
      · by_cases heq : a' = b
        · subst heq
          exact Or.inl ⟨a', by have := a'.size_ge_three; simp [Formula.size, hsz]; omega,
            fun env => by simp only [Formula.eval]; rw [hev env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
        · by_cases hord' : a'.andChainOrdOk b = true
          · exact Or.inr ⟨.and a' b, by simp [Formula.size, hsz],
              by simp [Formula.inPruned, ha'tz, hna, hnb, hord', ha'in, hbin],
              by simp [Formula.exBodySize]; omega,
              fun env => and_congr (hev env) Iff.rfl,
              fun j => by simp [Formula.usesVarAt, huse j], rfl, rfl⟩
          · have hba : b.andChainOrdOk a' = true := by
              simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord'
              simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                Bool.and_eq_true, beq_iff_eq]
              by_cases hlt : b.size < a'.size
              · exact Or.inl hlt
              · have hseq : a'.size = b.size := by omega
                rcases hord'.2 with hne | hncmp
                · exact absurd hseq hne
                · rcases Formula.cmp_trichotomy a' b with h1 | h2 | h3
                  · exact absurd h1 heq
                  · exact absurd h2 hncmp
                  · exact Or.inr ⟨hseq.symm, h3⟩
            exact Or.inr ⟨.and b a', by simp [Formula.size, hsz]; omega,
              by simp [Formula.inPruned, hnb, ha'tz, hna, hba, hbin, ha'in],
              by simp [Formula.exBodySize]; omega,
              fun env => by simp only [Formula.eval]; rw [hev env]; exact and_comm,
              fun j => by simp [Formula.usesVarAt, huse j, Bool.or_comm], rfl, rfl⟩
    · rcases Formula.betterEx_of_hasDeepSplittableEx b hbin hb with ⟨b', hsz, hev⟩ | ⟨b', hsz, hb'in, hex, hev, huse, _, hb'tz⟩
      · exact Or.inl ⟨.and a b', by simp [Formula.size]; omega, fun env => and_congr Iff.rfl (hev env)⟩
      · by_cases heq : a = b'
        · subst heq
          exact Or.inl ⟨a, by have := a.size_ge_three; simp [Formula.size, hsz]; omega,
            fun env => by simp only [Formula.eval]; rw [← hev env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
        · by_cases hord' : a.andChainOrdOk b' = true
          · exact Or.inr ⟨.and a b', by simp [Formula.size, hsz],
              by simp [Formula.inPruned, hna, hb'tz, hnb, hord', hain, hb'in],
              by simp [Formula.exBodySize]; omega,
              fun env => and_congr Iff.rfl (hev env),
              fun j => by simp [Formula.usesVarAt, huse j], rfl, rfl⟩
          · have hba : b'.andChainOrdOk a = true := by
              simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord'
              simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                Bool.and_eq_true, beq_iff_eq]
              by_cases hlt : b'.size < a.size
              · exact Or.inl hlt
              · have hseq : a.size = b'.size := by omega
                rcases hord'.2 with hne | hncmp
                · exact absurd hseq hne
                · rcases Formula.cmp_trichotomy a b' with h1 | h2 | h3
                  · exact absurd h1 heq
                  · exact absurd h2 hncmp
                  · exact Or.inr ⟨hseq.symm, h3⟩
            exact Or.inr ⟨.and b' a, by simp [Formula.size, hsz]; omega,
              by simp [Formula.inPruned, hb'tz, hnb, hna, hba, hb'in, hain],
              by simp [Formula.exBodySize]; omega,
              fun env => by simp only [Formula.eval]; rw [hev env]; exact and_comm,
              fun j => by simp [Formula.usesVarAt, huse j, Bool.or_comm], rfl, rfl⟩
  | d, .ex g, hin, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases hin with ⟨⟨hu0, hnsp⟩, hgin⟩
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with hall | hdeep
    · rcases extract_unused0_conjunct g hgin hu0 hall with ⟨g', hsz, hev⟩ | ⟨c, r, hcin, hrin, hctz, hcu, hru, hrsp, hsz, hex, hev, huse⟩
      · exact Or.inl ⟨.ex g', by simp [Formula.size]; omega,
          fun env => exists_congr fun v => hev (extendEnv v env)⟩
      · obtain ⟨c', hc'⟩ := Formula.lowerAt_of_not_usesVarAt 0 (Nat.zero_le _) c hcu
        have hc'sz := Formula.lowerAt_size 0 c c' hc'
        have hc'in := Formula.lowerAt_inPruned 0 c c' hc' hcin
        have hc'tz : c'.isTautZero = false := by rw [Formula.lowerAt_isTautZero 0 c c' hc']; exact hctz
        have hc'ex := Formula.lowerAt_exBodySize 0 c c' hc'
        have hrxin : (Formula.ex r).inPruned = true := by simp [Formula.inPruned, hru, hrsp, hrin]
        have hev_ex : ∀ env, (Formula.ex g).eval env ↔ c'.eval env ∧ (Formula.ex r).eval env := by
          intro env
          simp only [Formula.eval]
          constructor
          · rintro ⟨v, hv⟩
            obtain ⟨hc, hr⟩ := (hev (extendEnv v env)).mp hv
            have hins : insertEnv 0 v env = extendEnv v env := by funext ⟨i, hi⟩; cases i <;> rfl
            exact ⟨(Formula.lowerAt_eval 0 c c' v env hc').mpr (by rwa [hins]), ⟨v, hr⟩⟩
          · rintro ⟨hc, ⟨v, hr⟩⟩
            have hins : insertEnv 0 v env = extendEnv v env := by funext ⟨i, hi⟩; cases i <;> rfl
            exact ⟨v, (hev (extendEnv v env)).mpr ⟨by rw [← hins]; exact (Formula.lowerAt_eval 0 c c' v env hc').mp hc, hr⟩⟩
        have huse_ex : ∀ j, (Formula.ex g).usesVarAt j = (c'.usesVarAt j || (Formula.ex r).usesVarAt j) := by
          intro j
          simp only [Formula.usesVarAt]
          rw [Formula.lowerAt_usesVarAt_ge j 0 (Nat.zero_le _) c c' hc']
          exact huse (j + 1)
        have hsz_sum : 1 + c'.size + (Formula.ex r).size = (Formula.ex g).size := by
          simp [Formula.size, hc'sz]; omega
        have hex_lt : c'.exBodySize + (Formula.ex r).exBodySize < (Formula.ex g).exBodySize := by
          have := c.size_ge_three
          simp [Formula.exBodySize, hc'ex]; omega
        by_cases heq : c' = .ex r
        · subst heq
          exact Or.inl ⟨.ex r, by have := r.size_ge_three; simp [Formula.size] at hsz_sum ⊢; omega,
            fun env => by rw [hev_ex env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
        · by_cases hord : c'.andChainOrdOk (.ex r) = true
          · exact Or.inr ⟨.and c' (.ex r), hsz_sum,
              by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true', hc'tz, hord, hc'in, hru, hrsp, hrin, and_true, true_and]; rfl,
              by simpa [Formula.exBodySize] using hex_lt,
              fun env => (hev_ex env).symm,
              fun j => (huse_ex j).symm, rfl, rfl⟩
          · have hrc : (Formula.ex r).andChainOrdOk c' = true := by
              simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord
              simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                Bool.and_eq_true, beq_iff_eq]
              by_cases hlt : (Formula.ex r).size < c'.size
              · exact Or.inl hlt
              · have hseq : c'.size = (Formula.ex r).size := by omega
                rcases hord.2 with hne | hncmp
                · exact absurd hseq hne
                · rcases Formula.cmp_trichotomy c' (.ex r) with h1 | h2 | h3
                  · exact absurd h1 heq
                  · exact absurd h2 hncmp
                  · exact Or.inr ⟨hseq.symm, h3⟩
            exact Or.inr ⟨.and (.ex r) c', by simp [Formula.size] at hsz_sum ⊢; omega,
              by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true', hc'tz, hrc, hc'in, hru, hrsp, hrin, and_true, true_and]; rfl,
              by simp [Formula.exBodySize]; omega,
              fun env => by rw [hev_ex env]; exact and_comm,
              fun j => by rw [huse_ex j]; exact Bool.or_comm _ _, rfl, rfl⟩
    · rcases Formula.betterEx_of_hasDeepSplittableEx g hgin hdeep with ⟨g', hsz, hev⟩ | ⟨g', hsz, hg'in, hex, hev, huse, _, _⟩
      · exact Or.inl ⟨.ex g', by simp [Formula.size]; omega,
          fun env => exists_congr fun v => hev (extendEnv v env)⟩
      · by_cases hg'sp : g'.isSplittableAnd = false
        · exact Or.inr ⟨.ex g', by simp [Formula.size, hsz],
            by simp [Formula.inPruned, huse 0, hu0, hg'sp, hg'in],
            by simp [Formula.exBodySize, hsz]; omega,
            fun env => exists_congr fun v => hev (extendEnv v env),
            fun j => huse (j + 1), rfl, rfl⟩
        · have hg'_all : g'.allConjunctsUse0 = false := by
            cases haa : g'.allConjunctsUse0 with
            | false => rfl
            | true => exact absurd (Formula.allConjunctsUse0_imp_not_isSplittableAnd g' haa) hg'sp
          have hg'u0 : g'.usesVarAt 0 = true := by rw [huse 0]; exact hu0
          rcases extract_unused0_conjunct g' hg'in hg'u0 hg'_all with ⟨g'', hsz', hev'⟩ | ⟨c, r, hcin, hrin, hctz, hcu, hru, hrsp, hsz', hex', hev', huse'⟩
          · exact Or.inl ⟨.ex g'', by simp [Formula.size]; omega,
              fun env => exists_congr fun v => (hev' (extendEnv v env)).trans (hev (extendEnv v env))⟩
          · obtain ⟨c', hc'⟩ := Formula.lowerAt_of_not_usesVarAt 0 (Nat.zero_le _) c hcu
            have hc'sz := Formula.lowerAt_size 0 c c' hc'
            have hc'in := Formula.lowerAt_inPruned 0 c c' hc' hcin
            have hc'tz : c'.isTautZero = false := by rw [Formula.lowerAt_isTautZero 0 c c' hc']; exact hctz
            have hc'ex := Formula.lowerAt_exBodySize 0 c c' hc'
            have hrxin : (Formula.ex r).inPruned = true := by simp [Formula.inPruned, hru, hrsp, hrin]
            have hev_ex : ∀ env, (Formula.ex g).eval env ↔ c'.eval env ∧ (Formula.ex r).eval env := by
              intro env
              simp only [Formula.eval]
              constructor
              · rintro ⟨v, hv⟩
                obtain ⟨hc, hr⟩ := (hev' (extendEnv v env)).mp ((hev (extendEnv v env)).mpr hv)
                have hins : insertEnv 0 v env = extendEnv v env := by funext ⟨i, hi⟩; cases i <;> rfl
                exact ⟨(Formula.lowerAt_eval 0 c c' v env hc').mpr (by rwa [hins]), ⟨v, hr⟩⟩
              · rintro ⟨hc, ⟨v, hr⟩⟩
                have hins : insertEnv 0 v env = extendEnv v env := by funext ⟨i, hi⟩; cases i <;> rfl
                exact ⟨v, (hev (extendEnv v env)).mp ((hev' (extendEnv v env)).mpr ⟨by rw [← hins]; exact (Formula.lowerAt_eval 0 c c' v env hc').mp hc, hr⟩)⟩
            have huse_ex : ∀ j, (Formula.ex g).usesVarAt j = (c'.usesVarAt j || (Formula.ex r).usesVarAt j) := by
              intro j
              simp only [Formula.usesVarAt]
              rw [Formula.lowerAt_usesVarAt_ge j 0 (Nat.zero_le _) c c' hc', ← huse (j + 1)]
              exact huse' (j + 1)
            have hsz_sum : 1 + c'.size + (Formula.ex r).size = (Formula.ex g).size := by
              simp [Formula.size, hc'sz]; omega
            have hex_lt : c'.exBodySize + (Formula.ex r).exBodySize < (Formula.ex g).exBodySize := by
              have := c.size_ge_three
              simp [Formula.exBodySize, hc'ex]; omega
            by_cases heq : c' = .ex r
            · subst heq
              exact Or.inl ⟨.ex r, by have := r.size_ge_three; simp [Formula.size] at hsz_sum ⊢; omega,
                fun env => by rw [hev_ex env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
            · by_cases hord : c'.andChainOrdOk (.ex r) = true
              · exact Or.inr ⟨.and c' (.ex r), hsz_sum,
                  by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true', hc'tz, hord, hc'in, hru, hrsp, hrin, and_true, true_and]; rfl,
                  by simpa [Formula.exBodySize] using hex_lt,
                  fun env => (hev_ex env).symm,
                  fun j => (huse_ex j).symm, rfl, rfl⟩
              · have hrc : (Formula.ex r).andChainOrdOk c' = true := by
                  simp only [Formula.andChainOrdOk, Bool.not_eq_true, Bool.or_eq_false_iff,
                    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hord
                  simp only [Formula.andChainOrdOk, Bool.or_eq_true, decide_eq_true_eq,
                    Bool.and_eq_true, beq_iff_eq]
                  by_cases hlt : (Formula.ex r).size < c'.size
                  · exact Or.inl hlt
                  · have hseq : c'.size = (Formula.ex r).size := by omega
                    rcases hord.2 with hne | hncmp
                    · exact absurd hseq hne
                    · rcases Formula.cmp_trichotomy c' (.ex r) with h1 | h2 | h3
                      · exact absurd h1 heq
                      · exact absurd h2 hncmp
                      · exact Or.inr ⟨hseq.symm, h3⟩
                exact Or.inr ⟨.and (.ex r) c', by simp [Formula.size] at hsz_sum ⊢; omega,
                  by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true', hc'tz, hrc, hc'in, hru, hrsp, hrin, and_true, true_and]; rfl,
                  by simp [Formula.exBodySize]; omega,
                  fun env => by rw [hev_ex env]; exact and_comm,
                  fun j => by rw [huse_ex j]; exact Bool.or_comm _ _, rfl, rfl⟩

/-! ## 11. Full AC-Canonical Swap (`hasCanonSwapPrunable`) -/

theorem Formula.better_of_hasCanonSwapPrunable :
    ∀ {d : Nat} (f : Formula d), f.inPruned = true → f.hasDeepSplittableEx = false →
      f.hasCanonSwapPrunable = true → f.Better
  | _, .eq _ _, _, _, h => by simp [Formula.hasCanonSwapPrunable] at h
  | _, .not g, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    exact Formula.better_not hin.1 (Formula.better_of_hasCanonSwapPrunable g hin.2 hdeep h)
  | _, .and a b, hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    rcases hin with ⟨⟨⟨⟨hna, hnb⟩, hord⟩, hain⟩, hbin⟩
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff] at hdeep
    simp only [Formula.hasCanonSwapPrunable, Bool.or_eq_true] at h
    rcases h with ha | hb
    · exact Formula.better_and_left hbin hna hnb hord (Formula.better_of_hasCanonSwapPrunable a hain hdeep.1 ha)
    · exact Formula.better_and_right hain hna hnb hord (Formula.better_of_hasCanonSwapPrunable b hbin hdeep.2 hb)
  | d, .ex (.ex g), hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff, Bool.not_eq_false'] at hdeep
    simp only [Formula.hasCanonSwapPrunable] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨⟨hg'in, hg'u0⟩, hg'u1⟩, hg'nsp⟩, hg'lt⟩
      let g' := g.swapCanon 0 (by omega)
      have hsz : g'.size = g.size := Formula.size_swapCanon 0 (by omega) g
      have hlt_g : g'.dfsLexLt g := Formula.dfsLexLtBool_sound g' g hg'lt
      have hev_ex2 : ∀ env, (Formula.ex (.ex g')).eval env ↔ (Formula.ex (.ex g)).eval env := by
        intro env
        simp only [Formula.eval]
        constructor
        · rintro ⟨v1, v2, hv⟩
          refine ⟨v2, v1, ?_⟩
          have h1 := (Formula.eval_swapCanon 0 (by omega) g (extendEnv v2 (extendEnv v1 env))).mp hv
          have henv : swapEnv 0 (by omega) (extendEnv v2 (extendEnv v1 env)) = extendEnv v1 (extendEnv v2 env) := by
            funext ⟨i, hi⟩
            cases i with
            | zero => simp [swapEnv, extendEnv]
            | succ i' =>
              cases i' with
              | zero => simp [swapEnv, extendEnv]
              | succ i'' => simp [swapEnv, extendEnv]
          rwa [henv] at h1
        · rintro ⟨v1, v2, hv⟩
          refine ⟨v2, v1, ?_⟩
          rw [Formula.eval_swapCanon 0 (by omega) g (extendEnv v1 (extendEnv v2 env))]
          have henv : swapEnv 0 (by omega) (extendEnv v1 (extendEnv v2 env)) = extendEnv v2 (extendEnv v1 env) := by
            funext ⟨i, hi⟩
            cases i with
            | zero => simp [swapEnv, extendEnv]
            | succ i' =>
              cases i' with
              | zero => simp [swapEnv, extendEnv]
              | succ i'' => simp [swapEnv, extendEnv]
          rwa [henv]
      have huse_ex2 : ∀ j, (Formula.ex (.ex g')).usesVarAt j = (Formula.ex (.ex g)).usesVarAt j := by
        intro j
        exact Formula.usesVarAt_swapCanon_ge (j + 2) 0 (by omega) (by omega) g
      refine Or.inr ⟨.ex (.ex g'), by simp [Formula.size, hsz],
        by simp only [Formula.inPruned, Formula.usesVarAt, Formula.isSplittableAnd, Bool.and_eq_true, Bool.not_eq_true']
           exact ⟨⟨hg'u1, trivial⟩, ⟨hg'u0, hg'nsp⟩, hg'in⟩,
        ?_, hev_ex2, huse_ex2, rfl, rfl, ?_⟩
      · rcases hlt_g with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩
        · exact Or.inl (by simp [Formula.exBodySize, Formula.size, hsz]; omega)
        · exact Or.inr ⟨by simp [Formula.exBodySize, Formula.size, hsz, e1], Or.inl h2⟩
        · exact Or.inr ⟨by simp [Formula.exBodySize, Formula.size, hsz, e1], Or.inr ⟨e2, Or.inl h3⟩⟩
        · exact Or.inr ⟨by simp [Formula.exBodySize, Formula.size, hsz, e1], Or.inr ⟨e2, Or.inr ⟨e3, h4⟩⟩⟩
      · cases d with
        | zero => trivial
        | succ d' =>
          intro hall; simp only [Formula.allConjunctsUse0, Formula.allConjunctsUseAt] at hall ⊢
          rw [huse_ex2 0]; exact hall
    · have hin2 : (Formula.ex g).inPruned = true := by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true']; exact hin.2
      have hdeep2 : (Formula.ex g).hasDeepSplittableEx = false := by simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff, Bool.not_eq_false']; exact hdeep.2
      exact Formula.better_ex hdeep.1 (Formula.better_of_hasCanonSwapPrunable (.ex g) hin2 hdeep2 h)
  | _, .ex (.eq a b), hin, hdeep, h => by simp [Formula.hasCanonSwapPrunable] at h
  | _, .ex (.not g), hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff, Bool.not_eq_false'] at hdeep
    have hin2 : (Formula.not g).inPruned = true := by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true']; exact hin.2
    exact Formula.better_ex hdeep.1 (Formula.better_of_hasCanonSwapPrunable (.not g) hin2 hdeep.2 h)
  | _, .ex (.and a b), hin, hdeep, h => by
    simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true'] at hin
    simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff, Bool.not_eq_false'] at hdeep
    have hin2 : (Formula.and a b).inPruned = true := by simp only [Formula.inPruned, Bool.and_eq_true, Bool.not_eq_true']; exact hin.2
    have hdeep2 : (Formula.and a b).hasDeepSplittableEx = false := by simp only [Formula.hasDeepSplittableEx, Bool.or_eq_false_iff]; exact hdeep.2
    exact Formula.better_ex hdeep.1 (Formula.better_of_hasCanonSwapPrunable (.and a b) hin2 hdeep2 h)

end RayoFOA
