import RayoFOA.PrunedEnum
import RayoFOA.DFSPrune
import RayoFOA.Deciders.Pipeline

/-!
# Low-Memory DFS Formula Enumerator (`RayoFOA.DFSEnum`)

Modeled after `Coq-BB5`'s `TNF.v` explicit-stack DFS (`SearchQueue`), this module
replaces bottom-up materialized tables (`enumPrunedTermsTable`, `enumPrunedFormulasTable`)
with lazy partial ASTs (`PTerm`, `PFormula`) expanded on an explicit DFS stack
(`SearchState`).

## Key Properties
1. **Zero materialized tables**: Peak live state is `O(n)` DFS stack depth + holdouts.
2. **Immediate disposal**: Complete leaves are checked against `usesFreeVar`,
   `!hasPrunableSafe`, and `runPipeline ds mode k` and discarded immediately if bounded.
3. **Horizontal splitting by arithmetic hierarchy**: `splitByPrefix` expands only outer
   formula connectives/quantifiers (`eq`, `not`, `ex`, `and`), partitioning `.hole n .any`
   into Δ₀, Σ₁, Π₁, Σ₂, Π₂, Σ₃/Π₃, and Boolean buckets so each bucket runs its own
   specialized decider list in parallel across Lean files.
4. **Vertical checkpointing**: `SearchState.steps ds mode k e st` runs up to `2^e` DFS
   steps structurally on `e`. Chaining bounded `decide +kernel` theorems frees Lean's
   kernel `type_checker` WHNF cache between checkpoints.
5. **100% kernel-verified & non-breaking**: Bridges directly to
   `enumPrunedSafeExact_step_equiv` in `PrunedEnum.lean` without modifying `PrunedEnum.lean`
   or any `Size3..Size14` proofs (0 `sorry`, 0 `native_decide`).
-/

namespace RayoFOA

/-! ## 1. Local `enumPrunedTerms` Helpers (keeping `PrunedEnum.lean` untouched) -/

private theorem dfs_enumPrunedTermsTable_length (d : Nat) :
    ∀ s : Nat, (enumPrunedTermsTable d s).length = s + 1
  | 0 => rfl
  | 1 => rfl
  | s' + 2 => by simp [enumPrunedTermsTable, dfs_enumPrunedTermsTable_length d (s' + 1)]

private theorem dfs_enumPrunedTermsTable_prefix (d : Nat) :
    ∀ (s i : Nat), i ≤ s →
      (enumPrunedTermsTable d s).getD i [] = (enumPrunedTermsTable d i).getD i []
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | 1, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have : i = 0 := by omega
      subst this; rfl
  | s' + 2, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hle : i ≤ s' + 1 := Nat.le_of_lt_succ hlt
      have hlen : i < (enumPrunedTermsTable d (s' + 1)).length := by
        rw [dfs_enumPrunedTermsTable_length]; omega
      simp only [enumPrunedTermsTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact dfs_enumPrunedTermsTable_prefix d (s' + 1) i hle

private theorem dfs_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem dfs_enumPrunedTerms_step (d s' : Nat) :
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
    dfs_enumPrunedTermsTable_length d (s' + 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  apply congrArg (List.map Term.succ ((enumPrunedTermsTable d (s' + 1)).getD (s' + 1) []) ++ ·)
  apply dfs_flatMap_congr
  intro sa hsa
  rw [List.mem_range] at hsa
  rw [dfs_enumPrunedTermsTable_prefix d (s' + 1) sa (by omega)]
  apply dfs_flatMap_congr
  intro a _
  split
  · rfl
  · rw [dfs_enumPrunedTermsTable_prefix d (s' + 1) (s' + 1 - sa) (by omega)]

private theorem dfs_enumPrunedTerms_size_eq :
    ∀ (s d : Nat) {t : Term d}, t ∈ enumPrunedTerms d s → t.size = s
  | 0, _, _, h => by simp [enumPrunedTerms, enumPrunedTermsTable] at h
  | 1, d, t, h => by
    simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨i, _, rfl⟩ <;> rfl
  | s' + 2, d, t, h => by
    rw [dfs_enumPrunedTerms_step] at h
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
    · have := dfs_enumPrunedTerms_size_eq (s' + 1) d hu
      simp [Term.size, this]; omega
    · split at hrest
      · simp at hrest
      · simp only [List.mem_flatMap] at hrest
        rcases hrest with ⟨b, hb, hrest2⟩
        split at hrest2
        · simp at hrest2
        · split at hrest2
          · have hsa_eq := dfs_enumPrunedTerms_size_eq sa d ha
            have hsb_eq := dfs_enumPrunedTerms_size_eq (s' + 1 - sa) d hb
            simp only [List.mem_append] at hrest2
            rcases hrest2 with hadd | hmul
            · split at hadd
              · simp at hadd
              · simp only [List.mem_singleton] at hadd; subst hadd
                simp [Term.size, hsa_eq, hsb_eq]; omega
            · split at hmul
              · simp at hmul
              · simp only [List.mem_singleton] at hmul; subst hmul
                simp [Term.size, hsa_eq, hsb_eq]; omega
          · simp at hrest2

private theorem dfs_enumPrunedFormulas_size_eq :
    ∀ (s d : Nat) {φ : Formula d}, φ ∈ enumPrunedFormulas d s → φ.size = s
  | 0, _, _, h => by simp [enumPrunedFormulas, enumPrunedFormulasTable] at h
  | s' + 1, d, φ, h => by
    rw [enumPrunedFormulas_step] at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at h
    rcases h with (((htaut | heq) | hnot) | hex) | hand
    · split at htaut
      · rename_i hs2
        simp only [beq_iff_eq] at hs2
        simp only [List.mem_singleton] at htaut; subst htaut
        simp [Formula.size, Term.size, hs2]
      · simp at htaut
    · rcases heq with ⟨sa, hsa, a, ha, b, hb, hrest⟩
      split at hrest
      · simp only [List.mem_singleton] at hrest; subst hrest
        have ha_eq := dfs_enumPrunedTerms_size_eq sa d ha
        have hb_eq := dfs_enumPrunedTerms_size_eq (s' - sa) d hb
        simp [Formula.size, ha_eq, hb_eq]; omega
      · simp at hrest
    · rcases hnot with ⟨f, hf, hrest⟩
      split at hrest
      · simp at hrest
      · simp only [List.mem_singleton] at hrest; subst hrest
        have hf_eq := dfs_enumPrunedFormulas_size_eq s' d hf
        simp [Formula.size, hf_eq]; omega
    · rcases hex with ⟨f, hf, hrest⟩
      split at hrest
      · simp only [List.mem_singleton] at hrest; subst hrest
        have hf_eq := dfs_enumPrunedFormulas_size_eq s' (d + 1) hf
        simp [Formula.size, hf_eq]; omega
      · simp at hrest
    · rcases hand with ⟨sa, hsa, a, ha, hrest⟩
      split at hrest
      · simp at hrest
      · simp only [List.mem_flatMap] at hrest
        rcases hrest with ⟨b, hb, hrest2⟩
        split at hrest2
        · simp at hrest2
        · split at hrest2
          · simp only [List.mem_singleton] at hrest2; subst hrest2
            have ha_eq := dfs_enumPrunedFormulas_size_eq sa d ha
            have hb_eq := dfs_enumPrunedFormulas_size_eq (s' - sa) d hb
            simp [Formula.size, ha_eq, hb_eq]; omega
          · simp at hrest2

/-! ## 2. Partial ASTs (`PTerm` and `PFormula`) with Early Pruning Constraints -/

/-- Constructor tag aligned with `Term.cmp` order: `zero < var < succ < add < mul`. -/
def Term.cmpTag {d : Nat} : Term d → Nat
  | .zero    => 0
  | .var _   => 1
  | .succ _  => 2
  | .add _ _ => 3
  | .mul _ _ => 4

private theorem Term.cmpTag_le_of_cmp_ne_gt {d : Nat} (a b : Term d)
    (h : a.cmp b ≠ .gt) : a.cmpTag ≤ b.cmpTag := by
  cases a <;> cases b <;> simp [Term.cmp, Term.cmpTag] at h ⊢

/-- Pruning constraint attached to a `PTerm` hole. -/
inductive TermKind where
  | any     -- any pruned term
  | noSucc  -- not `.succ _` (right side of `S(a) = b`)
  | addArg  -- not `.zero`, not `.succ _`
  | addLeft -- not `.zero`, not `.succ _`, not `.add _ _` (left child of `.add`)
  | mulArg  -- not `.zero`, not `.succ .zero`
  | mulLeft -- not `.zero`, not `.succ .zero`, not `.mul _ _` (left child of `.mul`)
  deriving DecidableEq, Repr

/-- Semantic meaning of `TermKind`. -/
def TermKind.Allows {d : Nat} : TermKind → Term d → Prop
  | .any,     _ => True
  | .noSucc,  t => t.isSucc = false
  | .addArg,  t => t.isZero = false ∧ t.isSucc = false
  | .addLeft, t => t.isZero = false ∧ t.isSucc = false ∧ t.isAdd = false
  | .mulArg,  t => t.isZero = false ∧ t.isOne = false
  | .mulLeft, t => t.isZero = false ∧ t.isOne = false ∧ t.isMul = false

/-- Pruning constraint attached to a `PFormula` hole. -/
inductive FormKind where
  | any     -- any pruned formula
  | noNot   -- child of `.not`: not `.not _`
  | noTaut  -- right child of `.and`: not `.eq .zero .zero`
  | andLeft -- left child of `.and`: not `.eq .zero .zero`, not `.and _ _`
  deriving DecidableEq, Repr

/-- Semantic meaning of `FormKind`. -/
def FormKind.Allows {d : Nat} : FormKind → Formula d → Prop
  | .any,     _ => True
  | .noNot,   f => f.isNot = false
  | .noTaut,  f => f.isTautZero = false
  | .andLeft, f => f.isTautZero = false ∧ f.isAnd = false

/-- Partial term at binder depth `d` with sized holes. -/
inductive PTerm (d : Nat) : Type where
  | hole (s : Nat) (k : TermKind) : PTerm d
  | zero : PTerm d
  | var  : Fin (d + 1) → PTerm d
  | succ : PTerm d → PTerm d
  | add  : PTerm d → PTerm d → PTerm d
  | mul  : PTerm d → PTerm d → PTerm d
  deriving DecidableEq, Repr

/-- Partial formula at binder depth `d` with sized holes. -/
inductive PFormula : Nat → Type where
  | hole {d : Nat} (s : Nat) (k : FormKind) : PFormula d
  | eq   {d : Nat} : PTerm d → PTerm d → PFormula d
  | not  {d : Nat} : PFormula d → PFormula d
  | and  {d : Nat} : PFormula d → PFormula d → PFormula d
  | ex   {d : Nat} : PFormula (d + 1) → PFormula d
  deriving DecidableEq, Repr

/-! ## 3. Single-Pass Leftmost-Hole Expansion (`stepExpand`) -/

/-- Expand `.add` size pairs `sa + sb = rem` with `1 ≤ sa ≤ sb`, skipping `sa = 2` or `sb = 2`
    since no `addArg` term has size 2, and forbidding left-associated `(a + b) + c` via `.addLeft`. -/
def expandAddPairs (d rem : Nat) : List (PTerm d) :=
  (List.range (rem / 2 + 1)).flatMap fun sa =>
    let sb := rem - sa
    if sa == 0 || sa == 2 || sb == 2 then []
    else [.add (.hole sa .addLeft) (.hole sb .addArg)]

/-- Expand `.mul` size pairs `sa + sb = rem` with `1 ≤ sa ≤ sb`,
    forbidding left-associated `(a * b) * c` via `.mulLeft`. -/
def expandMulPairs (d rem : Nat) : List (PTerm d) :=
  (List.range (rem / 2 + 1)).flatMap fun sa =>
    let sb := rem - sa
    if sa == 0 then []
    else [.mul (.hole sa .mulLeft) (.hole sb .mulArg)]

/-- Expand a `PTerm.hole s k` with optional minimum `Term.cmpTag` (used on `sa = sb` diagonals). -/
def PTerm.expandHole (d : Nat) : Nat → TermKind → Nat → List (PTerm d)
  | 0, _, _ => []
  | 1, k, minTag =>
    let allowZero := k == .any || k == .noSucc
    let z := if allowZero && minTag == 0 then [.zero] else []
    let vs := if minTag ≤ 1 then (List.finRange (d + 1)).map .var else []
    z ++ vs
  | s' + 2, k, minTag =>
    let forbidSucc := k == .noSucc || k == .addArg || k == .addLeft
    let isMulKind := k == .mulArg || k == .mulLeft
    let succs : List (PTerm d) :=
      if forbidSucc || minTag > 2 then []
      else if isMulKind && s' == 0 then
        (List.finRange (d + 1)).map fun i => .succ (.var i)
      else [.succ (.hole (s' + 1) .any)]
    let adds := if k == .addLeft || minTag > 3 then [] else expandAddPairs d (s' + 1)
    let muls := if k == .mulLeft then [] else expandMulPairs d (s' + 1)
    succs ++ adds ++ muls

def Term.addChainOk {d : Nat} (a : Term d) : Term d → Bool
  | .add b1 _ => a.chainOrdOk b1
  | _ => true

def Term.mulChainOk {d : Nat} (a : Term d) : Term d → Bool
  | .mul b1 _ => a.chainOrdOk b1
  | _ => true

def Formula.andChainOk {d : Nat} (a : Formula d) : Formula d → Bool
  | .and b1 _ => a.andChainOrdOk b1
  | _ => true

/-- Single-pass leftmost-hole expansion for `PTerm d`.
    Returns `.inl t` if `p` is already a valid complete pruned term,
    or `.inr cs` with the immediate child `PTerm d`s (possibly `[]` if pruned). -/
def PTerm.stepExpand {d : Nat} : PTerm d → Sum (Term d) (List (PTerm d))
  | .hole s k => .inr (PTerm.expandHole d s k 0)
  | .zero     => .inl .zero
  | .var i    => .inl (.var i)
  | .succ p   =>
    match p.stepExpand with
    | .inl t  => .inl (.succ t)
    | .inr cs => .inr (cs.map .succ)
  | .add pa pb =>
    match pa.stepExpand with
    | .inr cs => .inr (cs.map fun a' => .add a' pb)
    | .inl a  =>
      match pb with
      | .hole sb kb =>
        let minTag := if a.size == sb then a.cmpTag else 0
        .inr ((PTerm.expandHole d sb kb minTag).map fun b' => .add pa b')
      | _ =>
        match pb.stepExpand with
        | .inr cs => .inr (cs.map fun b' => .add pa b')
        | .inl b  =>
          if (a.size < b.size || (a.size == b.size && a.cmp b != .gt)) && a.addChainOk b then .inl (.add a b)
          else .inr []
  | .mul pa pb =>
    match pa.stepExpand with
    | .inr cs => .inr (cs.map fun a' => .mul a' pb)
    | .inl a  =>
      match pb with
      | .hole sb kb =>
        let minTag := if a.size == sb then a.cmpTag else 0
        .inr ((PTerm.expandHole d sb kb minTag).map fun b' => .mul pa b')
      | _ =>
        match pb.stepExpand with
        | .inr cs => .inr (cs.map fun b' => .mul pa b')
        | .inl b  =>
          if (a.size < b.size || (a.size == b.size && a.cmp b != .gt)) && a.mulChainOk b then .inl (.mul a b)
          else .inr []

/-- Expand a `PFormula.hole s k` into immediate formula-constructor patterns. -/
def PFormula.expandHole (d : Nat) : Nat → FormKind → List (PFormula d)
  | 0, _ => []
  | 1, _ => []
  | 2, _ => []
  | s'' + 3, k =>
    let s' := s'' + 2
    let taut : List (PFormula d) :=
      if s' == 2 && k != .noTaut && k != .andLeft then [.eq .zero .zero] else []
    let eqs : List (PFormula d) :=
      (List.range (s' / 2 + 1)).flatMap fun sa =>
        if sa == 0 then []
        else [.eq (.hole sa .any) (.hole (s' - sa) .any)]
    let nots : List (PFormula d) :=
      if k != .noNot && s' ≥ 3 then [.not (.hole s' .noNot)] else []
    let exs : List (PFormula d) :=
      if s' ≥ 3 then [.ex (.hole s' .any)] else []
    let ands : List (PFormula d) :=
      if k == .andLeft then []
      else
        (List.range (s' / 2 + 1)).flatMap fun sa =>
          if sa < 3 then []
          else [.and (.hole sa .andLeft) (.hole (s' - sa) .noTaut)]
    taut ++ eqs ++ nots ++ exs ++ ands

/-- Single-pass leftmost-hole expansion for `PFormula d`.
    Includes early pruning for `sa = sb` tag ordering and `ex (and a _)` splittability. -/
def PFormula.stepExpand : {d : Nat} → PFormula d → Sum (Formula d) (List (PFormula d))
  | d, .hole s k => .inr (PFormula.expandHole d s k)
  | d, .eq pa pb =>
    match pa.stepExpand with
    | .inr cs => .inr (cs.map fun a' => .eq a' pb)
    | .inl a  =>
      match pb with
      | .hole sb kb =>
        let minTag := if a.size == sb then a.cmpTag else 0
        let kb' := if a.isSucc && kb == .any then .noSucc else kb
        .inr ((PTerm.expandHole d sb kb' minTag).map fun b' => .eq pa b')
      | _ =>
        match pb.stepExpand with
        | .inr cs => .inr (cs.map fun b' => .eq pa b')
        | .inl b  =>
          if !(a.isSucc && b.isSucc) &&
             ((a.isZero && b.isZero) || a.size < b.size || (a.size == b.size && a.cmp b == .lt)) then
            .inl (.eq a b)
          else .inr []
  | _, .not pf =>
    match pf.stepExpand with
    | .inr cs => .inr (cs.map .not)
    | .inl f  => if !f.isNot then .inl (.not f) else .inr []
  | _, .and pa pb =>
    match pa.stepExpand with
    | .inr cs => .inr (cs.map fun a' => .and a' pb)
    | .inl a  =>
      match pb.stepExpand with
      | .inr cs => .inr (cs.map fun b' => .and pa b')
      | .inl b  =>
        if !a.isTautZero && !b.isTautZero &&
           (a.size < b.size || (a.size == b.size && a.cmp b == .lt)) &&
           !(a == .not b) && !(b == .not a) && a.andChainOk b then
          .inl (.and a b)
        else .inr []
  | _, .ex (.and pa pb) =>
    match pa.stepExpand with
    | .inr cs => .inr (cs.map fun a' => .ex (.and a' pb))
    | .inl a  =>
      -- Early splittability cut: if `a` does not use `var 0`, skip the entire `pb` subtree!
      if !a.usesVarAt 0 then .inr []
      else
        match pb.stepExpand with
        | .inr cs => .inr (cs.map fun b' => .ex (.and pa b'))
        | .inl b  =>
          if !a.isTautZero && !b.isTautZero &&
             (a.size < b.size || (a.size == b.size && a.cmp b == .lt)) &&
             !(a == .not b) && !(b == .not a) && a.andChainOk b &&
             b.usesVarAt 0 then
            .inl (.ex (.and a b))
          else .inr []
  | _, .ex pf =>
    match pf.stepExpand with
    | .inr cs => .inr (cs.map .ex)
    | .inl f  =>
      if f.usesVarAt 0 && !f.isSplittableAnd then .inl (.ex f) else .inr []

/-! ## 4. Coq-BB5-Style `SearchState`, `steps`, `bfsLayer`, and Hierarchy Splitting -/

/-- Explicit DFS work-stack (`pending`) + undecided complete leaves (`holdouts`). -/
structure SearchState where
  pending  : List (PFormula 0)
  holdouts : List (Formula 0)
  deriving DecidableEq, Repr

/-- Initialize a DFS search from a single root pattern. -/
def SearchState.init (root : PFormula 0) : SearchState :=
  ⟨[root], []⟩

/-- Single DFS step: pop head of `pending`; if complete leaf, filter & run deciders
    (immediately discarding bounded formulas); otherwise push children onto front of stack. -/
def SearchState.step (ds : List Decider) (mode : Mode) (k : Nat) : SearchState → SearchState
  | ⟨[], ho⟩ => ⟨[], ho⟩
  | ⟨p :: rest, ho⟩ =>
    match p.stepExpand with
    | .inl φ =>
      if !φ.usesFreeVar || φ.hasDFSPrunable || (runPipeline ds mode k φ).bounds mode k then
        ⟨rest, ho⟩
      else
        ⟨rest, φ :: ho⟩
    | .inr cs =>
      ⟨cs ++ rest, ho⟩

/-- Binary-exponentiated DFS (`≤ 2^e` steps), purely structural on `e` so it reduces
    directly in Lean's kernel via `decide +kernel` (mirrors `Coq-BB5/TNF.v`'s `SearchQueue_upds`). -/
def SearchState.steps (ds : List Decider) (mode : Mode) (k : Nat) : Nat → SearchState → SearchState
  | _, ⟨[], ho⟩ => ⟨[], ho⟩
  | 0, st       => st.step ds mode k
  | e + 1, st   => SearchState.steps ds mode k e (SearchState.steps ds mode k e st)

/-- Iterate `steps ds mode k e` a linear number of times `m` (i.e. up to `m * 2^e` steps). -/
def SearchState.stepsIter (ds : List Decider) (mode : Mode) (k e : Nat) :
    Nat → SearchState → SearchState
  | 0, st     => st
  | m + 1, st =>
    match st.pending with
    | [] => st
    | _  => SearchState.stepsIter ds mode k e m (st.steps ds mode k e)

/-- Single BFS expansion pass for horizontal splitting of a worklist into sub-roots. -/
def bfsExpandList (ps : List (PFormula 0)) : List (PFormula 0) × List (Formula 0) :=
  ps.foldr (fun p (next, leaves) =>
    match p.stepExpand with
    | .inl φ  => (next, φ :: leaves)
    | .inr cs => (cs ++ next, leaves)) ([], [])

/-- Expand only outer `PFormula` holes (`not`, `ex`, `hole`) by one level, stopping at
    `eq` and `and`. Repeated `depth` times, this partitions `.hole n .any` cleanly by
    quantifier prefix / arithmetic hierarchy (Δ₀, Σ₁, Π₁, Σ₂, Π₂, Σ₃/Π₃, Boolean). -/
def PFormula.expandFormulaOnly : {d : Nat} → PFormula d → List (PFormula d)
  | d, .hole s k => PFormula.expandHole d s k
  | _, .not pf   => (pf.expandFormulaOnly).map .not
  | _, .ex pf    => (pf.expandFormulaOnly).map .ex
  | _, p         => [p]

/-- Split a list of `PFormula 0` patterns by expanding outer formula prefixes `depth` levels. -/
def splitByPrefix : Nat → List (PFormula 0) → List (PFormula 0)
  | 0, ps     => ps
  | d + 1, ps => splitByPrefix d (ps.flatMap PFormula.expandFormulaOnly)

/-! ## 5. Arithmetic-Hierarchy Dynamic `Decider` Dispatch -/

/-- Coarse arithmetic-hierarchy tag of a top-level `Formula 0` by its outer prefix. -/
inductive HierClass where
  | delta0   -- `eq`, `not(eq)`
  | exEq     -- `ex(eq _ _)` (1-quant Diophantine)
  | exExEq   -- `ex(ex(eq _ _))` (2-quant Diophantine)
  | exOther  -- `ex(not(eq _ _))`, `ex(and _ _)`
  | pi1      -- `not(ex(eq))`, `not(ex(ex(eq)))`, `not(ex(not(eq)))`, `not(ex(and))`
  | sigma2   -- `ex(not(ex _))`, `ex(ex(not(ex _)))`
  | pi2      -- `not(ex(not(ex _)))`
  | higher   -- deeper alternations / 3+ quantifiers
  | boolComb -- top-level `and`, `not(and)`
  deriving DecidableEq, Repr

/-- Classify a `Formula 0` into its coarse arithmetic-hierarchy bucket in O(1) time. -/
def Formula.hierClass : Formula 0 → HierClass
  | .eq _ _                     => .delta0
  | .not (.eq _ _)              => .delta0
  | .and _ _                    => .boolComb
  | .not (.and _ _)             => .boolComb
  | .ex (.eq _ _)               => .exEq
  | .ex (.ex (.eq _ _))         => .exExEq
  | .ex (.not (.eq _ _))        => .exOther
  | .ex (.and _ _)              => .exOther
  | .not (.ex (.eq _ _))        => .pi1
  | .not (.ex (.ex (.eq _ _)))  => .pi1
  | .not (.ex (.not (.eq _ _))) => .pi1
  | .not (.ex (.and _ _))       => .pi1
  | .ex (.not (.ex _))          => .sigma2
  | .ex (.ex (.not (.ex _)))    => .sigma2
  | .not (.ex (.not (.ex _)))   => .pi2
  | _                           => .higher

/-- Bundle a family of hierarchy-specific decider lists into a single sound `Decider`
    that dispatches each leaf in O(1) time to only the relevant sub-pipeline. -/
def dispatchByHier (table : HierClass → List Decider) (mode : Mode) (k : Nat) : Decider where
  run φ := runPipeline (table φ.hierClass) mode k φ
  sound φ := runPipeline_sound (table φ.hierClass) mode k φ

/-! ## 6. Matching Semantics & Completeness Proofs -/

/-- `p.Matches t` means `t` is a pruned right-associated chain-sorted term covered by partial term `p`. -/
def PTerm.Matches {d : Nat} : PTerm d → Term d → Prop
  | .hole s k, t =>
    t ∈ enumPrunedTerms d s ∧ k.Allows t ∧ t.hasLeftAssoc = false ∧ t.hasUnsortedChain = false
  | .zero, .zero => True
  | .var i, .var j => i = j
  | .succ p, .succ t => p.Matches t
  | .add pa pb, .add a b =>
    pa.Matches a ∧ pb.Matches b ∧
    (a.size < b.size ∨ (a.size = b.size ∧ a.cmp b ≠ .gt)) ∧ a.addChainOk b = true
  | .mul pa pb, .mul a b =>
    pa.Matches a ∧ pb.Matches b ∧
    (a.size < b.size ∨ (a.size = b.size ∧ a.cmp b ≠ .gt)) ∧ a.mulChainOk b = true
  | _, _ => False

/-- Returns `true` if `φ` contains a matching-successor equality `S(a) = S(b)`. -/
def Formula.hasSuccEqSucc : {d : Nat} → Formula d → Bool
  | _, .eq (.succ _) (.succ _) => true
  | _, .eq _ _ => false
  | _, .not f => f.hasSuccEqSucc
  | _, .ex f => f.hasSuccEqSucc
  | _, .and a b => a.hasSuccEqSucc || b.hasSuccEqSucc

/-- Any formula containing `S(a) = S(b)` is equivalent to a strictly smaller formula. -/
theorem Formula.exists_smaller_of_hasSuccEqSucc :
    ∀ {d : Nat} (φ : Formula d), φ.hasSuccEqSucc = true →
      ∃ ψ : Formula d, ψ.size < φ.size ∧ ∀ env, ψ.eval env ↔ φ.eval env
  | _, .eq (.succ a) (.succ b), _ =>
    ⟨.eq a b, by simp [Formula.size, Term.size]; omega,
      fun env => by simp [Formula.eval, Term.eval]⟩
  | _, .eq .zero _, h | _, .eq (.var _) _, h | _, .eq (.add _ _) _, h | _, .eq (.mul _ _) _, h
  | _, .eq (.succ _) .zero, h | _, .eq (.succ _) (.var _), h
  | _, .eq (.succ _) (.add _ _), h | _, .eq (.succ _) (.mul _ _), h => by
    simp [Formula.hasSuccEqSucc] at h
  | _, .not f, h => by
    obtain ⟨f', hsz, hev⟩ := Formula.exists_smaller_of_hasSuccEqSucc f h
    exact ⟨.not f', by simp [Formula.size]; omega, fun env => not_congr (hev env)⟩
  | _, .ex f, h => by
    obtain ⟨f', hsz, hev⟩ := Formula.exists_smaller_of_hasSuccEqSucc f h
    exact ⟨.ex f', by simp [Formula.size]; omega,
      fun env => exists_congr fun v => hev (extendEnv v env)⟩
  | _, .and a b, h => by
    simp only [Formula.hasSuccEqSucc, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨a', hsz, hev⟩ := Formula.exists_smaller_of_hasSuccEqSucc a ha
      exact ⟨.and a' b, by simp [Formula.size]; omega,
        fun env => and_congr (hev env) Iff.rfl⟩
    · obtain ⟨b', hsz, hev⟩ := Formula.exists_smaller_of_hasSuccEqSucc b hb
      exact ⟨.and a b', by simp [Formula.size]; omega,
        fun env => and_congr Iff.rfl (hev env)⟩

/-- `p.Matches φ` means `φ` is a pruned formula (without `S(a) = S(b)`, left-assoc, unsorted chains, or `a ∧ ¬a`) covered by `p`. -/
def PFormula.Matches : {d : Nat} → PFormula d → Formula d → Prop
  | d, .hole s k, φ =>
    φ ∈ enumPrunedFormulas d s ∧ k.Allows φ ∧ φ.hasSuccEqSucc = false ∧
    φ.hasLeftAssoc = false ∧ φ.hasUnsortedChain = false ∧ φ.hasAndContra = false
  | _, .eq pa pb, .eq a b =>
    pa.Matches a ∧ pb.Matches b ∧ !(a.isSucc && b.isSucc) = true ∧
    ((a.isZero = true ∧ b.isZero = true) ∨ a.size < b.size ∨ (a.size = b.size ∧ a.cmp b = .lt))
  | _, .not pf, .not f => pf.Matches f ∧ f.isNot = false
  | _, .and pa pb, .and a b =>
    pa.Matches a ∧ pb.Matches b ∧ a.isTautZero = false ∧ b.isTautZero = false ∧
    (a.size < b.size ∨ (a.size = b.size ∧ a.cmp b = .lt)) ∧
    (a == .not b) = false ∧ (b == .not a) = false ∧ a.andChainOk b = true
  | _, .ex pf, .ex f => pf.Matches f ∧ f.usesVarAt 0 = true ∧ f.isSplittableAnd = false
  | _, _, _ => False

private theorem no_addArg_size_two {d : Nat} {t : Term d}
    (ht : t ∈ enumPrunedTerms d 2) (hallow : TermKind.addArg.Allows t) : False := by
  rw [show (2 : Nat) = 0 + 2 from rfl, dfs_enumPrunedTerms_step] at ht
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ht
  rcases ht with ⟨u, _, rfl⟩ | ⟨sa, hsa, a, ha, _⟩
  · exact absurd hallow.2 (by simp [Term.isSucc])
  · have : sa = 0 := by omega
    subst this
    simp [enumPrunedTerms, enumPrunedTermsTable] at ha

private theorem PTerm.expandHole_complete {d s : Nat} {k : TermKind} {minTag : Nat} {t : Term d}
    (ht : t ∈ enumPrunedTerms d s) (hk : k.Allows t) (hla : t.hasLeftAssoc = false)
    (huc : t.hasUnsortedChain = false) (htag : minTag ≤ t.cmpTag) :
    ∃ p' ∈ PTerm.expandHole d s k minTag, p'.Matches t := by
  match s with
  | 0 => simp [enumPrunedTerms, enumPrunedTermsTable] at ht
  | 1 =>
    simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨i, hi, rfl⟩
    · have hkany : (k == .any || k == .noSucc) = true := by
        cases k with
        | any => rfl
        | noSucc => rfl
        | addArg => exact absurd hk.1 (by simp [Term.isZero])
        | addLeft => exact absurd hk.1 (by simp [Term.isZero])
        | mulArg => exact absurd hk.1 (by simp [Term.isZero])
        | mulLeft => exact absurd hk.1 (by simp [Term.isZero])
      have hmt : minTag = 0 := by simp [Term.cmpTag] at htag; omega
      refine ⟨.zero, ?_, trivial⟩
      simp [PTerm.expandHole, hkany, hmt]
    · have hmt : minTag ≤ 1 := by simpa [Term.cmpTag] using htag
      refine ⟨.var i, ?_, rfl⟩
      simp only [PTerm.expandHole, List.mem_append, hmt, ↓reduceIte, List.mem_map]
      right; exact ⟨i, hi, rfl⟩
  | s' + 2 =>
    rw [dfs_enumPrunedTerms_step] at ht
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ht
    rcases ht with ⟨u, hu, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
    · have hforb : (k == .noSucc || k == .addArg || k == .addLeft) = false := by
        cases k with
        | any => rfl
        | noSucc => exact absurd hk (by simp [TermKind.Allows, Term.isSucc])
        | addArg => exact absurd hk.2 (by simp [Term.isSucc])
        | addLeft => exact absurd hk.2.1 (by simp [Term.isSucc])
        | mulArg => rfl
        | mulLeft => rfl
      have hmt : ¬ (minTag > 2) := by simp [Term.cmpTag] at htag; omega
      simp only [Term.hasLeftAssoc] at hla
      simp only [Term.hasUnsortedChain] at huc
      cases hs0 : (s' == 0) with
      | false =>
        refine ⟨.succ (.hole (s' + 1) .any), ?_, ⟨hu, trivial, hla, huc⟩⟩
        simp [PTerm.expandHole, hforb, hmt, hs0]
      | true =>
        have hs0' : s' = 0 := beq_iff_eq.mp hs0
        subst hs0'
        cases hkm : (k == .mulArg || k == .mulLeft) with
        | false =>
          refine ⟨.succ (.hole 1 .any), ?_, ⟨hu, trivial, hla, huc⟩⟩
          simp [PTerm.expandHole, hforb, hmt, hkm]
        | true =>
          have hnot1 : (Term.succ u).isOne = false := by
            cases k with
            | mulArg => exact hk.2
            | mulLeft => exact hk.2.1
            | any | noSucc | addArg | addLeft => simp at hkm
          simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
            List.mem_cons, List.mem_map] at hu
          rcases hu with rfl | ⟨i, hi, rfl⟩
          · exact absurd hnot1 (by simp [Term.isOne])
          · refine ⟨.succ (.var i), ?_, rfl⟩
            simp only [PTerm.expandHole, List.mem_append, hforb, hmt, hkm]
            left; left
            simp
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
            have ha_sz := dfs_enumPrunedTerms_size_eq sa d ha
            have hb_sz := dfs_enumPrunedTerms_size_eq (s' + 1 - sa) d hb
            have hsa_ne0 : sa ≠ 0 := by intro h0; subst h0; simp [enumPrunedTerms, enumPrunedTermsTable] at ha
            have hord' : a.size < b.size ∨ (a.size = b.size ∧ a.cmp b ≠ .gt) := by
              rw [ha_sz, hb_sz]
              simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hord
              rcases hord with hlt | hcmp
              · exact Or.inl hlt
              · by_cases hlt : sa < s' + 1 - sa
                · exact Or.inl hlt
                · exact Or.inr ⟨by omega, hcmp⟩
            simp only [List.mem_append] at hrest2
            rcases hrest2 with hadd | hmul
            · split at hadd
              · simp at hadd
              · rename_i hns
                simp only [List.mem_singleton] at hadd; subst hadd
                have hmt : ¬ (minTag > 3) := by simp [Term.cmpTag] at htag; omega
                have hknal : (k == .addLeft) = false := by
                  cases k with
                  | addLeft => exact absurd hk.2.2 (by simp [Term.isAdd])
                  | any | noSucc | addArg | mulArg | mulLeft => rfl
                simp only [Term.hasLeftAssoc, Bool.or_eq_false_iff] at hla
                simp only [Term.hasUnsortedChain, Bool.or_eq_false_iff] at huc
                simp only [Bool.or_eq_true, not_or] at hns
                have hallow_a : TermKind.addLeft.Allows a :=
                  ⟨Bool.eq_false_iff.mpr haz, Bool.eq_false_iff.mpr hns.1, hla.1.1⟩
                have hallow_b : TermKind.addArg.Allows b :=
                  ⟨Bool.eq_false_iff.mpr hbz, Bool.eq_false_iff.mpr hns.2⟩
                have hsa_ne2 : sa ≠ 2 := by
                  intro h2; subst h2; exact no_addArg_size_two ha ⟨hallow_a.1, hallow_a.2.1⟩
                have hsb_ne2 : s' + 1 - sa ≠ 2 := by
                  intro h2; rw [h2] at hb; exact no_addArg_size_two hb hallow_b
                have hcond_add : (k == .addLeft || decide (minTag > 3)) = false := by
                  simp [hknal, hmt]
                have hch : a.addChainOk b = true := by
                  cases b with
                  | add b1 b2 => simpa [Term.addChainOk] using huc.2
                  | _ => rfl
                refine ⟨.add (.hole sa .addLeft) (.hole (s' + 1 - sa) .addArg), ?_,
                  ⟨⟨ha, hallow_a, hla.1.2, huc.1.1⟩, ⟨hb, hallow_b, hla.2, huc.1.2⟩, hord', hch⟩⟩
                simp only [PTerm.expandHole, List.mem_append, hcond_add, Bool.false_eq_true, ↓reduceIte]
                left; right
                simp only [expandAddPairs, List.mem_flatMap, List.mem_range]
                refine ⟨sa, hsa, ?_⟩
                have hcond : (sa == 0 || sa == 2 || s' + 1 - sa == 2) = false := by
                  simp [beq_eq_false_iff_ne, hsa_ne0, hsa_ne2, hsb_ne2]
                simp [hcond]
            · split at hmul
              · simp at hmul
              · rename_i hn1
                simp only [List.mem_singleton] at hmul; subst hmul
                have hknml : (k == .mulLeft) = false := by
                  cases k with
                  | mulLeft => exact absurd hk.2.2 (by simp [Term.isMul])
                  | any | noSucc | addArg | addLeft | mulArg => rfl
                simp only [Term.hasLeftAssoc, Bool.or_eq_false_iff] at hla
                simp only [Term.hasUnsortedChain, Bool.or_eq_false_iff] at huc
                simp only [Bool.or_eq_true, not_or] at hn1
                have hallow_a : TermKind.mulLeft.Allows a :=
                  ⟨Bool.eq_false_iff.mpr haz, Bool.eq_false_iff.mpr hn1.1, hla.1.1⟩
                have hallow_b : TermKind.mulArg.Allows b :=
                  ⟨Bool.eq_false_iff.mpr hbz, Bool.eq_false_iff.mpr hn1.2⟩
                have hch : a.mulChainOk b = true := by
                  cases b with
                  | mul b1 b2 => simpa [Term.mulChainOk] using huc.2
                  | _ => rfl
                refine ⟨.mul (.hole sa .mulLeft) (.hole (s' + 1 - sa) .mulArg), ?_,
                  ⟨⟨ha, hallow_a, hla.1.2, huc.1.1⟩, ⟨hb, hallow_b, hla.2, huc.1.2⟩, hord', hch⟩⟩
                simp only [PTerm.expandHole, List.mem_append, hknml, Bool.false_eq_true, ↓reduceIte]
                right
                simp only [expandMulPairs, List.mem_flatMap, List.mem_range]
                refine ⟨sa, hsa, ?_⟩
                have hcond : (sa == 0) = false := beq_eq_false_iff_ne.mpr hsa_ne0
                simp [hcond]
          · simp at hrest2

theorem PTerm.stepExpand_complete {d : Nat} (p : PTerm d) :
    ∀ {t : Term d}, p.Matches t →
      (p.stepExpand = .inl t) ∨
      (∃ cs, p.stepExpand = .inr cs ∧ ∃ p' ∈ cs, p'.Matches t) := by
  induction p with
  | hole s k =>
    intro t ⟨ht, hk, hla, huc⟩
    right
    refine ⟨PTerm.expandHole d s k 0, rfl, PTerm.expandHole_complete ht hk hla huc (Nat.zero_le _)⟩
  | zero =>
    intro t ht; cases t <;> simp [PTerm.Matches] at ht; exact Or.inl rfl
  | var i =>
    intro t ht; cases t <;> simp [PTerm.Matches] at ht; subst ht; exact Or.inl rfl
  | succ p ih =>
    intro t ht
    cases t with
    | succ t' =>
      rcases ih ht with h1 | ⟨cs, h2, p', hp', hmt⟩
      · exact Or.inl (by simp [PTerm.stepExpand, h1])
      · exact Or.inr ⟨cs.map .succ, by simp [PTerm.stepExpand, h2],
          .succ p', List.mem_map.mpr ⟨p', hp', rfl⟩, hmt⟩
    | _ => simp [PTerm.Matches] at ht
  | add pa pb iha ihb =>
    intro t ht
    cases t with
    | add a b =>
      rcases ht with ⟨hma, hmb, hord, hch⟩
      rcases iha hma with ha1 | ⟨csa, ha2, pa', hpa', hma'⟩
      · cases pb with
        | hole sb kb =>
          rcases hmb with ⟨hb_mem, hb_allow, hb_la, hb_uc⟩
          have hb_sz := dfs_enumPrunedTerms_size_eq sb d hb_mem
          have htag : (if a.size == sb then a.cmpTag else 0) ≤ b.cmpTag := by
            split
            · rename_i heq
              have hsz_eq : a.size = b.size := by rw [hb_sz]; exact beq_iff_eq.mp heq
              rcases hord with hlt | ⟨_, hcmp⟩
              · omega
              · exact Term.cmpTag_le_of_cmp_ne_gt a b hcmp
            · exact Nat.zero_le _
          obtain ⟨pb', hpb', hmb'⟩ := PTerm.expandHole_complete hb_mem hb_allow hb_la hb_uc htag
          exact Or.inr ⟨(PTerm.expandHole d sb kb (if a.size == sb then a.cmpTag else 0)).map (PTerm.add pa),
            by simp [PTerm.stepExpand, ha1],
            .add pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hord, hch⟩⟩
        | zero | var _ | succ _ | add _ _ | mul _ _ =>
          rcases ihb hmb with hb1 | ⟨csb, hb2, pb', hpb', hmb'⟩
          · have hcond : (decide (a.size < b.size) || (a.size == b.size && (a.cmp b != .gt))) = true := by
              rcases hord with hlt | ⟨heq, hcmp⟩
              · simp [hlt]
              · simp [heq, hcmp]
            refine Or.inl ?_
            rw [PTerm.stepExpand, ha1, hb1]
            simp [hcond, hch]
          · refine Or.inr ⟨csb.map (PTerm.add pa), ?_,
              .add pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hord, hch⟩⟩
            rw [PTerm.stepExpand, ha1, hb2]
      · exact Or.inr ⟨csa.map fun a' => .add a' pb, by simp [PTerm.stepExpand, ha2],
          .add pa' pb, List.mem_map.mpr ⟨pa', hpa', rfl⟩, ⟨hma', hmb, hord, hch⟩⟩
    | _ => simp [PTerm.Matches] at ht
  | mul pa pb iha ihb =>
    intro t ht
    cases t with
    | mul a b =>
      rcases ht with ⟨hma, hmb, hord, hch⟩
      rcases iha hma with ha1 | ⟨csa, ha2, pa', hpa', hma'⟩
      · cases pb with
        | hole sb kb =>
          rcases hmb with ⟨hb_mem, hb_allow, hb_la, hb_uc⟩
          have hb_sz := dfs_enumPrunedTerms_size_eq sb d hb_mem
          have htag : (if a.size == sb then a.cmpTag else 0) ≤ b.cmpTag := by
            split
            · rename_i heq
              have hsz_eq : a.size = b.size := by rw [hb_sz]; exact beq_iff_eq.mp heq
              rcases hord with hlt | ⟨_, hcmp⟩
              · omega
              · exact Term.cmpTag_le_of_cmp_ne_gt a b hcmp
            · exact Nat.zero_le _
          obtain ⟨pb', hpb', hmb'⟩ := PTerm.expandHole_complete hb_mem hb_allow hb_la hb_uc htag
          exact Or.inr ⟨(PTerm.expandHole d sb kb (if a.size == sb then a.cmpTag else 0)).map (PTerm.mul pa),
            by simp [PTerm.stepExpand, ha1],
            .mul pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hord, hch⟩⟩
        | zero | var _ | succ _ | add _ _ | mul _ _ =>
          rcases ihb hmb with hb1 | ⟨csb, hb2, pb', hpb', hmb'⟩
          · have hcond : (decide (a.size < b.size) || (a.size == b.size && (a.cmp b != .gt))) = true := by
              rcases hord with hlt | ⟨heq, hcmp⟩
              · simp [hlt]
              · simp [heq, hcmp]
            refine Or.inl ?_
            rw [PTerm.stepExpand, ha1, hb1]
            simp [hcond, hch]
          · refine Or.inr ⟨csb.map (PTerm.mul pa), ?_,
              .mul pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hord, hch⟩⟩
            rw [PTerm.stepExpand, ha1, hb2]
      · exact Or.inr ⟨csa.map fun a' => .mul a' pb, by simp [PTerm.stepExpand, ha2],
          .mul pa' pb, List.mem_map.mpr ⟨pa', hpa', rfl⟩, ⟨hma', hmb, hord, hch⟩⟩
    | _ => simp [PTerm.Matches] at ht

private theorem not_both_succ_of_hasSuccEqSucc_false {d : Nat} {a b : Term d}
    (h : (Formula.eq a b).hasSuccEqSucc = false) : !(a.isSucc && b.isSucc) = true := by
  cases a <;> cases b <;> simp [Formula.hasSuccEqSucc, Term.isSucc] at h ⊢

private theorem PFormula.expandHole_complete {d s : Nat} {k : FormKind} {φ : Formula d}
    (hφ : φ ∈ enumPrunedFormulas d s) (hk : k.Allows φ) (hns : φ.hasSuccEqSucc = false)
    (hla : φ.hasLeftAssoc = false) (huc : φ.hasUnsortedChain = false)
    (hct : φ.hasAndContra = false) :
    ∃ p' ∈ PFormula.expandHole d s k, p'.Matches φ := by
  have hge3 : 3 ≤ s := by
    have := φ.size_ge_three
    have := dfs_enumPrunedFormulas_size_eq s d hφ
    omega
  match s with
  | 0 | 1 | 2 => omega
  | s'' + 3 =>
    have hs'eq : s'' + 3 = (s'' + 2) + 1 := by omega
    rw [hs'eq, enumPrunedFormulas_step] at hφ
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hφ
    rcases hφ with (((htaut | heq) | hnot) | hex) | hand
    · split at htaut
      · rename_i hs2
        simp only [List.mem_singleton] at htaut; subst htaut
        have hknt : k ≠ .noTaut := by
          intro h; subst h; exact absurd hk (by simp [FormKind.Allows, Formula.isTautZero])
        have hkal : k ≠ .andLeft := by
          intro h; subst h; exact absurd hk.1 (by simp [Formula.isTautZero])
        refine ⟨.eq .zero .zero, ?_, ⟨trivial, trivial, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        have hknt_b : (k != .noTaut) = true := bne_iff_ne.mpr hknt
        have hkal_b : (k != .andLeft) = true := bne_iff_ne.mpr hkal
        simp [PFormula.expandHole, hs2, hknt_b, hkal_b]
      · simp at htaut
    · rcases heq with ⟨sa, hsa, a, ha, b, hb, hrest⟩
      split at hrest
      · rename_i hord
        simp only [List.mem_singleton] at hrest; subst hrest
        have ha_sz := dfs_enumPrunedTerms_size_eq sa d ha
        have hb_sz := dfs_enumPrunedTerms_size_eq (s'' + 2 - sa) d hb
        have hsa_ne0 : sa ≠ 0 := by intro h0; subst h0; simp [enumPrunedTerms, enumPrunedTermsTable] at ha
        have hns' := not_both_succ_of_hasSuccEqSucc_false hns
        have hord' : (a.isZero = true ∧ b.isZero = true) ∨ a.size < b.size ∨
            (a.size = b.size ∧ a.cmp b = .lt) := by
          rw [ha_sz, hb_sz]
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
          rcases hord with hlt | hcmp
          · exact Or.inr (Or.inl hlt)
          · by_cases hlt : sa < s'' + 2 - sa
            · exact Or.inr (Or.inl hlt)
            · exact Or.inr (Or.inr ⟨by omega, hcmp⟩)
        simp only [Formula.hasLeftAssoc, Bool.or_eq_false_iff] at hla
        simp only [Formula.hasUnsortedChain, Bool.or_eq_false_iff] at huc
        refine ⟨.eq (.hole sa .any) (.hole (s'' + 2 - sa) .any), ?_,
          by exact ⟨⟨ha, trivial, hla.1, huc.1⟩, ⟨hb, trivial, hla.2, huc.2⟩, hns', hord'⟩⟩
        simp only [PFormula.expandHole, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; left; right
        refine ⟨sa, hsa, ?_⟩
        have hcond : (sa == 0) = false := beq_eq_false_iff_ne.mpr hsa_ne0
        simp [hcond]
      · simp at hrest
    · rcases hnot with ⟨f, hf, hrest⟩
      split at hrest
      · simp at hrest
      · rename_i hfn
        simp only [List.mem_singleton] at hrest; subst hrest
        have hkn : k ≠ .noNot := by
          intro h; subst h; exact absurd hk (by simp [FormKind.Allows, Formula.isNot])
        have hf_ge3 : 3 ≤ s'' + 2 := by
          have := f.size_ge_three; have := dfs_enumPrunedFormulas_size_eq (s'' + 2) d hf; omega
        have hfn' : f.isNot = false := Bool.eq_false_iff.mpr hfn
        refine ⟨.not (.hole (s'' + 2) .noNot), ?_, by exact ⟨⟨hf, hfn', hns, hla, huc, hct⟩, hfn'⟩⟩
        have hkn_b : (k != .noNot) = true := bne_iff_ne.mpr hkn
        simp [PFormula.expandHole, hkn_b, hf_ge3]
    · rcases hex with ⟨f, hf, hrest⟩
      split at hrest
      · rename_i hgood
        simp only [List.mem_singleton] at hrest; subst hrest
        have hf_ge3 : 3 ≤ s'' + 2 := by
          have := f.size_ge_three; have := dfs_enumPrunedFormulas_size_eq (s'' + 2) (d + 1) hf; omega
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgood
        refine ⟨.ex (.hole (s'' + 2) .any), ?_, by exact ⟨⟨hf, trivial, hns, hla, huc, hct⟩, hgood.1, hgood.2⟩⟩
        simp [PFormula.expandHole, hf_ge3]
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
            have hkal : (k == .andLeft) = false := by
              cases k with
              | andLeft => exact absurd hk.2 (by simp [Formula.isAnd])
              | any | noNot | noTaut => rfl
            simp only [Formula.hasSuccEqSucc, Bool.or_eq_false_iff] at hns
            simp only [Formula.hasLeftAssoc, Bool.or_eq_false_iff] at hla
            simp only [Formula.hasUnsortedChain, Bool.or_eq_false_iff] at huc
            simp only [Formula.hasAndContra, Bool.or_eq_false_iff] at hct
            have ha_sz := dfs_enumPrunedFormulas_size_eq sa d ha
            have hb_sz := dfs_enumPrunedFormulas_size_eq (s'' + 2 - sa) d hb
            have hsa_ge3 : ¬ (sa < 3) := by have := a.size_ge_three; omega
            have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
            have hnb' : b.isTautZero = false := Bool.eq_false_iff.mpr hnb
            have hord' : a.size < b.size ∨ (a.size = b.size ∧ a.cmp b = .lt) := by
              rw [ha_sz, hb_sz]
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
              rcases hord with hlt | hcmp
              · exact Or.inl hlt
              · by_cases hlt : sa < s'' + 2 - sa
                · exact Or.inl hlt
                · exact Or.inr ⟨by omega, hcmp⟩
            have hch : a.andChainOk b = true := by
              cases b with
              | and b1 b2 => simpa [Formula.andChainOk] using huc.2
              | _ => rfl
            refine ⟨.and (.hole sa .andLeft) (.hole (s'' + 2 - sa) .noTaut), ?_,
              by exact ⟨⟨ha, ⟨hna', hla.1.1⟩, hns.1, hla.1.2, huc.1.1, hct.1.2⟩,
                ⟨hb, hnb', hns.2, hla.2, huc.1.2, hct.2⟩, hna', hnb', hord',
                hct.1.1.1, hct.1.1.2, hch⟩⟩
            simp only [PFormula.expandHole, List.mem_append, List.mem_flatMap, List.mem_range,
              hkal, Bool.false_eq_true, ↓reduceIte]
            right
            exact ⟨sa, hsa, by simp [hsa_ge3]⟩
          · simp at hrest2

theorem PFormula.stepExpand_complete :
    ∀ {d : Nat} (p : PFormula d) {φ : Formula d}, p.Matches φ →
      (p.stepExpand = .inl φ) ∨
      (∃ cs, p.stepExpand = .inr cs ∧ ∃ p' ∈ cs, p'.Matches φ)
  | d, .hole s k, φ, ⟨hφ, hk, hns, hla, huc, hct⟩ =>
    Or.inr ⟨PFormula.expandHole d s k, rfl, PFormula.expandHole_complete hφ hk hns hla huc hct⟩
  | d, .eq pa pb, φ, h => by
    cases φ with
    | eq a b =>
      rcases h with ⟨hma, hmb, hns, hord⟩
      rcases PTerm.stepExpand_complete pa hma with ha1 | ⟨csa, ha2, pa', hpa', hma'⟩
      · cases pb with
        | hole sb kb =>
          rcases hmb with ⟨hb_mem, hb_allow, hb_la, hb_uc⟩
          have hb_sz := dfs_enumPrunedTerms_size_eq sb d hb_mem
          have htag : (if a.size == sb then a.cmpTag else 0) ≤ b.cmpTag := by
            split
            · rename_i heq
              have hsz_eq : a.size = b.size := by rw [hb_sz]; exact beq_iff_eq.mp heq
              rcases hord with ⟨hz1, hz2⟩ | hlt | ⟨_, hcmp⟩
              · cases a <;> cases b <;> simp [Term.isZero, Term.cmpTag] at hz1 hz2 ⊢
              · omega
              · exact Term.cmpTag_le_of_cmp_ne_gt a b (by simp [hcmp])
            · exact Nat.zero_le _
          have hb_allow' : (if a.isSucc && kb == .any then TermKind.noSucc else kb).Allows b := by
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              simp only [TermKind.Allows]
              simp only [hcond.1, Bool.true_and, Bool.not_eq_true'] at hns
              exact hns
            · exact hb_allow
          obtain ⟨pb', hpb', hmb'⟩ := PTerm.expandHole_complete hb_mem hb_allow' hb_la hb_uc htag
          exact Or.inr ⟨(PTerm.expandHole d sb (if a.isSucc && kb == .any then .noSucc else kb)
              (if a.size == sb then a.cmpTag else 0)).map (PFormula.eq pa),
            by simp [PFormula.stepExpand, ha1],
            .eq pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hns, hord⟩⟩
        | zero | var _ | succ _ | add _ _ | mul _ _ =>
          rcases PTerm.stepExpand_complete _ hmb with hb1 | ⟨csb, hb2, pb', hpb', hmb'⟩
          · refine Or.inl ?_
            rw [PFormula.stepExpand, ha1, hb1]
            simp at hns
            rcases hord with ⟨hz1, hz2⟩ | hlt | ⟨heq, hcmp⟩
            · simp [hns, hz1, hz2]
            · simp [hns, hlt]
            · simp [hns, heq, hcmp]
          · refine Or.inr ⟨csb.map (PFormula.eq pa), ?_,
              .eq pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hns, hord⟩⟩
            rw [PFormula.stepExpand, ha1, hb2]
      · exact Or.inr ⟨csa.map fun a' => .eq a' pb, by simp [PFormula.stepExpand, ha2],
          .eq pa' pb, List.mem_map.mpr ⟨pa', hpa', rfl⟩, ⟨hma', hmb, hns, hord⟩⟩
    | _ => simp [PFormula.Matches] at h
  | _, .not pf, φ, h => by
    cases φ with
    | not f =>
      rcases h with ⟨hmf, hfn⟩
      rcases PFormula.stepExpand_complete pf hmf with hf1 | ⟨cs, hf2, pf', hpf', hmf'⟩
      · exact Or.inl (by simp [PFormula.stepExpand, hf1, hfn])
      · exact Or.inr ⟨cs.map .not, by simp [PFormula.stepExpand, hf2],
          .not pf', List.mem_map.mpr ⟨pf', hpf', rfl⟩, ⟨hmf', hfn⟩⟩
    | _ => simp [PFormula.Matches] at h
  | _, .and pa pb, φ, h => by
    cases φ with
    | and a b =>
      rcases h with ⟨hma, hmb, hna, hnb, hord, hnc1, hnc2, hch⟩
      rcases PFormula.stepExpand_complete pa hma with ha1 | ⟨csa, ha2, pa', hpa', hma'⟩
      · rcases PFormula.stepExpand_complete pb hmb with hb1 | ⟨csb, hb2, pb', hpb', hmb'⟩
        · have hcond : (decide (a.size < b.size) || (a.size == b.size && (a.cmp b == .lt))) = true := by
            rcases hord with hlt | ⟨heq, hcmp⟩
            · simp [hlt]
            · simp [heq, hcmp]
          exact Or.inl (by simp [PFormula.stepExpand, ha1, hb1, hna, hnb, hcond, hnc1, hnc2, hch])
        · exact Or.inr ⟨csb.map (PFormula.and pa), by simp [PFormula.stepExpand, ha1, hb2],
            .and pa pb', List.mem_map.mpr ⟨pb', hpb', rfl⟩, ⟨hma, hmb', hna, hnb, hord, hnc1, hnc2, hch⟩⟩
      · exact Or.inr ⟨csa.map fun a' => .and a' pb, by simp [PFormula.stepExpand, ha2],
          .and pa' pb, List.mem_map.mpr ⟨pa', hpa', rfl⟩, ⟨hma', hmb, hna, hnb, hord, hnc1, hnc2, hch⟩⟩
    | _ => simp [PFormula.Matches] at h
  | _, .ex pf, φ, h => by
    cases φ with
    | ex f =>
      rcases h with ⟨hmf, huse, hnsplit⟩
      cases pf with
      | and pa pb =>
        cases f with
        | and a b =>
          rcases hmf with ⟨hma, hmb, hna, hnb, hord, hnc1, hnc2, hch⟩
          simp only [Formula.isSplittableAnd, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnsplit
          rcases PFormula.stepExpand_complete pa hma with ha1 | ⟨csa, ha2, pa', hpa', hma'⟩
          · rcases PFormula.stepExpand_complete pb hmb with hb1 | ⟨csb, hb2, pb', hpb', hmb'⟩
            · have hcond : (decide (a.size < b.size) || (a.size == b.size && (a.cmp b == .lt))) = true := by
                rcases hord with hlt | ⟨heq, hcmp⟩
                · simp [hlt]
                · simp [heq, hcmp]
              exact Or.inl (by simp [PFormula.stepExpand, ha1, hb1, hna, hnb, hcond, hnc1, hnc2, hch, hnsplit.1, hnsplit.2])
            · exact Or.inr ⟨csb.map fun b' => .ex (.and pa b'),
                by simp [PFormula.stepExpand, ha1, hnsplit.1, hb2],
                .ex (.and pa pb'), List.mem_map.mpr ⟨pb', hpb', rfl⟩,
                ⟨⟨hma, hmb', hna, hnb, hord, hnc1, hnc2, hch⟩, huse, by simp [Formula.isSplittableAnd, hnsplit.1, hnsplit.2]⟩⟩
          · exact Or.inr ⟨csa.map fun a' => .ex (.and a' pb),
              by simp [PFormula.stepExpand, ha2],
              .ex (.and pa' pb), List.mem_map.mpr ⟨pa', hpa', rfl⟩,
              ⟨⟨hma', hmb, hna, hnb, hord, hnc1, hnc2, hch⟩, huse, by simp [Formula.isSplittableAnd, hnsplit.1, hnsplit.2]⟩⟩
        | _ => simp [PFormula.Matches] at hmf
      | hole _ _ | eq _ _ | not _ | ex _ =>
        rcases PFormula.stepExpand_complete _ hmf with hf1 | ⟨cs, hf2, pf', hpf', hmf'⟩
        · refine Or.inl ?_
          rw [PFormula.stepExpand]
          · rw [hf1]; simp [huse, hnsplit]
          · intro _ _ h; cases h
        · refine Or.inr ⟨cs.map .ex, ?_,
            .ex pf', List.mem_map.mpr ⟨pf', hpf', rfl⟩, ⟨hmf', huse, hnsplit⟩⟩
          rw [PFormula.stepExpand]
          · rw [hf2]
          · intro _ _ h; cases h
    | _ => simp [PFormula.Matches] at h

theorem PFormula.expandFormulaOnly_complete :
    ∀ {d : Nat} (p : PFormula d) {φ : Formula d}, p.Matches φ →
      ∃ p' ∈ p.expandFormulaOnly, p'.Matches φ
  | _, .hole _ _, _, h => PFormula.expandHole_complete h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  | _, .not pf, φ, h => by
    cases φ with
    | not f =>
      obtain ⟨pf', hpf', hmf'⟩ := PFormula.expandFormulaOnly_complete pf h.1
      exact ⟨.not pf', List.mem_map.mpr ⟨pf', hpf', rfl⟩, ⟨hmf', h.2⟩⟩
    | _ => simp [PFormula.Matches] at h
  | _, .ex pf, φ, h => by
    cases φ with
    | ex f =>
      obtain ⟨pf', hpf', hmf'⟩ := PFormula.expandFormulaOnly_complete pf h.1
      exact ⟨.ex pf', List.mem_map.mpr ⟨pf', hpf', rfl⟩, ⟨hmf', h.2.1, h.2.2⟩⟩
    | _ => simp [PFormula.Matches] at h
  | _, .eq _ _, _, h => ⟨_, by simp [PFormula.expandFormulaOnly], h⟩
  | _, .and _ _, _, h => ⟨_, by simp [PFormula.expandFormulaOnly], h⟩

theorem splitByPrefix_complete :
    ∀ (depth : Nat) (ps : List (PFormula 0)) {φ : Formula 0},
      (∃ p ∈ ps, p.Matches φ) → ∃ p' ∈ splitByPrefix depth ps, p'.Matches φ
  | 0, _, _, h => h
  | d + 1, ps, φ, ⟨p, hp, hm⟩ => by
    obtain ⟨p1, hp1, hm1⟩ := PFormula.expandFormulaOnly_complete p hm
    exact splitByPrefix_complete d (ps.flatMap PFormula.expandFormulaOnly)
      ⟨p1, List.mem_flatMap.mpr ⟨p, hp, hp1⟩, hm1⟩

theorem bfsExpandList_complete (ps : List (PFormula 0)) {φ : Formula 0}
    (h : ∃ p ∈ ps, p.Matches φ) :
    (∃ p' ∈ (bfsExpandList ps).1, p'.Matches φ) ∨ φ ∈ (bfsExpandList ps).2 := by
  induction ps with
  | nil => rcases h with ⟨_, hp, _⟩; simp at hp
  | cons p rest ih =>
    rcases h with ⟨q, hq, hmq⟩
    simp only [bfsExpandList, List.foldr_cons]
    rcases List.mem_cons.mp hq with hqp | hrest
    · subst hqp
      rcases PFormula.stepExpand_complete q hmq with hleaf | ⟨cs, hcs, p', hp', hmp'⟩
      · rw [hleaf]; exact Or.inr (List.mem_cons_self ..)
      · rw [hcs]; exact Or.inl ⟨p', List.mem_append_left _ hp', hmp'⟩
    · rcases ih ⟨q, hrest, hmq⟩ with ⟨p', hp', hmp'⟩ | hleaf
      · cases p.stepExpand with
        | inl _ => exact Or.inl ⟨p', hp', hmp'⟩
        | inr cs => exact Or.inl ⟨p', List.mem_append_right cs hp', hmp'⟩
      · cases p.stepExpand with
        | inl _ => exact Or.inr (List.mem_cons_of_mem _ hleaf)
        | inr _ => exact Or.inr hleaf

/-! ## 7. `SearchState` Invariant & Top-Level Soundness Harnesses -/

/-- Convenience: `φ` satisfies both the Rayo (`≤ kRayo`) and Mayo (`≤ kMayo`) bounds. -/
def BoundedRM (kRayo kMayo : Nat) (φ : Formula 0) : Prop :=
  (∀ m : Nat, UniqueSol φ m → m ≤ kRayo) ∧ (∀ m : Nat, MinSol φ m → m ≤ kMayo)

/-- `SearchState` invariant: every safe-pruned `φ` matching `root` is either already bounded,
    still covered by `st.pending`, or recorded in `st.holdouts`. -/
def SearchState.WF (kRayo kMayo : Nat) (root : PFormula 0) (st : SearchState) : Prop :=
  ∀ φ : Formula 0, root.Matches φ → φ.usesFreeVar = true → (!φ.hasDFSPrunable) = true →
    BoundedRM kRayo kMayo φ ∨ (∃ p ∈ st.pending, p.Matches φ) ∨ φ ∈ st.holdouts

theorem SearchState.init_WF (kRayo kMayo : Nat) (root : PFormula 0) :
    SearchState.WF kRayo kMayo root (SearchState.init root) := by
  intro φ hm _ _
  exact Or.inr (Or.inl ⟨root, List.mem_cons_self .., hm⟩)

theorem SearchState.step_WF {ds : List Decider} {k kRayo kMayo : Nat}
    (hkR : k ≤ kRayo) (hkM : k ≤ kMayo) {root : PFormula 0} {st : SearchState}
    (hwf : SearchState.WF kRayo kMayo root st) :
    SearchState.WF kRayo kMayo root (st.step ds .both k) := by
  cases st with
  | mk pending ho =>
    cases pending with
    | nil => exact hwf
    | cons p rest =>
      intro φ hm hfree hpr
      rcases hwf φ hm hfree hpr with hbd | ⟨q, hq, hmq⟩ | hho
      · exact Or.inl hbd
      · simp only [SearchState.step]
        rcases List.mem_cons.mp hq with hqp | hrest
        · subst hqp
          rcases PFormula.stepExpand_complete q hmq with hleaf | ⟨cs, hcs, p', hp', hmp'⟩
          · rw [hleaf]
            simp only [hfree, Bool.not_true, Bool.false_or]
            have hpr' : φ.hasDFSPrunable = false := Bool.eq_false_iff.mpr (by simpa using hpr)
            simp only [hpr', Bool.false_or]
            cases hb : (runPipeline ds .both k φ).bounds .both k with
            | true =>
              simp only [↓reduceIte]
              simp only [Verdict.bounds, Bool.and_eq_true] at hb
              exact Or.inl
                ⟨fun m hm' => Nat.le_trans
                  (Verdict.boundsRayo_sound (runPipeline_sound ds .both k φ) hb.1 m hm') hkR,
                 fun m hm' => Nat.le_trans
                  (Verdict.boundsMayo_sound (runPipeline_sound ds .both k φ) hb.2 m hm') hkM⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact Or.inr (Or.inr (List.mem_cons_self ..))
          · rw [hcs]
            exact Or.inr (Or.inl ⟨p', List.mem_append_left rest hp', hmp'⟩)
        · cases p.stepExpand with
          | inl φ₀ =>
            dsimp only
            split
            · exact Or.inr (Or.inl ⟨q, hrest, hmq⟩)
            · exact Or.inr (Or.inl ⟨q, hrest, hmq⟩)
          | inr cs =>
            exact Or.inr (Or.inl ⟨q, List.mem_append_right cs hrest, hmq⟩)
      · simp only [SearchState.step]
        cases p.stepExpand with
        | inl φ₀ =>
          dsimp only
          split
          · exact Or.inr (Or.inr hho)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem φ₀ hho))
        | inr _ => exact Or.inr (Or.inr hho)

theorem SearchState.steps_WF {ds : List Decider} {k kRayo kMayo : Nat}
    (hkR : k ≤ kRayo) (hkM : k ≤ kMayo) {root : PFormula 0} :
    ∀ (e : Nat) {st : SearchState},
      SearchState.WF kRayo kMayo root st →
      SearchState.WF kRayo kMayo root (st.steps ds .both k e)
  | 0, ⟨[], _⟩, hwf => hwf
  | 0, ⟨_ :: _, _⟩, hwf => SearchState.step_WF hkR hkM hwf
  | _ + 1, ⟨[], _⟩, hwf => hwf
  | e + 1, ⟨_ :: _, _⟩, hwf =>
    SearchState.steps_WF hkR hkM e (SearchState.steps_WF hkR hkM e hwf)

theorem SearchState.stepsIter_WF {ds : List Decider} {k kRayo kMayo : Nat}
    (hkR : k ≤ kRayo) (hkM : k ≤ kMayo) {root : PFormula 0} (e : Nat) :
    ∀ (m : Nat) {st : SearchState},
      SearchState.WF kRayo kMayo root st →
      SearchState.WF kRayo kMayo root (st.stepsIter ds .both k e m)
  | 0, _, hwf => hwf
  | _ + 1, ⟨[], _⟩, hwf => hwf
  | m + 1, ⟨_ :: _, _⟩, hwf =>
    SearchState.stepsIter_WF hkR hkM e m (SearchState.steps_WF hkR hkM e hwf)

/-- Chain a single checkpoint equality `st.steps ds .both k e = st'` into `SearchState.WF`. -/
theorem SearchState.wf_of_step_eq {ds : List Decider} {k kRayo kMayo e : Nat}
    (hkR : k ≤ kRayo) (hkM : k ≤ kMayo) {root : PFormula 0} {st st' : SearchState}
    (hwf : SearchState.WF kRayo kMayo root st)
    (heq : st.steps ds .both k e = st') :
    SearchState.WF kRayo kMayo root st' :=
  heq ▸ SearchState.steps_WF hkR hkM e hwf

/-- Conclude `BoundedRM` for every safe-pruned formula matching `root` once `st.pending = []`
    and every holdout in `st.holdouts` is proven bounded. -/
theorem boundedRM_of_WF_done {kRayo kMayo : Nat} {root : PFormula 0} {ho : List (Formula 0)}
    (hwf : SearchState.WF kRayo kMayo root ⟨[], ho⟩)
    (hho : ∀ φ ∈ ho, BoundedRM kRayo kMayo φ) :
    ∀ φ : Formula 0, root.Matches φ → φ.usesFreeVar = true → (!φ.hasDFSPrunable) = true →
      BoundedRM kRayo kMayo φ := by
  intro φ hm hfree hpr
  rcases hwf φ hm hfree hpr with hbd | ⟨_, hp, _⟩ | hmem
  · exact hbd
  · simp at hp
  · exact hho φ hmem

/-- Single-call convenience lemma: if `(SearchState.init root).steps ds .both k e = ⟨[], ho⟩`
    and all `φ ∈ ho` are bounded, then every safe-pruned formula matching `root` is bounded. -/
theorem boundedRM_of_dfs_root (ds : List Decider) (k kRayo kMayo e : Nat)
    (hkR : k ≤ kRayo) (hkM : k ≤ kMayo) (root : PFormula 0) (ho : List (Formula 0))
    (hrun : (SearchState.init root).steps ds .both k e = ⟨[], ho⟩)
    (hho : ∀ φ ∈ ho, BoundedRM kRayo kMayo φ) :
    ∀ φ : Formula 0, root.Matches φ → φ.usesFreeVar = true → (!φ.hasDFSPrunable) = true →
      BoundedRM kRayo kMayo φ := by
  have hwf := SearchState.steps_WF (ds := ds) hkR hkM e (SearchState.init_WF kRayo kMayo root)
  rw [hrun] at hwf
  exact boundedRM_of_WF_done hwf hho

/-- Horizontal split theorem: if `splitByPrefix depth [root]` produces sub-roots `rs` and
    every `r ∈ rs` is bounded (each potentially using its own hierarchy-specific deciders
    and checkpoint chain!), then `root` is bounded. -/
theorem boundedRM_of_splitByPrefix {kRayo kMayo : Nat} (depth : Nat) (root : PFormula 0)
    (hsub : ∀ r ∈ splitByPrefix depth [root],
      ∀ φ : Formula 0, r.Matches φ → φ.usesFreeVar = true → (!φ.hasDFSPrunable) = true →
        BoundedRM kRayo kMayo φ) :
    ∀ φ : Formula 0, root.Matches φ → φ.usesFreeVar = true → (!φ.hasDFSPrunable) = true →
      BoundedRM kRayo kMayo φ := by
  intro φ hm hfree hpr
  obtain ⟨r, hr, hmr⟩ := splitByPrefix_complete depth [root] ⟨root, List.mem_cons_self .., hm⟩
  exact hsub r hr φ hmr hfree hpr

/-! ## 8. Combined Completeness (`enumDFSSafe_step_equiv`) & Top-Level Harness -/

/-- Combined completeness theorem for `DFSEnum`: every size-`n` formula is either constant,
    equivalent to a strictly smaller formula, or equivalent to a right-associated,
    chain-sorted, `S(a)=S(b)`-free, contradiction-free, DFS-pruned formula in `enumPrunedFormulas 0 n`. -/
theorem enumDFSSafe_step_equiv (n : Nat) (φ : Formula 0) (h_size : φ.size = n) :
    (∀ m : Nat, Sat φ m ↔ Sat φ 0) ∨
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ ∀ m, Sat ψ m ↔ Sat φ m) ∨
    (∃ ψ : Formula 0, (PFormula.hole n .any).Matches ψ ∧
      ψ.usesFreeVar = true ∧ (!ψ.hasDFSPrunable) = true ∧ ∀ m, Sat ψ m ↔ Sat φ m) := by
  rcases enumPrunedSafeExact_step_equiv n φ h_size with hconst | hlt | ⟨ψ_init, hψ_init_mem, hψ_init_eq⟩
  · exact Or.inl hconst
  · exact Or.inr (Or.inl hlt)
  · simp only [enumPrunedSafeExact, enumPrunedExact, List.mem_filter] at hψ_init_mem
    obtain ⟨ψ₀, hψ₀_mem, hψ₀_eq, hψ₀_min⟩ :=
      exists_min_dfsLex (fun ψ => ∀ m, Sat ψ m ↔ Sat φ m) (enumPrunedFormulas 0 n)
        ⟨ψ_init, hψ_init_mem.1.1, hψ_init_eq⟩
    obtain ⟨hψ₀_sz, hψ₀_in⟩ := Formula.mem_imp_inPruned hψ₀_mem
    cases hfree : ψ₀.usesFreeVar with
    | false =>
      left; intro m
      rw [← hψ₀_eq m, ← hψ₀_eq 0]
      have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
        intro i hi; exfalso; omega
      exact Formula.eval_iff_of_not_usesFreeVar ψ₀ hagree hfree
    | true =>
      cases hst : ψ₀.hasStrictPrunable with
      | true =>
        obtain ⟨ψ', hsz', hev'⟩ := Formula.exists_smaller_of_hasStrictPrunable ψ₀ hst
        exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
          fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
      | false =>
        cases hns : ψ₀.hasSuccEqSucc with
        | true =>
          obtain ⟨ψ', hsz', hev'⟩ := Formula.exists_smaller_of_hasSuccEqSucc ψ₀ hns
          exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
            fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
        | false =>
          cases hct : ψ₀.hasAndContra with
          | true =>
            obtain ⟨ψ', hsz', hev'⟩ := Formula.exists_smaller_of_hasAndContra ψ₀ hct
            exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
              fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
          | false =>
            cases htn : ψ₀.hasTrivialExNotEq with
            | true =>
              obtain ⟨ψ', hsz', hev'⟩ := Formula.exists_smaller_of_hasTrivialExNotEq ψ₀ htn
              exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
                fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
            | false =>
              cases hdeep : ψ₀.hasDeepSplittableEx with
              | true =>
                rcases Formula.betterEx_of_hasDeepSplittableEx ψ₀ hψ₀_in hdeep with
                  ⟨ψ', hsz', hev'⟩ | ⟨ψ', hsz', hψ'in, hex', hev', _, _, _⟩
                · exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
                    fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
                · have hψ'_mem : ψ' ∈ enumPrunedFormulas 0 n := by
                    rw [← hψ₀_sz, ← hsz']; exact Formula.inPruned_imp_mem ψ' hψ'in
                  exact absurd (Or.inl hex')
                    (hψ₀_min ψ' hψ'_mem (fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)))
              | false =>
                cases hla : ψ₀.hasLeftAssoc with
                | true =>
                  rcases Formula.better_of_hasLeftAssoc ψ₀ hψ₀_in hdeep hla with
                    ⟨ψ', hsz', hev'⟩ | ⟨ψ', hsz', hψ'in, hlt', hev', _, _, _, _⟩
                  · exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
                      fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
                  · have hψ'_mem : ψ' ∈ enumPrunedFormulas 0 n := by
                      rw [← hψ₀_sz, ← hsz']; exact Formula.inPruned_imp_mem ψ' hψ'in
                    exact absurd hlt'
                      (hψ₀_min ψ' hψ'_mem (fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)))
                | false =>
                  cases huc : ψ₀.hasUnsortedChain with
                  | true =>
                    rcases Formula.better_of_hasUnsortedChain ψ₀ hψ₀_in hdeep huc with
                      ⟨ψ', hsz', hev'⟩ | ⟨ψ', hsz', hψ'in, hlt', hev', _, _, _, _⟩
                    · exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
                        fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
                    · have hψ'_mem : ψ' ∈ enumPrunedFormulas 0 n := by
                        rw [← hψ₀_sz, ← hsz']; exact Formula.inPruned_imp_mem ψ' hψ'in
                      exact absurd hlt'
                        (hψ₀_min ψ' hψ'_mem (fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)))
                  | false =>
                    cases hsw : ψ₀.hasCanonSwapPrunable with
                    | true =>
                      rcases Formula.better_of_hasCanonSwapPrunable ψ₀ hψ₀_in hdeep hsw with
                        ⟨ψ', hsz', hev'⟩ | ⟨ψ', hsz', hψ'in, hlt', hev', _, _, _, _⟩
                      · exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
                          fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)⟩)
                      · have hψ'_mem : ψ' ∈ enumPrunedFormulas 0 n := by
                          rw [← hψ₀_sz, ← hsz']; exact Formula.inPruned_imp_mem ψ' hψ'in
                        exact absurd hlt'
                          (hψ₀_min ψ' hψ'_mem (fun m => (hev' (fun _ => m)).trans (hψ₀_eq m)))
                    | false =>
                      exact Or.inr (Or.inr ⟨ψ₀, ⟨hψ₀_mem, trivial, hns, hla, huc, hct⟩, hfree,
                        by simp [Formula.hasDFSPrunable, hst, htn, hdeep, hsw], hψ₀_eq⟩)

/-- Top-level drop-in replacement for `isRayoAndMayoFOA_of_pipeline` using `DFSEnum`:
    bridges directly to `enumDFSSafe_step_equiv`. -/
theorem isRayoAndMayoFOA_of_dfs (n kRayo kMayo : Nat)
    (champRayo champMayo : Formula 0)
    (h_sizeR : champRayo.size = n) (h_champR : UniqueSol champRayo kRayo)
    (h_sizeM : champMayo.size = n) (h_champM : MinSol champMayo kMayo)
    (h_prevR : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ kRayo)
    (h_prevM : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ kMayo)
    (h_root : ∀ φ : Formula 0, (PFormula.hole n .any).Matches φ →
      φ.usesFreeVar = true → (!φ.hasDFSPrunable) = true → BoundedRM kRayo kMayo φ) :
    IsRayoFOA n kRayo ∧ IsMayoFOA n kMayo := by
  constructor
  · refine ⟨⟨champRayo, h_sizeR, h_champR⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumDFSSafe_step_equiv n φ hφsz with hconst | ⟨s', hs', ψ, hψsz, heq⟩ | ⟨ψ, hψm, hfree, hpr, heq⟩
    · have h0 : Sat φ 0 := (hconst m).mp hm.1
      have h1 : Sat φ 1 := (hconst 1).mpr h0
      have := hm.2 0 h0; have := hm.2 1 h1; omega
    · have hψ : UniqueSol ψ m :=
        ⟨(heq m).mpr hm.1, fun m' hm' => hm.2 m' ((heq m').mp hm')⟩
      exact h_prevR s' hs' ψ hψsz m hψ
    · have hψ : UniqueSol ψ m :=
        ⟨(heq m).mpr hm.1, fun m' hm' => hm.2 m' ((heq m').mp hm')⟩
      exact (h_root ψ hψm hfree hpr).1 m hψ
  · refine ⟨⟨champMayo, h_sizeM, h_champM⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumDFSSafe_step_equiv n φ hφsz with hconst | ⟨s', hs', ψ, hψsz, heq⟩ | ⟨ψ, hψm, hfree, hpr, heq⟩
    · have h0 : Sat φ 0 := (hconst m).mp hm.1
      have := hm.2 0 h0; omega
    · have hψ : MinSol ψ m := minSol_of_equiv (fun x => (heq x).symm) hm
      exact h_prevM s' hs' ψ hψsz m hψ
    · have hψ : MinSol ψ m := minSol_of_equiv (fun x => (heq x).symm) hm
      exact (h_root ψ hψm hfree hpr).2 m hψ

end RayoFOA
