import RayoFOA.PrunedEnum2

/-!
# Full Soundness Proof for Rules 1–4 (`PrunedEnum2Sound`)

Note: Rule 3 (`∃y. (A ∧ B)` where `y ∉ A` or `y ∉ B`) is already built into
`PrunedEnum.lean` (`!f.isSplittableAnd`).
Rules 1 & 2 (`hasStrictPrunable`) are already proved sound in `PrunedEnum2.lean`.
This file proves **Rule 4** (canonical `∃y1. ∃y2` variable ordering when `swap01 g`
is `isOrdered` and `cmp`-smaller) sound, yielding `enumPrunedSafeExact_step` for
all 4 rules combined.
-/

namespace RayoFOA

/-! ## 1. `isOrdered` predicate & `hasSwapPrunable` -/

def Term.isOrdered {d : Nat} : Term d → Bool
  | .zero | .var _ => true
  | .succ t => t.isOrdered
  | .add a b | .mul a b =>
    (a.size < b.size || (a.size == b.size && a.cmp b != .gt)) && a.isOrdered && b.isOrdered

def Formula.isOrdered : {d : Nat} → Formula d → Bool
  | _, .eq a b =>
    (a.size < b.size || (a.size == b.size && a.cmp b == .lt)) && a.isOrdered && b.isOrdered
  | _, .not f => f.isOrdered
  | _, .and a b =>
    (a.size < b.size || (a.size == b.size && a.cmp b == .lt)) && a.isOrdered && b.isOrdered
  | _, .ex f => f.isOrdered

/-- Rule 4 predicate: `∃y1. ∃y2. g` where `swap01 g` is ordered, not splittable-and, and `< g` in `Formula.cmp`. -/
def Formula.hasSwapPrunable : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasSwapPrunable
  | _, .and a b => a.hasSwapPrunable || b.hasSwapPrunable
  | _, .ex f =>
    match f with
    | .ex g =>
      let gs := g.swapAt 0 (by omega)
      if gs.isOrdered && !gs.isSplittableAnd && gs.cmp g == .lt then true
      else f.hasSwapPrunable
    | _ => f.hasSwapPrunable

/-- Combined Rules 1–4 safe pruning predicate on `enumPrunedExact`. -/
def Formula.hasPrunableSafe {d : Nat} (f : Formula d) : Bool :=
  f.hasStrictPrunable || f.hasSwapPrunable

/-- Pruned enumeration with all 4 rules (proven sound below). -/
def enumPrunedSafeExact (n : Nat) : List (Formula 0) :=
  (enumPrunedExact n).filter (fun f => !f.hasPrunableSafe)

/-! ## 2. Strict Order Properties of `Term.cmp` and `Formula.cmp` -/

theorem Term.cmp_refl {d : Nat} (a : Term d) : a.cmp a = .eq := by
  induction a with
  | zero => rfl
  | var i => simp [Term.cmp, compare, compareOfLessAndEq]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.cmp, iha, ihb]
  | mul a b iha ihb => simp [Term.cmp, iha, ihb]

theorem Term.cmp_irrefl {d : Nat} (a : Term d) : a.cmp a ≠ .lt := by
  rw [Term.cmp_refl]; decide

theorem Term.cmp_trans {d : Nat} (a b c : Term d)
    (hab : a.cmp b = .lt) (hbc : b.cmp c = .lt) : a.cmp c = .lt := by
  induction a generalizing b c with
  | zero =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
  | var i =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    rename_i j k
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    split at hab
    · split at hbc
      · split
        · rfl
        · omega
      · split at hbc <;> contradiction
    · split at hab <;> contradiction
  | succ a ih =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    exact ih _ _ hab hbc
  | add a1 a2 ih1 ih2 =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · exact ih1 b1 c1 h1 h2 |> fun h => by simp [h]
    · have := Term.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this
      have := Term.cmp_eq_iff a1 c1 h2; subst this
      simp [Term.cmp_refl, ih2 b2 c2 hab hbc]
  | mul a1 a2 ih1 ih2 =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · exact ih1 b1 c1 h1 h2 |> fun h => by simp [h]
    · have := Term.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this
      have := Term.cmp_eq_iff a1 c1 h2; subst this
      simp [Term.cmp_refl, ih2 b2 c2 hab hbc]

theorem Formula.cmp_refl {d : Nat} (a : Formula d) : a.cmp a = .eq := by
  induction a with
  | eq a b => simp [Formula.cmp, Term.cmp_refl]
  | not f ih => exact ih
  | and a b iha ihb => simp [Formula.cmp, iha, ihb]
  | ex f ih => exact ih

theorem Formula.cmp_irrefl {d : Nat} (a : Formula d) : a.cmp a ≠ .lt := by
  rw [Formula.cmp_refl]; decide

theorem Formula.cmp_trans {d : Nat} (a b c : Formula d)
    (hab : a.cmp b = .lt) (hbc : b.cmp c = .lt) : a.cmp c = .lt := by
  induction a with
  | eq a1 a2 =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · simp [Term.cmp_trans a1 b1 c1 h1 h2]
    · have := Term.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this
      have := Term.cmp_eq_iff a1 c1 h2; subst this
      simp [Term.cmp_refl, Term.cmp_trans a2 b2 c2 hab hbc]
  | not f ih =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    exact ih _ _ hab hbc
  | and a1 a2 ih1 ih2 =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · simp [ih1 b1 c1 h1 h2]
    · have := Formula.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Formula.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Formula.cmp_eq_iff a1 b1 h1; subst this
      have := Formula.cmp_eq_iff a1 c1 h2; subst this
      simp [Formula.cmp_refl, ih2 b2 c2 hab hbc]
  | ex f ih =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    exact ih _ _ hab hbc

/-- Any nonempty list of formulas satisfying `P` has a `Formula.cmp`-minimal element. -/
theorem exists_min_cmp {d : Nat} (P : Formula d → Prop) (l : List (Formula d))
    (hne : ∃ x ∈ l, P x) :
    ∃ m ∈ l, P m ∧ ∀ y ∈ l, P y → y.cmp m ≠ .lt := by
  induction l with
  | nil => rcases hne with ⟨_, h, _⟩; cases h
  | cons a rest ih =>
    by_cases hrest : ∃ x ∈ rest, P x
    · obtain ⟨m, hm_mem, hmP, hm_min⟩ := ih hrest
      by_cases haP : P a
      · cases hcmp : a.cmp m with
        | lt =>
          refine ⟨a, List.mem_cons_self, haP, fun y hy hyP => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact Formula.cmp_irrefl y
          · intro hya
            exact hm_min y hyr hyP (Formula.cmp_trans y a m hya hcmp)
        | eq =>
          have := Formula.cmp_eq_iff a m hcmp; subst this
          refine ⟨a, List.mem_cons_self, haP, fun y hy hyP => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact Formula.cmp_irrefl y
          · exact hm_min y hyr hyP
        | gt =>
          refine ⟨m, List.mem_cons_of_mem a hm_mem, hmP, fun y hy hyP => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · rw [hcmp]; decide
          · exact hm_min y hyr hyP
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, hmP, fun y hy hyP => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact absurd hyP haP
        · exact hm_min y hyr hyP
    · rcases hne with ⟨x, hx, hxP⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · refine ⟨x, List.mem_cons_self, hxP, fun y hy hyP => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact Formula.cmp_irrefl y
        · exact absurd ⟨y, hyr, hyP⟩ hrest
      · exact absurd ⟨x, hxr, hxP⟩ hrest

/-! ## 3. `enumPrunedTerms` & `enumPrunedFormulas` Closure Under `swapAt` -/

private theorem Term.isZero_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).isZero = t.isZero := by
  cases t with
  | zero => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ _ | add _ _ | mul _ _ => rfl

private theorem Term.isSucc_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).isSucc = t.isSucc := by
  cases t with
  | zero | succ _ | add _ _ | mul _ _ => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl

private theorem Term.isOne_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).isOne = t.isOne := by
  cases t with
  | zero | add _ _ | mul _ _ => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ a =>
    cases a with
    | zero | succ _ | add _ _ | mul _ _ => rfl
    | var i =>
      simp only [Term.swapAt]
      split
      · rfl
      · split <;> rfl

private theorem Term.usesVarAt_swapAt_lt {d : Nat} (j k : Nat) (hjk : j < k)
    (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt j = t.usesVarAt j := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp only [h1, ite_true, Term.usesVarAt]
      have ha : (k + 1 == j) = false := beq_false_of_ne (by omega)
      have hb : (v == j) = false := beq_false_of_ne (by omega)
      rw [ha, hb]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        have ha : (k == j) = false := beq_false_of_ne (by omega)
        have hb : (v == j) = false := beq_false_of_ne (by omega)
        rw [ha, hb]
      · simp [h1, h2]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_lt {d : Nat} (j k : Nat) (hjk : j < k)
    (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt j = f.usesVarAt j := by
  induction f generalizing j k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_lt j k hjk hk]
  | not f ih => exact ih j k hjk hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha j k hjk hk, ihb j k hjk hk]
  | ex f ih => exact ih (j + 1) (k + 1) (by omega) (by omega)

private theorem Formula.isNot_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).isNot = f.isNot := by
  cases f <;> rfl

private theorem Formula.isTautZero_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).isTautZero = f.isTautZero := by
  cases f with
  | eq a b =>
    have h0 : ∀ t : Term d, (t.swapAt k hk = .zero) ↔ (t = .zero) := by
      intro t; cases t with
      | zero => simp [Term.swapAt]
      | var i =>
        simp only [Term.swapAt]
        split
        · simp
        · split <;> simp
      | succ _ | add _ _ | mul _ _ => simp [Term.swapAt]
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | var i =>
        simp only [Formula.swapAt, Term.swapAt]
        split
        · rfl
        · split <;> rfl
      | succ _ | add _ _ | mul _ _ => rfl
    | var i =>
      simp only [Formula.swapAt, Term.swapAt]
      split
      · rfl
      · split <;> rfl
    | succ _ | add _ _ | mul _ _ => rfl
  | not _ | and _ _ | ex _ => rfl

private theorem Formula.isSplittableAnd_swapAt_gt {d : Nat} (k : Nat) (hk : k + 1 < d + 1)
    (f : Formula (d + 1)) :
    (f.swapAt (k + 1) (by omega)).isSplittableAnd = f.isSplittableAnd := by
  cases f with
  | and a b =>
    simp only [Formula.swapAt, Formula.isSplittableAnd]
    rw [Formula.usesVarAt_swapAt_lt 0 (k + 1) (by omega) (by omega) a,
        Formula.usesVarAt_swapAt_lt 0 (k + 1) (by omega) (by omega) b]
  | eq _ _ | not _ | ex _ => rfl

/-- Helper: `enumPrunedTerms` step lemma (mirrors `PrunedEnum.lean`). -/
private theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem enumPrunedTermsTable_len (d : Nat) :
    ∀ s : Nat, (enumPrunedTermsTable d s).length = s + 1
  | 0 => rfl
  | 1 => rfl
  | s' + 2 => by simp [enumPrunedTermsTable, enumPrunedTermsTable_len d (s' + 1)]

private theorem enumPrunedTermsTable_pref (d : Nat) :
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
    · have hlen : i < (enumPrunedTermsTable d (s' + 1)).length := by
        rw [enumPrunedTermsTable_len]; omega
      simp only [enumPrunedTermsTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact enumPrunedTermsTable_pref d (s' + 1) i (by omega)

private theorem enumPrunedTerms_step_eq (d s' : Nat) :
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
    enumPrunedTermsTable_len d (s' + 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply flatMap_congr'
  intro sa hsa
  rw [List.mem_range] at hsa
  rw [enumPrunedTermsTable_pref d (s' + 1) sa (by omega)]
  apply flatMap_congr'
  intro a _
  split
  · rfl
  · rw [enumPrunedTermsTable_pref d (s' + 1) (s' + 1 - sa) (by omega)]

private theorem enumPrunedTerms_size {d s : Nat} {t : Term d} (h : t ∈ enumPrunedTerms d s) :
    t.size = s := by
  induction s using Nat.strongRecOn generalizing t with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedTerms, enumPrunedTermsTable] at h
    | 1 =>
      simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨i, _, rfl⟩ <;> rfl
    | s' + 2 =>
      rw [enumPrunedTerms_step_eq] at h
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h
      rcases h with ⟨a, ha, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
      · simp [Term.size, ih (s' + 1) (by omega) ha]; omega
      · split at hrest
        · simp at hrest
        · simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · split at hrest2
            · simp only [List.mem_append] at hrest2
              have hsa_eq := ih sa (by omega) ha
              have hsb_eq := ih (s' + 1 - sa) (by omega) hb
              rcases hrest2 with hadd | hmul
              · split at hadd
                · simp at hadd
                · simp at hadd; subst hadd; simp [Term.size, hsa_eq, hsb_eq]; omega
              · split at hmul
                · simp at hmul
                · simp at hmul; subst hmul; simp [Term.size, hsa_eq, hsb_eq]; omega
            · simp at hrest2

theorem enumPrunedTerms_mem_swapAt {d s : Nat} (k : Nat) (hk : k + 1 < d + 1)
    {t : Term d} (hmem : t ∈ enumPrunedTerms d s) (hord : (t.swapAt k hk).isOrdered = true) :
    t.swapAt k hk ∈ enumPrunedTerms d s := by
  induction s using Nat.strongRecOn generalizing t with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedTerms, enumPrunedTermsTable] at hmem
    | 1 =>
      simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.mem_map] at hmem ⊢
      rcases hmem with rfl | ⟨i, _, rfl⟩
      · left; rfl
      · right
        simp only [Term.swapAt]
        split
        · exact ⟨⟨k + 1, hk⟩, List.mem_finRange _, rfl⟩
        · split
          · exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨i, List.mem_finRange _, rfl⟩
    | s' + 2 =>
      rw [enumPrunedTerms_step_eq] at hmem ⊢
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hmem ⊢
      rcases hmem with ⟨a, ha, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
      · left; exact ⟨a.swapAt k hk, ih (s' + 1) (by omega) ha hord, rfl⟩
      · right
        split at hrest
        · simp at hrest
        · rename_i hna0
          simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · rename_i hnb0
            split at hrest2
            · simp only [List.mem_append] at hrest2
              have hsa_eq := enumPrunedTerms_size ha
              have hsb_eq := enumPrunedTerms_size hb
              have hna0' : (a.swapAt k hk).isZero = false := by rw [Term.isZero_swapAt]; exact Bool.eq_false_iff.mpr hna0
              have hnb0' : (b.swapAt k hk).isZero = false := by rw [Term.isZero_swapAt]; exact Bool.eq_false_iff.mpr hnb0
              rcases hrest2 with hadd | hmul
              · split at hadd
                · simp at hadd
                · rename_i hnsucc
                  simp only [List.mem_singleton] at hadd; subst hadd
                  simp only [Term.swapAt, Term.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, beq_iff_eq] at hord
                  rw [Term.size_swapAt, Term.size_swapAt, hsa_eq, hsb_eq] at hord
                  have ha' := ih sa (by omega) ha hord.1.2
                  have hb' := ih (s' + 1 - sa) (by omega) hb hord.2
                  refine ⟨sa, hsa, a.swapAt k hk, ha', ?_⟩
                  simp only [hna0', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b.swapAt k hk, hb', ?_⟩
                  simp only [hnb0', Bool.false_eq_true, ↓reduceIte]
                  have hcond : (sa < s' + 1 - sa || (a.swapAt k hk).cmp (b.swapAt k hk) != .gt) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]
                    rcases hord.1.1 with hlt | ⟨_, hng⟩
                    · exact Or.inl hlt
                    · exact Or.inr hng
                  simp only [hcond, ↓reduceIte, List.mem_append]
                  left
                  have hns : ((a.swapAt k hk).isSucc || (b.swapAt k hk).isSucc) = false := by
                    rw [Term.isSucc_swapAt, Term.isSucc_swapAt]; exact Bool.eq_false_iff.mpr hnsucc
                  simp [hns, Term.swapAt]
              · split at hmul
                · simp at hmul
                · rename_i hnone
                  simp only [List.mem_singleton] at hmul; subst hmul
                  simp only [Term.swapAt, Term.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, beq_iff_eq] at hord
                  rw [Term.size_swapAt, Term.size_swapAt, hsa_eq, hsb_eq] at hord
                  have ha' := ih sa (by omega) ha hord.1.2
                  have hb' := ih (s' + 1 - sa) (by omega) hb hord.2
                  refine ⟨sa, hsa, a.swapAt k hk, ha', ?_⟩
                  simp only [hna0', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b.swapAt k hk, hb', ?_⟩
                  simp only [hnb0', Bool.false_eq_true, ↓reduceIte]
                  have hcond : (sa < s' + 1 - sa || (a.swapAt k hk).cmp (b.swapAt k hk) != .gt) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]
                    rcases hord.1.1 with hlt | ⟨_, hng⟩
                    · exact Or.inl hlt
                    · exact Or.inr hng
                  simp only [hcond, ↓reduceIte, List.mem_append]
                  right
                  have hno : ((a.swapAt k hk).isOne || (b.swapAt k hk).isOne) = false := by
                    rw [Term.isOne_swapAt, Term.isOne_swapAt]; exact Bool.eq_false_iff.mpr hnone
                  simp [hno, Term.swapAt]
            · simp at hrest2

private theorem enumPrunedFormulas_size_eq {d s : Nat} {f : Formula d}
    (h : f ∈ enumPrunedFormulas d s) : f.size = s := by
  induction s using Nat.strongRecOn generalizing d f with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedFormulas, enumPrunedFormulasTable, enumPrunedLayer] at h
    | s' + 1 =>
      rw [enumPrunedFormulas_step] at h
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at h
      rcases h with (((h0 | heq) | hnot) | hex) | hand
      · split at h0
        · rename_i hs2; simp only [beq_iff_eq] at hs2
          simp only [List.mem_singleton] at h0; subst h0; simp [Formula.size, Term.size, hs2]
        · simp at h0
      · rcases heq with ⟨sa, hsa, a, ha, b, hb, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp [Formula.size, enumPrunedTerms_size ha, enumPrunedTerms_size hb]; omega
        · simp at hcond
      · rcases hnot with ⟨g, hg, hcond⟩
        split at hcond
        · simp at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp [Formula.size, ih s' (by omega) hg]; omega
      · rcases hex with ⟨g, hg, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp [Formula.size, ih s' (by omega) hg]; omega
        · simp at hcond
      · rcases hand with ⟨sa, hsa, a, ha, hrest⟩
        split at hrest
        · simp at hrest
        · simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · split at hrest2
            · simp only [List.mem_singleton] at hrest2; subst hrest2
              simp [Formula.size, ih sa (by omega) ha, ih (s' - sa) (by omega) hb]; omega
            · simp at hrest2

theorem enumPrunedFormulas_mem_swapAt {d s : Nat} (k : Nat) (hk : k + 1 < d + 1)
    {f : Formula d} (hmem : f ∈ enumPrunedFormulas d s) (hord : (f.swapAt k hk).isOrdered = true) :
    f.swapAt k hk ∈ enumPrunedFormulas d s := by
  induction s using Nat.strongRecOn generalizing d k f with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedFormulas, enumPrunedFormulasTable, enumPrunedLayer] at hmem
    | s' + 1 =>
      rw [enumPrunedFormulas_step] at hmem ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hmem ⊢
      rcases hmem with (((h0 | heq) | hnot) | hex) | hand
      · left; left; left; left
        split at h0
        · rename_i hs2; simp only [List.mem_singleton] at h0; subst h0
          simp [hs2, Formula.swapAt, Term.swapAt]
        · simp at h0
      · left; left; left; right
        rcases heq with ⟨sa, hsa, a, ha, b, hb, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp only [Formula.swapAt, Formula.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hord
          have hsa_eq := enumPrunedTerms_size ha
          have hsb_eq := enumPrunedTerms_size hb
          rw [Term.size_swapAt, Term.size_swapAt, hsa_eq, hsb_eq] at hord
          refine ⟨sa, hsa, a.swapAt k hk, enumPrunedTerms_mem_swapAt k hk ha hord.1.2,
                  b.swapAt k hk, enumPrunedTerms_mem_swapAt k hk hb hord.2, ?_⟩
          have hc : (sa < s' - sa || (a.swapAt k hk).cmp (b.swapAt k hk) == .lt) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
            rcases hord.1.1 with hlt | ⟨_, hcmp⟩
            · exact Or.inl hlt
            · exact Or.inr hcmp
          simp [hc, Formula.swapAt]
        · simp at hcond
      · left; left; right
        rcases hnot with ⟨g, hg, hcond⟩
        split at hcond
        · simp at hcond
        · rename_i hnnot
          simp only [List.mem_singleton] at hcond; subst hcond
          refine ⟨g.swapAt k hk, ih s' (by omega) k hk hg hord, ?_⟩
          have hnn : (g.swapAt k hk).isNot = false := by rw [Formula.isNot_swapAt]; exact Bool.eq_false_iff.mpr hnnot
          simp [hnn, Formula.swapAt]
      · left; right
        rcases hex with ⟨g, hg, hcond⟩
        split at hcond
        · rename_i hgood
          simp only [List.mem_singleton] at hcond; subst hcond
          refine ⟨g.swapAt (k + 1) (by omega), ih s' (by omega) (k + 1) (by omega) hg hord, ?_⟩
          have hgood' : ((g.swapAt (k + 1) (by omega)).usesVarAt 0 &&
                         !(g.swapAt (k + 1) (by omega)).isSplittableAnd) = true := by
            rw [Formula.usesVarAt_swapAt_lt 0 (k + 1) (by omega) (by omega),
                Formula.isSplittableAnd_swapAt_gt k hk]
            exact hgood
          simp [hgood', Formula.swapAt]
        · simp at hcond
      · right
        rcases hand with ⟨sa, hsa, a, ha, hrest⟩
        split at hrest
        · simp at hrest
        · rename_i hna
          simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · rename_i hnb
            split at hrest2
            · simp only [List.mem_singleton] at hrest2; subst hrest2
              simp only [Formula.swapAt, Formula.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hord
              have hsa_eq := enumPrunedFormulas_size_eq ha
              have hsb_eq := enumPrunedFormulas_size_eq hb
              rw [Formula.size_swapAt, Formula.size_swapAt, hsa_eq, hsb_eq] at hord
              have hna' : (a.swapAt k hk).isTautZero = false := by rw [Formula.isTautZero_swapAt]; exact Bool.eq_false_iff.mpr hna
              have hnb' : (b.swapAt k hk).isTautZero = false := by rw [Formula.isTautZero_swapAt]; exact Bool.eq_false_iff.mpr hnb
              refine ⟨sa, hsa, a.swapAt k hk, ih sa (by omega) k hk ha hord.1.2, ?_⟩
              simp only [hna', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
              refine ⟨b.swapAt k hk, ih (s' - sa) (by omega) k hk hb hord.2, ?_⟩
              simp only [hnb', Bool.false_eq_true, ↓reduceIte]
              have hc : (sa < s' - sa || (a.swapAt k hk).cmp (b.swapAt k hk) == .lt) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                rcases hord.1.1 with hlt | ⟨_, hcmp⟩
                · exact Or.inl hlt
                · exact Or.inr hcmp
              simp [hc, Formula.swapAt]
            · simp at hrest2

/-! ## 4. Rule 4 Reduction Preserves `enumPrunedFormulas` and Strictly Decreases `Formula.cmp` -/

private theorem Term.usesVarAt_swapAt_ge {d : Nat} (j k : Nat) (hjk : k + 2 ≤ j)
    (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt j = t.usesVarAt j := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp only [h1, ↓reduceIte, Term.usesVarAt]
      have ha : (k + 1 == j) = false := beq_false_of_ne (by omega)
      have hb : (v == j) = false := beq_false_of_ne (by omega)
      rw [ha, hb]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        have ha : (k == j) = false := beq_false_of_ne (by omega)
        have hb : (v == j) = false := beq_false_of_ne (by omega)
        rw [ha, hb]
      · simp [h1, h2]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_ge {d : Nat} (j k : Nat) (hjk : k + 2 ≤ j)
    (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt j = f.usesVarAt j := by
  induction f generalizing j k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_ge j k hjk hk]
  | not f ih => exact ih j k hjk hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha j k hjk hk, ihb j k hjk hk]
  | ex f ih => exact ih (j + 1) (k + 1) (by omega) (by omega)

private theorem Term.usesVarAt_swapAt_0 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt k = t.usesVarAt (k + 1) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp only [h1, ↓reduceIte, Term.usesVarAt]
      have ha : (k + 1 == k) = false := beq_false_of_ne (by omega)
      have hb : (v == k + 1) = false := beq_false_of_ne (by omega)
      rw [ha, hb]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        simp [hv2]
      · simp [h1, h2, Term.usesVarAt]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_0 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt k = f.usesVarAt (k + 1) := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_0 k hk]
  | not f ih => exact ih k hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha k hk, ihb k hk]
  | ex f ih => exact ih (k + 1) (by omega)

private theorem Term.usesVarAt_swapAt_1 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt (k + 1) = t.usesVarAt k := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp [h1, Term.usesVarAt, hv1]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        have ha : (k == k + 1) = false := beq_false_of_ne (by omega)
        rw [ha]
      · simp [h1, h2, Term.usesVarAt]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_1 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt (k + 1) = f.usesVarAt k := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_1 k hk]
  | not f ih => exact ih k hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha k hk, ihb k hk]
  | ex f ih => exact ih (k + 1) (by omega)

private theorem Formula.exists_lt_of_hasSwapPrunable {d s : Nat} (f : Formula d)
    (hmem : f ∈ enumPrunedFormulas d s) (hswap : f.hasSwapPrunable = true) :
    (∃ f' : Formula d, f'.size < s ∧ ∀ env, f'.eval env ↔ f.eval env) ∨
    (∃ f' ∈ enumPrunedFormulas d s,
      f'.cmp f = .lt ∧
      (∀ env, f'.eval env ↔ f.eval env) ∧
      (∀ j, f'.usesVarAt j = f.usesVarAt j) ∧
      f'.isNot = f.isNot ∧
      f'.isTautZero = f.isTautZero ∧
      (match d, f, f' with
       | _ + 1, _, _ => f'.isSplittableAnd = f.isSplittableAnd
       | 0, _, _ => True)) := by
  induction s using Nat.strongRecOn generalizing d f with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedFormulas, enumPrunedFormulasTable, enumPrunedLayer] at hmem
    | s' + 1 =>
      rw [enumPrunedFormulas_step] at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with (((h0 | heq) | hnot) | hex) | hand
      · split at h0
        · simp only [List.mem_singleton] at h0; subst h0; simp [Formula.hasSwapPrunable] at hswap
        · simp at h0
      · rcases heq with ⟨_, _, _, _, _, _, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond; simp [Formula.hasSwapPrunable] at hswap
        · simp at hcond
      · rcases hnot with ⟨g, hg, hcond⟩
        split at hcond
        · simp at hcond
        · rename_i hnnot
          simp only [List.mem_singleton] at hcond; subst hcond
          rcases ih s' (by omega) g hg hswap with ⟨g', hsz', hev⟩ | ⟨g', hg', hcmp, hev, huse, hisNot, _, _⟩
          · exact Or.inl ⟨.not g', by simp [Formula.size]; omega, fun env => by simp [Formula.eval, hev env]⟩
          · have hnn' : g'.isNot = false := by rw [hisNot]; exact Bool.eq_false_iff.mpr hnnot
            refine Or.inr ⟨.not g', ?_, hcmp, fun env => by simp [Formula.eval, hev env],
                    fun j => huse j, rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
            rw [enumPrunedFormulas_step]
            simp only [List.mem_append, List.mem_flatMap]
            left; left; right
            exact ⟨g', hg', by simp [hnn']⟩
      · rcases hex with ⟨g, hg, hcond⟩
        split at hcond
        · rename_i hgood
          simp only [List.mem_singleton] at hcond; subst hcond
          have hgood_and := (Bool.and_eq_true _ _).mp hgood
          unfold Formula.hasSwapPrunable at hswap
          cases g with
          | ex body =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hswap
            split at hswap
            · rename_i hpair
              -- `body` is in `enumPrunedFormulas (d + 2) (s' - 1)`
              have hbody_mem : body ∈ enumPrunedFormulas (d + 2) (s' - 1) ∧
                  (body.usesVarAt 0 && !body.isSplittableAnd) = true ∧ s' ≥ 1 := by
                cases s' with
                | zero => simp [enumPrunedFormulas, enumPrunedFormulasTable, enumPrunedLayer] at hg
                | succ s'' =>
                  rw [enumPrunedFormulas_step] at hg
                  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
                  rcases hg with (((h0 | heq) | hnot) | hex2) | hand
                  · split at h0 <;> simp at h0
                  · rcases heq with ⟨_, _, _, _, _, _, hc⟩; split at hc <;> simp at hc
                  · rcases hnot with ⟨_, _, hc⟩; split at hc <;> simp at hc
                  · rcases hex2 with ⟨b, hb, hc⟩
                    split at hc
                    · rename_i hb_good
                      simp only [List.mem_singleton, Formula.ex.injEq] at hc
                      subst hc; exact ⟨hb, hb_good, by omega⟩
                    · simp at hc
                  · rcases hand with ⟨_, _, _, _, hr⟩
                    split at hr
                    · simp at hr
                    · simp only [List.mem_flatMap] at hr
                      rcases hr with ⟨_, _, hr2⟩
                      split at hr2
                      · simp at hr2
                      · split at hr2 <;> simp at hr2
              let body' := body.swapAt 0 (by omega)
              have hbody'_mem : body' ∈ enumPrunedFormulas (d + 2) (s' - 1) :=
                enumPrunedFormulas_mem_swapAt 0 (by omega) hbody_mem.1 hpair.1.1
              have hbody'_use0 : body'.usesVarAt 0 = true := by
                rw [Formula.usesVarAt_swapAt_0 0 (by omega) body]; exact hgood_and.1
              have hbody'_use1 : body'.usesVarAt 1 = true := by
                rw [Formula.usesVarAt_swapAt_1 0 (by omega) body]
                exact ((Bool.and_eq_true _ _).mp hbody_mem.2.1).1
              have hex_body'_mem : Formula.ex body' ∈ enumPrunedFormulas (d + 1) s' := by
                obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s' ≠ 0)
                rw [enumPrunedFormulas_step]
                simp only [List.mem_append, List.mem_flatMap]
                left; right
                exact ⟨body', hbody'_mem, by simp [hbody'_use0]; exact hpair.1.2⟩
              refine Or.inr ⟨.ex (.ex body'), ?_, hpair.2, fun env => Formula.eval_ex_ex_swap01 body env,
                      fun j => Formula.usesVarAt_swapAt_ge (j + 2) 0 (by omega) (by omega) body,
                      rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
              rw [enumPrunedFormulas_step]
              simp only [List.mem_append, List.mem_flatMap]
              left; right
              exact ⟨.ex body', hex_body'_mem, by simp [Formula.usesVarAt, hbody'_use1, Formula.isSplittableAnd]⟩
            · rcases ih s' (by omega) (.ex body) hg hswap with ⟨g', hsz', hev⟩ | ⟨g', hg', hcmp, hev, huse, _, _, hsp⟩
              · exact Or.inl ⟨.ex g', by simp [Formula.size]; omega,
                  fun env => exists_congr (fun v => hev (extendEnv v env))⟩
              · refine Or.inr ⟨.ex g', ?_, hcmp, fun env => exists_congr (fun v => hev (extendEnv v env)),
                        fun j => huse (j + 1), rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                rw [enumPrunedFormulas_step]
                simp only [List.mem_append, List.mem_flatMap]
                left; right
                exact ⟨g', hg', by dsimp at hsp; rw [huse 0, hsp]; simp [hgood]⟩
          | eq _ _ | not _ =>
            rcases ih s' (by omega) _ hg hswap with ⟨g', hsz', hev⟩ | ⟨g', hg', hcmp, hev, huse, _, _, hsp⟩
            · exact Or.inl ⟨.ex g', by simp [Formula.size]; omega,
                fun env => exists_congr (fun v => hev (extendEnv v env))⟩
            · refine Or.inr ⟨.ex g', ?_, hcmp, fun env => exists_congr (fun v => hev (extendEnv v env)),
                      fun j => huse (j + 1), rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
              rw [enumPrunedFormulas_step]
              simp only [List.mem_append, List.mem_flatMap]
              left; right
              exact ⟨g', hg', by dsimp at hsp; rw [huse 0, hsp]; simp [hgood]⟩
          | and a b =>
            have hab_mem : ∃ sa sb, sa + sb = s' - 1 ∧ a ∈ enumPrunedFormulas (d + 1) sa ∧
                b ∈ enumPrunedFormulas (d + 1) sb ∧ a.isTautZero = false ∧ b.isTautZero = false ∧
                (sa < sb ∨ (sa = sb ∧ a.cmp b = .lt)) := by
              cases s' with
              | zero => simp [enumPrunedFormulas, enumPrunedFormulasTable, enumPrunedLayer] at hg
              | succ s'' =>
                rw [enumPrunedFormulas_step] at hg
                simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
                rcases hg with (((h0 | heq) | hnot) | hex2) | hand2
                · split at h0 <;> simp at h0
                · rcases heq with ⟨_, _, _, _, _, _, hc⟩; split at hc <;> simp at hc
                · rcases hnot with ⟨_, _, hc⟩; split at hc <;> simp at hc
                · rcases hex2 with ⟨_, _, hc⟩; split at hc <;> simp at hc
                · rcases hand2 with ⟨sa, hsa, a0, ha0, hr⟩
                  split at hr
                  · simp at hr
                  · rename_i hna0
                    simp only [List.mem_flatMap] at hr
                    rcases hr with ⟨b0, hb0, hr2⟩
                    split at hr2
                    · simp at hr2
                    · rename_i hnb0
                      split at hr2
                      · rename_i hord2
                        simp only [List.mem_singleton, Formula.and.injEq] at hr2
                        rcases hr2 with ⟨rfl, rfl⟩
                        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord2
                        refine ⟨sa, s'' - sa, by omega, ha0, hb0,
                                Bool.eq_false_iff.mpr hna0, Bool.eq_false_iff.mpr hnb0, ?_⟩
                        by_cases hlt : sa < s'' - sa
                        · exact Or.inl hlt
                        · rcases hord2 with hlt' | hcmp2
                          · exact absurd hlt' hlt
                          · exact Or.inr ⟨by omega, hcmp2⟩
                      · simp at hr2
            obtain ⟨sa, sb, hsab, ha, hb, hna, hnb, hord2⟩ := hab_mem
            have hns_ab : a.usesVarAt 0 = true ∧ b.usesVarAt 0 = true := by
              have hns := hgood_and.2
              simp only [Formula.isSplittableAnd, Bool.not_eq_true', Bool.or_eq_false_iff,
                Bool.not_eq_false'] at hns
              exact hns
            simp only [Formula.hasSwapPrunable, Bool.or_eq_true] at hswap
            rcases hswap with hswa | hswb
            · rcases ih sa (by omega) a ha hswa with ⟨a1, hsza, heva⟩ | ⟨a1, ha1, hcmpa, heva, husea, _, htza, _⟩
              · exact Or.inl ⟨.ex (.and a1 b),
                  by simp [Formula.size, enumPrunedFormulas_size_eq hb]; omega,
                  fun env => exists_congr (fun v => and_congr (heva (extendEnv v env)) Iff.rfl)⟩
              · have hord1 : (sa < sb || a1.cmp b == .lt) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                  rcases hord2 with hlt | ⟨_, hcab⟩
                  · exact Or.inl hlt
                  · exact Or.inr (Formula.cmp_trans a1 a b hcmpa hcab)
                have hand1 : Formula.and a1 b ∈ enumPrunedFormulas (d + 1) s' := by
                  obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                    have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                  rw [enumPrunedFormulas_step]
                  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  right
                  refine ⟨sa, by omega, a1, ha1, ?_⟩
                  have hna1 : a1.isTautZero = false := by rw [htza]; exact hna
                  simp only [hna1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b, ?_, ?_⟩
                  · have : s'' - sa = sb := by omega
                    rw [this]; exact hb
                  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
                  have hord1' : (sa < s'' - sa || a1.cmp b == .lt) = true := by
                    have : s'' - sa = sb := by omega
                    rw [this]; exact hord1
                  simp [hord1']
                refine Or.inr ⟨.ex (.and a1 b), ?_, by simp [Formula.cmp, hcmpa],
                        fun env => exists_congr (fun v => and_congr (heva (extendEnv v env)) Iff.rfl),
                        fun j => by simp [Formula.usesVarAt, husea (j + 1)], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                rw [enumPrunedFormulas_step]
                simp only [List.mem_append, List.mem_flatMap]
                left; right
                exact ⟨.and a1 b, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, husea 0, hns_ab.1, hns_ab.2]⟩
            · rcases ih sb (by omega) b hb hswb with ⟨b1, hszb, hevb⟩ | ⟨b1, hb1, hcmpb, hevb, huseb, _, htzb, _⟩
              · exact Or.inl ⟨.ex (.and a b1),
                  by simp [Formula.size, enumPrunedFormulas_size_eq ha]; omega,
                  fun env => exists_congr (fun v => and_congr Iff.rfl (hevb (extendEnv v env)))⟩
              · rcases hord2 with hlt | ⟨heqs, hcab⟩
                · have hand1 : Formula.and a b1 ∈ enumPrunedFormulas (d + 1) s' := by
                    obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                      have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                    right
                    refine ⟨sa, by omega, a, ha, ?_⟩
                    simp only [hna, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                    refine ⟨b1, ?_, ?_⟩
                    · have : s'' - sa = sb := by omega
                      rw [this]; exact hb1
                    have hnb1 : b1.isTautZero = false := by rw [htzb]; exact hnb
                    simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                    have : sa < s'' - sa := by omega
                    simp [this]
                  refine Or.inr ⟨.ex (.and a b1), ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                          fun env => exists_congr (fun v => and_congr Iff.rfl (hevb (extendEnv v env))),
                          fun j => by simp [Formula.usesVarAt, huseb (j + 1)], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                  rw [enumPrunedFormulas_step]
                  simp only [List.mem_append, List.mem_flatMap]
                  left; right
                  exact ⟨.and a b1, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, huseb 0, hns_ab.1, hns_ab.2]⟩
                · rcases Formula.cmp_trichotomy a b1 with rfl | hlt_ab1 | hlt_b1a
                  · exact Or.inl ⟨.ex a,
                      by have := b.size_ge_three; have := enumPrunedFormulas_size_eq ha; have := enumPrunedFormulas_size_eq hb; simp [Formula.size]; omega,
                      fun env => exists_congr (fun v => by simp only [Formula.eval]; rw [← hevb (extendEnv v env)]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩)⟩
                  · have hand1 : Formula.and a b1 ∈ enumPrunedFormulas (d + 1) s' := by
                      obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                        have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨sa, by omega, a, ha, ?_⟩
                      simp only [hna, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨b1, ?_, ?_⟩
                      · have : s'' - sa = sb := by omega
                        rw [this]; exact hb1
                      · have hnb1 : b1.isTautZero = false := by rw [htzb]; exact hnb
                        simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                        simp [hlt_ab1]
                    refine Or.inr ⟨.ex (.and a b1), ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                            fun env => exists_congr (fun v => and_congr Iff.rfl (hevb (extendEnv v env))),
                            fun j => by simp [Formula.usesVarAt, huseb (j + 1)], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap]
                    left; right
                    exact ⟨.and a b1, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, huseb 0, hns_ab.1, hns_ab.2]⟩
                  · have hand1 : Formula.and b1 a ∈ enumPrunedFormulas (d + 1) s' := by
                      obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                        have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨sb, by omega, b1, hb1, ?_⟩
                      have hnb1 : b1.isTautZero = false := by rw [htzb]; exact hnb
                      simp only [hnb1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨a, ?_, ?_⟩
                      · have : s'' - sb = sa := by omega
                        rw [this]; exact ha
                      simp only [hna, Bool.false_eq_true, ↓reduceIte]
                      simp [hlt_b1a]
                    refine Or.inr ⟨.ex (.and b1 a), ?_, by simp [Formula.cmp, hlt_b1a],
                            fun env => exists_congr (fun v => by
                              simp only [Formula.eval]; rw [hevb (extendEnv v env)]; exact and_comm),
                            fun j => by simp [Formula.usesVarAt, huseb (j + 1), Bool.or_comm], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap]
                    left; right
                    exact ⟨.and b1 a, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, huseb 0, hns_ab.1, hns_ab.2]⟩
        · simp at hcond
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
            · rename_i hord2
              simp only [List.mem_singleton] at hrest2; subst hrest2
              simp only [Formula.hasSwapPrunable, Bool.or_eq_true] at hswap
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord2
              rcases hswap with hswa | hswb
              · rcases ih sa (by omega) a ha hswa with ⟨a1, hsza, heva⟩ | ⟨a1, ha1, hcmpa, heva, husea, _, htza, _⟩
                · exact Or.inl ⟨.and a1 b, by simp [Formula.size, enumPrunedFormulas_size_eq hb]; omega,
                    fun env => by simp [Formula.eval, heva env]⟩
                · refine Or.inr ⟨.and a1 b, ?_, by simp [Formula.cmp, hcmpa],
                          fun env => by simp [Formula.eval, heva env],
                          fun j => by simp [Formula.usesVarAt, husea j], rfl, rfl,
                          by cases d <;> simp [Formula.isSplittableAnd, husea 0]⟩
                  rw [enumPrunedFormulas_step]
                  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  right
                  refine ⟨sa, hsa, a1, ha1, ?_⟩
                  have hna1 : a1.isTautZero = false := by rw [htza]; exact Bool.eq_false_iff.mpr hna
                  simp only [hna1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b, hb, ?_⟩
                  have hnb' : b.isTautZero = false := Bool.eq_false_iff.mpr hnb
                  simp only [hnb', Bool.false_eq_true, ↓reduceIte]
                  have hord1 : (sa < s' - sa || a1.cmp b == .lt) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                    rcases hord2 with hlt | hcab
                    · exact Or.inl hlt
                    · exact Or.inr (Formula.cmp_trans a1 a b hcmpa hcab)
                  simp [hord1]
              · rcases ih (s' - sa) (by omega) b hb hswb with ⟨b1, hszb, hevb⟩ | ⟨b1, hb1, hcmpb, hevb, huseb, _, htzb, _⟩
                · exact Or.inl ⟨.and a b1, by simp [Formula.size, enumPrunedFormulas_size_eq ha]; omega,
                    fun env => by simp [Formula.eval, hevb env]⟩
                · by_cases hlt : sa < s' - sa
                  · refine Or.inr ⟨.and a b1, ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                            fun env => by simp [Formula.eval, hevb env],
                            fun j => by simp [Formula.usesVarAt, huseb j], rfl, rfl,
                            by cases d <;> simp [Formula.isSplittableAnd, huseb 0]⟩
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                    right
                    refine ⟨sa, hsa, a, ha, ?_⟩
                    have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
                    simp only [hna', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                    refine ⟨b1, hb1, ?_⟩
                    have hnb1 : b1.isTautZero = false := by rw [htzb]; exact Bool.eq_false_iff.mpr hnb
                    simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                    simp [hlt]
                  · have heq_sa : sa = s' - sa := by omega
                    rcases Formula.cmp_trichotomy a b1 with rfl | hlt_ab1 | hlt_b1a
                    · exact Or.inl ⟨a,
                        by have := b.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega,
                        fun env => by simp only [Formula.eval]; rw [← hevb env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
                    · refine Or.inr ⟨.and a b1, ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                              fun env => by simp [Formula.eval, hevb env],
                              fun j => by simp [Formula.usesVarAt, huseb j], rfl, rfl,
                              by cases d <;> simp [Formula.isSplittableAnd, huseb 0]⟩
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨sa, hsa, a, ha, ?_⟩
                      have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
                      simp only [hna', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨b1, hb1, ?_⟩
                      have hnb1 : b1.isTautZero = false := by rw [htzb]; exact Bool.eq_false_iff.mpr hnb
                      simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                      simp [hlt_ab1]
                    · refine Or.inr ⟨.and b1 a, ?_, by simp [Formula.cmp, hlt_b1a],
                              fun env => by simp only [Formula.eval]; rw [hevb env]; exact and_comm,
                              fun j => by simp [Formula.usesVarAt, huseb j, Bool.or_comm], rfl, rfl,
                              by cases d <;> simp [Formula.isSplittableAnd, huseb 0, Bool.or_comm]⟩
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨s' - sa, by omega, b1, hb1, ?_⟩
                      have hnb1 : b1.isTautZero = false := by rw [htzb]; exact Bool.eq_false_iff.mpr hnb
                      simp only [hnb1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨a, ?_, ?_⟩
                      · have : s' - (s' - sa) = sa := by omega
                        rw [this]; exact ha
                      · have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
                        simp only [hna', Bool.false_eq_true, ↓reduceIte]
                        simp [hlt_b1a]
            · simp at hrest2

/-! ## 5. Main Soundness Theorem (`enumPrunedSafeExact_step`) -/

theorem enumPrunedSafeExact_step (n : Nat) (φ : Formula 0) (h_size : φ.size = n)
    (m : Nat) (h_uniq : UniqueSol φ m) :
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ UniqueSol ψ m) ∨
    (∃ ψ ∈ enumPrunedSafeExact n, UniqueSol ψ m) := by
  rcases enumPrunedExact_step n φ h_size m h_uniq with hlt | hmem
  · exact Or.inl hlt
  · obtain ⟨ψ₀, hψ₀_mem, hψ₀_uniq, hψ₀_min⟩ :=
      exists_min_cmp (fun ψ => UniqueSol ψ m) (enumPrunedExact n) hmem
    cases hst : ψ₀.hasStrictPrunable with
    | true =>
      obtain ⟨ψ', hsz', hev⟩ := Formula.exists_smaller_of_hasStrictPrunable ψ₀ hst
      have hψ₀_sz : ψ₀.size = n := by
        simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem
        exact enumPrunedFormulas_size_eq hψ₀_mem.1
      have huniq' : UniqueSol ψ' m :=
        ⟨(hev (fun _ => m)).mpr hψ₀_uniq.1, fun m' hm' => hψ₀_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
      exact Or.inl ⟨ψ'.size, by omega, ψ', rfl, huniq'⟩
    | false =>
      cases hsw : ψ₀.hasSwapPrunable with
      | false =>
        exact Or.inr ⟨ψ₀, by simp [enumPrunedSafeExact, Formula.hasPrunableSafe, hψ₀_mem, hst, hsw], hψ₀_uniq⟩
      | true =>
        have hψ₀_fmem : ψ₀ ∈ enumPrunedFormulas 0 n := by
          simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem; exact hψ₀_mem.1
        rcases Formula.exists_lt_of_hasSwapPrunable ψ₀ hψ₀_fmem hsw with
          ⟨ψ', hsz', hev⟩ | ⟨ψ', hψ'_fmem, hcmp, hev, _, _, _, _⟩
        · have huniq' : UniqueSol ψ' m :=
            ⟨(hev (fun _ => m)).mpr hψ₀_uniq.1, fun m' hm' => hψ₀_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
          exact Or.inl ⟨ψ'.size, hsz', ψ', rfl, huniq'⟩
        · have huniq' : UniqueSol ψ' m :=
            ⟨(hev (fun _ => m)).mpr hψ₀_uniq.1, fun m' hm' => hψ₀_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
          have huses' : ψ'.usesFreeVar = true := by
            cases hu : ψ'.usesFreeVar with
            | true => rfl
            | false => exfalso; exact decideNoFreeVar_sound ψ' (by simp [decideNoFreeVar, hu]) m huniq'
          have hψ'_mem : ψ' ∈ enumPrunedExact n := by
            simp [enumPrunedExact, hψ'_fmem, huses']
          exact absurd hcmp (hψ₀_min ψ' hψ'_mem huniq')

/-- Equivalence-level soundness for `enumPrunedSafeExact`: every size-`n` formula `φ`
    is either independent of `x`, equivalent to a strictly smaller formula, or
    equivalent to some `ψ ∈ enumPrunedSafeExact n`. Works for both `UniqueSol` and `MinSol`. -/
theorem enumPrunedSafeExact_step_equiv (n : Nat) (φ : Formula 0) (h_size : φ.size = n) :
    (∀ m : Nat, Sat φ m ↔ Sat φ 0) ∨
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ ∀ m, Sat ψ m ↔ Sat φ m) ∨
    (∃ ψ ∈ enumPrunedSafeExact n, ∀ m, Sat ψ m ↔ Sat φ m) := by
  obtain ⟨s', hs', φ', hmem', hsz', hev'⟩ := exists_prunedFormula_aux n φ (by omega)
  by_cases hlt : s' < n
  · exact Or.inr (Or.inl ⟨s', hlt, φ', hsz', fun m => hev' (fun _ => m)⟩)
  · have hseq : s' = n := by omega
    rw [hseq] at hmem' hsz'
    cases hfree : φ'.usesFreeVar with
    | false =>
      left; intro m
      simp only [Sat]
      rw [← hev' (fun _ => m), ← hev' (fun _ => 0)]
      have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
        intro i hi; exfalso; omega
      exact Formula.eval_iff_of_not_usesFreeVar φ' hagree hfree
    | true =>
      have hmem_ex : φ' ∈ enumPrunedExact n := by simp [enumPrunedExact, hmem', hfree]
      obtain ⟨ψ₀, hψ₀_mem, hψ₀_eq, hψ₀_min⟩ :=
        exists_min_cmp (fun ψ => ∀ m, Sat ψ m ↔ Sat φ m) (enumPrunedExact n)
          ⟨φ', hmem_ex, fun m => hev' (fun _ => m)⟩
      cases hst : ψ₀.hasStrictPrunable with
      | true =>
        obtain ⟨ψ', hsz'', hev''⟩ := Formula.exists_smaller_of_hasStrictPrunable ψ₀ hst
        have hψ₀_sz : ψ₀.size = n := by
          simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem
          exact enumPrunedFormulas_size_eq hψ₀_mem.1
        exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
          fun m => (hev'' (fun _ => m)).trans (hψ₀_eq m)⟩)
      | false =>
        cases hsw : ψ₀.hasSwapPrunable with
        | false =>
          exact Or.inr (Or.inr ⟨ψ₀, by simp [enumPrunedSafeExact, Formula.hasPrunableSafe, hψ₀_mem, hst, hsw], hψ₀_eq⟩)
        | true =>
          have hψ₀_fmem : ψ₀ ∈ enumPrunedFormulas 0 n := by
            simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem; exact hψ₀_mem.1
          rcases Formula.exists_lt_of_hasSwapPrunable ψ₀ hψ₀_fmem hsw with
            ⟨ψ', hsz'', hev''⟩ | ⟨ψ', hψ'_fmem, hcmp, hev'', _, _, _, _⟩
          · exact Or.inr (Or.inl ⟨ψ'.size, hsz'', ψ', rfl,
              fun m => (hev'' (fun _ => m)).trans (hψ₀_eq m)⟩)
          · have hψ'_eq : ∀ m, Sat ψ' m ↔ Sat φ m := fun m => (hev'' (fun _ => m)).trans (hψ₀_eq m)
            cases hfree' : ψ'.usesFreeVar with
            | false =>
              left; intro m
              rw [← hψ'_eq m, ← hψ'_eq 0]
              have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
                intro i hi; exfalso; omega
              exact Formula.eval_iff_of_not_usesFreeVar ψ' hagree hfree'
            | true =>
              have hψ'_mem : ψ' ∈ enumPrunedExact n := by
                simp [enumPrunedExact, hψ'_fmem, hfree']
              exact absurd hcmp (hψ₀_min ψ' hψ'_mem hψ'_eq)

end RayoFOA

