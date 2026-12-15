import RayoFOA.Defs

/-!
# Complete Structurally-Recursive Enumerator for `Term` and `Formula`

Enumerates all well-scoped terms and formulas of a given AST size `s` using
purely structural recursion on `s : Nat` (no well-founded recursion), so
`enumFormulas` reduces directly in Lean's kernel via `decide` / `rfl`.

Also proves completeness (`mem_enumTerms`, `mem_enumFormulas`) and defines
`IsSoundCover` so future proven-sound pruned enumerators drop in cleanly.
-/

namespace RayoFOA

theorem Term.size_pos {d : Nat} (t : Term d) : 0 < t.size := by
  cases t <;> simp [Term.size] <;> omega

theorem Formula.size_pos {d : Nat} (φ : Formula d) : 0 < φ.size := by
  cases φ <;> simp [Formula.size] <;> omega

/-- Build the table `[L_0, L_1, ..., L_s]` where `L_i` is all terms at depth `d`
    of exact AST size `i`. Purely structural on `s`. -/
def enumTermsTable (d : Nat) : Nat → List (List (Term d))
  | 0 => [[]]
  | 1 => [[], .zero :: (List.finRange (d + 1)).map .var]
  | s' + 2 =>
    let prev := enumTermsTable d (s' + 1)
    let succs := (prev.getD (s' + 1) []).map .succ
    let bins := (List.range (s' + 1)).flatMap fun sa =>
      (prev.getD sa []).flatMap fun a =>
        (prev.getD (s' + 1 - sa) []).flatMap fun b =>
          [.add a b, .mul a b]
    prev ++ [succs ++ bins]

/-- All terms at depth `d` of exact AST size `s`. -/
def enumTerms (d s : Nat) : List (Term d) :=
  (enumTermsTable d s).getD s []

private theorem enumTermsTable_length (d : Nat) :
    ∀ s : Nat, (enumTermsTable d s).length = s + 1
  | 0 => rfl
  | 1 => rfl
  | s' + 2 => by
    simp [enumTermsTable, enumTermsTable_length d (s' + 1)]

private theorem enumTermsTable_prefix (d : Nat) :
    ∀ (s i : Nat), i ≤ s → (enumTermsTable d s).getD i [] = (enumTermsTable d i).getD i []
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
      have hlen : i < (enumTermsTable d (s' + 1)).length := by
        rw [enumTermsTable_length]; omega
      simp only [enumTermsTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact enumTermsTable_prefix d (s' + 1) i hle

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem enumTerms_step (d s' : Nat) :
    enumTerms d (s' + 2) =
      (enumTerms d (s' + 1)).map .succ ++
      (List.range (s' + 1)).flatMap fun sa =>
        (enumTerms d sa).flatMap fun a =>
          (enumTerms d (s' + 1 - sa)).flatMap fun b =>
            [.add a b, .mul a b] := by
  simp only [enumTerms, enumTermsTable]
  have hlen : (enumTermsTable d (s' + 1)).length = s' + 2 := enumTermsTable_length d (s' + 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  apply congrArg (List.map Term.succ ((enumTermsTable d (s' + 1)).getD (s' + 1) []) ++ ·)
  apply flatMap_congr
  intro sa hsa
  rw [List.mem_range] at hsa
  rw [enumTermsTable_prefix d (s' + 1) sa (by omega)]
  apply flatMap_congr
  intro a _
  rw [enumTermsTable_prefix d (s' + 1) (s' + 1 - sa) (by omega)]

theorem mem_enumTerms {d : Nat} (t : Term d) : t ∈ enumTerms d t.size := by
  induction t with
  | zero =>
    simp [Term.size, enumTerms, enumTermsTable]
  | var i =>
    simp [Term.size, enumTerms, enumTermsTable]
  | succ t ih =>
    have hpos := t.size_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hsz : (Term.succ t).size = k + 2 := by simp [Term.size, hk]; omega
    rw [hsz, enumTerms_step]
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨t, by simpa [hk] using ih, rfl⟩
  | add a b iha ihb =>
    have ha := a.size_pos
    have hb := b.size_pos
    obtain ⟨ka, hka⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨kb, hkb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have hsz : (Term.add a b).size = (ka + kb + 1) + 2 := by simp [Term.size, hka, hkb]; omega
    rw [hsz, enumTerms_step]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨a.size, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a, iha, ?_⟩
    rw [List.mem_flatMap]
    have hrem : ka + kb + 1 + 1 - a.size = b.size := by omega
    refine ⟨b, by simpa [hrem] using ihb, by simp⟩
  | mul a b iha ihb =>
    have ha := a.size_pos
    have hb := b.size_pos
    obtain ⟨ka, hka⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨kb, hkb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have hsz : (Term.mul a b).size = (ka + kb + 1) + 2 := by simp [Term.size, hka, hkb]; omega
    rw [hsz, enumTerms_step]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨a.size, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a, iha, ?_⟩
    rw [List.mem_flatMap]
    have hrem : ka + kb + 1 + 1 - a.size = b.size := by omega
    refine ⟨b, by simpa [hrem] using ihb, by simp⟩

/-- Build the table `[L_0, L_1, ..., L_s]` of all formulas at depth `d` of sizes
    `0..s`. Purely structural on `s` (first argument). -/
def enumFormulasTable : Nat → (d : Nat) → List (List (Formula d))
  | 0, _ => [[]]
  | s' + 1, d =>
    let prev := enumFormulasTable s' d
    let prevNext := enumFormulasTable s' (d + 1)
    let termTbl := enumTermsTable d s'
    let eqs := (List.range s').flatMap fun sa =>
      (termTbl.getD sa []).flatMap fun a =>
        (termTbl.getD (s' - sa) []).map fun b => .eq a b
    let nots := (prev.getD s' []).map .not
    let exs := (prevNext.getD s' []).map .ex
    let ands := (List.range s').flatMap fun sa =>
      (prev.getD sa []).flatMap fun a =>
        (prev.getD (s' - sa) []).map fun b => .and a b
    prev ++ [eqs ++ nots ++ exs ++ ands]

/-- All formulas at depth `d` of exact AST size `s`. -/
def enumFormulas (d s : Nat) : List (Formula d) :=
  (enumFormulasTable s d).getD s []

private theorem enumFormulasTable_length :
    ∀ (s d : Nat), (enumFormulasTable s d).length = s + 1
  | 0, _ => rfl
  | s' + 1, d => by
    simp [enumFormulasTable, enumFormulasTable_length s' d]

private theorem enumFormulasTable_prefix :
    ∀ (s d i : Nat), i ≤ s →
      (enumFormulasTable s d).getD i [] = (enumFormulasTable i d).getD i []
  | 0, _, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | s' + 1, d, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hle : i ≤ s' := Nat.le_of_lt_succ hlt
      have hlen : i < (enumFormulasTable s' d).length := by
        rw [enumFormulasTable_length]; omega
      simp only [enumFormulasTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact enumFormulasTable_prefix s' d i hle

private theorem enumFormulas_step (d s' : Nat) :
    enumFormulas d (s' + 1) =
      ((List.range s').flatMap fun sa =>
        (enumTerms d sa).flatMap fun a =>
          (enumTerms d (s' - sa)).map fun b => .eq a b) ++
      (enumFormulas d s').map .not ++
      (enumFormulas (d + 1) s').map .ex ++
      ((List.range s').flatMap fun sa =>
        (enumFormulas d sa).flatMap fun a =>
          (enumFormulas d (s' - sa)).map fun b => .and a b) := by
  simp only [enumFormulas, enumFormulasTable]
  have hlen : (enumFormulasTable s' d).length = s' + 1 := enumFormulasTable_length s' d
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  have heq_eqs :
      ((List.range s').flatMap fun sa =>
        ((enumTermsTable d s').getD sa []).flatMap fun a =>
          ((enumTermsTable d s').getD (s' - sa) []).map fun b => Formula.eq a b) =
      ((List.range s').flatMap fun sa =>
        (enumTerms d sa).flatMap fun a =>
          (enumTerms d (s' - sa)).map fun b => Formula.eq a b) := by
    apply flatMap_congr
    intro sa hsa
    rw [List.mem_range] at hsa
    simp only [enumTerms]
    rw [enumTermsTable_prefix d s' sa (by omega)]
    apply flatMap_congr
    intro a _
    rw [enumTermsTable_prefix d s' (s' - sa) (by omega)]
  have heq_ands :
      ((List.range s').flatMap fun sa =>
        ((enumFormulasTable s' d).getD sa []).flatMap fun a =>
          ((enumFormulasTable s' d).getD (s' - sa) []).map fun b => Formula.and a b) =
      ((List.range s').flatMap fun sa =>
        (enumFormulas d sa).flatMap fun a =>
          (enumFormulas d (s' - sa)).map fun b => Formula.and a b) := by
    apply flatMap_congr
    intro sa hsa
    rw [List.mem_range] at hsa
    simp only [enumFormulas]
    rw [enumFormulasTable_prefix s' d sa (by omega)]
    apply flatMap_congr
    intro a _
    rw [enumFormulasTable_prefix s' d (s' - sa) (by omega)]
  rw [heq_eqs, heq_ands]; rfl

theorem mem_enumFormulas {d : Nat} (φ : Formula d) : φ ∈ enumFormulas d φ.size := by
  induction φ with
  | eq a b =>
    have ha := a.size_pos
    have hb := b.size_pos
    have hsz : (Formula.eq a b).size = (a.size + b.size) + 1 := by simp [Formula.size]; omega
    rw [hsz, enumFormulas_step]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    rw [List.mem_flatMap]
    refine ⟨a.size, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a, mem_enumTerms a, ?_⟩
    rw [List.mem_map]
    have hrem : a.size + b.size - a.size = b.size := by omega
    exact ⟨b, by simpa [hrem] using mem_enumTerms b, rfl⟩
  | not f ih =>
    have hsz : (Formula.not f).size = f.size + 1 := by simp [Formula.size]; omega
    rw [hsz, enumFormulas_step]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨f, ih, rfl⟩
  | ex f ih =>
    have hsz : (Formula.ex f).size = f.size + 1 := by simp [Formula.size]; omega
    rw [hsz, enumFormulas_step]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨f, ih, rfl⟩
  | and a b iha ihb =>
    have ha := a.size_pos
    have hb := b.size_pos
    have hsz : (Formula.and a b).size = (a.size + b.size) + 1 := by simp [Formula.size]; omega
    rw [hsz, enumFormulas_step]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨a.size, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a, iha, ?_⟩
    rw [List.mem_map]
    have hrem : a.size + b.size - a.size = b.size := by omega
    exact ⟨b, by simpa [hrem] using ihb, rfl⟩

/-- A list `cover` is a sound upper-bound cover for size `n` if every unique
    solution `m` of any size-`n` formula is also uniquely defined by some `ψ ∈ cover`.
    Both unpruned `enumFormulas 0 n` and future proven-sound pruned enumerators
    implement this interface. -/
def IsSoundCover (n : Nat) (cover : List (Formula 0)) : Prop :=
  ∀ φ : Formula 0, φ.size = n → ∀ m : Nat, UniqueSol φ m → ∃ ψ ∈ cover, UniqueSol ψ m

theorem enumFormulas_isSoundCover (n : Nat) : IsSoundCover n (enumFormulas 0 n) := by
  intro φ h_size m h_uniq
  exact ⟨φ, h_size ▸ mem_enumFormulas φ, h_uniq⟩

end RayoFOA
