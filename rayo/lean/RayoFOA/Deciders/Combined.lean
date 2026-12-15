import RayoFOA.Defs
import RayoFOA.Enum
import RayoFOA.PrunedEnum
import RayoFOA.Deciders.FreeVar
import RayoFOA.Deciders.Eval
import RayoFOA.Deciders.EvalExact
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.UnivInst
import RayoFOA.Deciders.UnusedEx
import RayoFOA.Deciders.PolyPos
import RayoFOA.Deciders.Conj

/-!
# Combined Decider & `IsRayoFOA` Proof Harness

Combines all modular deciders into `decideBound k φ : Bool`, proves its
soundness (`decideBound_sound`), and provides `isRayoFOA_of_cover` so each
size proof can run the deciders via kernel `decide` and only prove any
remaining holdouts individually.
-/

namespace RayoFOA

/-- Combined sound decider: if `decideBound k φ = true`, then every unique
    solution `m` of `φ` satisfies `m ≤ k` (including when `φ` has no unique solution). -/
def decideBound (k : Nat) (φ : Formula 0) : Bool :=
  decideNoFreeVar φ ||
  decidePolyQF k φ ||
  decideInnerExTaut φ ||
  decideNotExNotExTaut φ ||
  decideDominated 1 (min k 2) φ ||
  decideProdOneXLe k φ ||
  decideSuccDiv k φ ||
  decideNotExExDom k φ ||
  decideForallExUnsat φ ||
  decideForallExDom k φ ||
  decideExNotExIdent φ ||
  decidePolyPos φ ||
  decideExBivBound k φ ||
  decideNotExAddBound k φ ||
  decideUnivInst φ ||
  decideUnivInst2 φ ||
  decideUnivInst3 φ ||
  decideConj k φ ||
  decideUnusedEx k φ ||
  decideDominatedExact 3 12 k φ ||
  (evalExact 3 12 (fun _ => k + 1) φ == .ttrue && evalExact 3 12 (fun _ => k + 2) φ == .ttrue)

theorem decideBound_sound (k : Nat) (φ : Formula 0) (h : decideBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  simp only [decideBound, Bool.or_eq_true] at h
  rcases h with (((((((((((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20) | h21
  · intro m hm; exact absurd hm (decideNoFreeVar_sound φ h1 m)
  · exact decidePolyQF_sound k φ h2
  · intro m hm; exact absurd hm.1 (decideInnerExTaut_sound φ h3 m)
  · intro m hm; exact absurd hm (decideNotExNotExTaut_sound φ h4 m)
  · intro m hm; exact Nat.le_trans (decideDominated_sound 1 (min k 2) φ h5 m hm) (Nat.min_le_left k 2)
  · exact decideProdOneXLe_sound k φ h6
  · exact decideSuccDiv_sound k φ h7
  · exact decideNotExExDom_sound k φ h8
  · intro m hm; exact absurd hm.1 (decideForallExUnsat_sound φ h9 m)
  · exact decideForallExDom_sound k φ h10
  · intro m hm; exact absurd hm (decideExNotExIdent_sound φ h11 m)
  · intro m hm; exact absurd hm (decidePolyPos_sound φ h12 m)
  · exact decideExBivBound_sound k φ h13
  · exact decideNotExAddBound_sound k φ h14
  · intro m hm; exact absurd hm.1 (decideUnivInst_sound φ h15 m)
  · intro m hm; exact absurd hm.1 (decideUnivInst2_sound φ h16 m)
  · intro m hm; exact absurd hm.1 (decideUnivInst3_sound φ h17 m)
  · exact decideConj_sound k φ h18
  · exact decideUnusedEx_sound k φ h19
  · exact decideDominatedExact_sound 3 12 k φ h20
  · simp only [Bool.and_eq_true, beq_iff_eq] at h21
    intro m ⟨_, huniq⟩
    have e1 := huniq (k + 1) (evalExact_ttrue h21.1)
    have e2 := huniq (k + 2) (evalExact_ttrue h21.2)
    omega

/-- Filter a cover down to only the holdout formulas not decided by `decideBound k`. -/
def holdoutsOf (k : Nat) (cover : List (Formula 0)) : List (Formula 0) :=
  cover.filter (fun φ => !decideBound k φ)

/-- Main proof harness: to prove `IsRayoFOA n k` using any sound cover `cover`
    (such as `enumFormulas 0 n` or a future proven-sound pruned cover), it suffices to:
    1. Exhibit a champion `champ` of size `n` with `UniqueSol champ k`, and
    2. Prove `∀ m, UniqueSol φ m → m ≤ k` for every `φ ∈ holdoutsOf k cover`. -/
theorem isRayoFOA_of_cover (n k : Nat) (champ : Formula 0) (cover : List (Formula 0))
    (h_cover : IsSoundCover n cover)
    (h_size : champ.size = n)
    (h_uniq : UniqueSol champ k)
    (h_holdouts : ∀ φ ∈ holdoutsOf k cover, ∀ m : Nat, UniqueSol φ m → m ≤ k) :
    IsRayoFOA n k := by
  refine ⟨⟨champ, h_size, h_uniq⟩, ?_⟩
  intro φ hφ m hm
  obtain ⟨ψ, hψ_mem, hψ_uniq⟩ := h_cover φ hφ m hm
  cases hdec : decideBound k ψ with
  | true => exact decideBound_sound k ψ hdec m hψ_uniq
  | false =>
    have hmem : ψ ∈ holdoutsOf k cover := by
      simp [holdoutsOf, hψ_mem, hdec]
    exact h_holdouts ψ hmem m hψ_uniq

/-- Special case when `holdoutsOf k cover = []` (100% decided by deciders!). -/
theorem isRayoFOA_of_no_holdouts (n k : Nat) (champ : Formula 0) (cover : List (Formula 0))
    (h_cover : IsSoundCover n cover)
    (h_size : champ.size = n)
    (h_uniq : UniqueSol champ k)
    (h_empty : holdoutsOf k cover = []) :
    IsRayoFOA n k :=
  isRayoFOA_of_cover n k champ cover h_cover h_size h_uniq (by simp [h_empty])

/-- Helper: build the numeral term `S^k(0)` at depth `0`. -/
def Term.numeral : Nat → Term 0
  | 0     => .zero
  | k + 1 => .succ (Term.numeral k)

theorem Term.eval_numeral (k : Nat) (env : Fin 1 → Nat) :
    (Term.numeral k).eval env = k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [Term.numeral, Term.eval, ih]

theorem Term.size_numeral (k : Nat) : (Term.numeral k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [Term.numeral, Term.size, ih]; omega

/-- Standard champion formula `x = S^k(0)` of AST size `k + 3` uniquely defining `k`. -/
def numeralFormula (k : Nat) : Formula 0 :=
  .eq (.var ⟨0, by omega⟩) (Term.numeral k)

theorem numeralFormula_size (k : Nat) : (numeralFormula k).size = k + 3 := by
  simp [numeralFormula, Formula.size, Term.size, Term.size_numeral]
  omega

theorem numeralFormula_uniqueSol (k : Nat) : UniqueSol (numeralFormula k) k := by
  constructor
  · simp [Sat, numeralFormula, Formula.eval, Term.eval, Term.eval_numeral]
  · intro m hm
    simp [Sat, numeralFormula, Formula.eval, Term.eval, Term.eval_numeral] at hm
    exact hm

/-- Incremental step harness: prove `IsRayoFOA n k` using only exact-size pruned
    formulas `enumPrunedExact n`, delegating all smaller sizes `s < n` to `h_smaller`. -/
theorem isRayoFOA_of_prunedExact (n k : Nat) (champ : Formula 0)
    (h_size : champ.size = n)
    (h_uniq : UniqueSol champ k)
    (h_smaller : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m : Nat, UniqueSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsOf k (enumPrunedExact n), ∀ m : Nat, UniqueSol φ m → m ≤ k) :
    IsRayoFOA n k := by
  refine ⟨⟨champ, h_size, h_uniq⟩, ?_⟩
  intro φ hφ m hm
  rcases enumPrunedExact_step n φ hφ m hm with ⟨s', hs', ψ, hsz, hψ⟩ | ⟨ψ, hψ_mem, hψ_uniq⟩
  · exact h_smaller s' hs' ψ hsz m hψ
  · cases hdec : decideBound k ψ with
    | true => exact decideBound_sound k ψ hdec m hψ_uniq
    | false =>
      have hmem : ψ ∈ holdoutsOf k (enumPrunedExact n) := by
        simp [holdoutsOf, hψ_mem, hdec]
      exact h_holdouts ψ hmem m hψ_uniq

/-- Slice a list `[start, start + len)` for parallel chunked kernel verification. -/
def listSlice {α : Type} (l : List α) (start len : Nat) : List α :=
  (l.drop start).take len

theorem mem_of_mem_holdoutsOf_slices (k : Nat) (l : List (Formula 0)) (c1 c2 c3 c4 : Nat)
    (hcover : l.length ≤ c1 + c2 + c3 + c4) (φ : Formula 0) (hmem : φ ∈ holdoutsOf k l) :
    φ ∈ holdoutsOf k (listSlice l 0 c1) ∨
    φ ∈ holdoutsOf k (listSlice l c1 c2) ∨
    φ ∈ holdoutsOf k (listSlice l (c1 + c2) c3) ∨
    φ ∈ holdoutsOf k (listSlice l (c1 + c2 + c3) c4) := by
  simp only [holdoutsOf, List.mem_filter] at hmem ⊢
  obtain ⟨hl, hdec⟩ := hmem
  have hsplit : l = listSlice l 0 c1 ++ listSlice l c1 c2 ++
      listSlice l (c1 + c2) c3 ++ listSlice l (c1 + c2 + c3) c4 := by
    simp only [listSlice, List.drop_zero]
    have h1 := (List.take_append_drop c1 l).symm
    have h2 := (List.take_append_drop c2 (l.drop c1)).symm
    have h3 := (List.take_append_drop c3 (l.drop (c1 + c2))).symm
    have h4 : (l.drop (c1 + c2 + c3)).take c4 = l.drop (c1 + c2 + c3) :=
      List.take_of_length_le (by simp; omega)
    rw [h4]
    rw [List.drop_drop] at h2 h3
    rw [List.append_assoc, List.append_assoc, ← h3, ← h2, ← h1]
  rw [hsplit] at hl
  simp only [List.mem_append] at hl
  rcases hl with ((h1 | h2) | h3) | h4
  · exact Or.inl ⟨h1, hdec⟩
  · exact Or.inr (Or.inl ⟨h2, hdec⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, hdec⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h4, hdec⟩))

end RayoFOA
