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
  decideUnusedEx k φ ||
  decideDominatedExact (k + 2) 32 k φ ||
  decideMultipleExact (k + 2) 32 (k + 4) φ ||
  decideUnivInst φ ||
  decideUnivInst2 φ ||
  decideInnerExTaut φ ||
  decidePolyPos φ ||
  decideConj k φ

theorem decideBound_sound (k : Nat) (φ : Formula 0) (h : decideBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  simp only [decideBound, Bool.or_eq_true] at h
  rcases h with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · intro m hm; exact absurd hm (decideNoFreeVar_sound φ h1 m)
  · exact decidePolyQF_sound k φ h2
  · exact decideUnusedEx_sound k φ h3
  · exact decideDominatedExact_sound (k + 2) 32 k φ h4
  · intro m hm; exact absurd hm (decideMultipleExact_sound (k + 2) 32 (k + 4) φ h5 m)
  · intro m hm; exact absurd hm.1 (decideUnivInst_sound φ h6 m)
  · intro m hm; exact absurd hm.1 (decideUnivInst2_sound φ h7 m)
  · intro m hm; exact absurd hm.1 (decideInnerExTaut_sound φ h8 m)
  · intro m hm; exact absurd hm (decidePolyPos_sound φ h9 m)
  · exact decideConj_sound k φ h10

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

end RayoFOA
