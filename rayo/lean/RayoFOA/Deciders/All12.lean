import RayoFOA.PrunedEnum2Sound
import RayoFOA.Deciders.Bound12
import RayoFOA.Deciders.PNF
import RayoFOA.Deciders.Diophantine
import RayoFOA.Deciders.Higher

/-!
# Combined Size-12+ Decider (`All12`)

Bundles `Bound12 + EPNF + Diophantine + Higher` into a single `decideAll12`
decider and provides `isRayoFOA_of_prunedSafeExact` using `enumPrunedSafeExact_step`.
-/

namespace RayoFOA

def decideAll12 (k : Nat) (φ : Formula 0) : Bool :=
  decideBound12 k φ || decideEPNF k φ || decideDiophantine k φ || decideHigher k φ

theorem decideAll12_sound (k : Nat) (φ : Formula 0) (h : decideAll12 k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  unfold decideAll12 at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact decideBound12_sound k φ h1
  · exact decideEPNF_sound k φ h2
  · exact decideDiophantine_sound k φ h3
  · exact decideHigher_sound k φ h4

/-- Filter a sub-slice of `enumPrunedFormulas 0 n` to its holdouts for bound `k`
    (mentioning `x`, passing `hasPrunableSafe`, and undecided by `decideAll12 k`). -/
def holdoutsSafe (k : Nat) (l : List (Formula 0)) : List (Formula 0) :=
  ((l.filter Formula.usesFreeVar).filter (fun f => !f.hasPrunableSafe)).filter (fun f => !decideAll12 k f)

def holdoutsSafe12 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsSafe 12 l

/-- Main driver theorem for `Size12+` using `enumPrunedSafeExact_step` and `decideAll12`. -/
theorem isRayoFOA_of_prunedSafeExact (n k : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : UniqueSol champ k)
    (h_prev : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsSafe k (enumPrunedFormulas 0 n), ∀ m, UniqueSol φ m → m ≤ k) :
    IsRayoFOA n k := by
  refine ⟨⟨champ, h_size, h_champ⟩, ?_⟩
  intro φ hφsz m huniq
  rcases enumPrunedSafeExact_step n φ hφsz m huniq with ⟨s', hs', ψ, hψsz, hψuniq⟩ | ⟨ψ, hψmem, hψuniq⟩
  · exact h_prev s' hs' ψ hψsz m hψuniq
  · cases hd : decideAll12 k ψ with
    | true => exact decideAll12_sound k ψ hd m hψuniq
    | false =>
      simp only [enumPrunedSafeExact, enumPrunedExact, List.mem_filter] at hψmem
      have hho : ψ ∈ holdoutsSafe k (enumPrunedFormulas 0 n) := by
        simp only [holdoutsSafe, List.mem_filter]
        exact ⟨⟨⟨hψmem.1.1, hψmem.1.2⟩, hψmem.2⟩, by simp [hd]⟩
      exact h_holdouts ψ hho m hψuniq

end RayoFOA
