import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Verdict

/-!
# Generic `Verdict` Pipeline & Unified `Rayo_FOA` / `Mayo_FOA` Proof Harnesses

`Pipeline.lean` is intentionally decoupled from individual decider modules:
it only depends on `PrunedEnum2Sound` and `Verdict`. Any `ds : List Decider`
can be passed to `runPipeline` and the proof harnesses below, so adding new
deciders for larger sizes never invalidates existing proof `.olean`s.
-/

namespace RayoFOA

/-- Run a list of sound `Decider`s in order, stopping as soon as one bounds `mode` at `k`. -/
def runPipeline (ds : List Decider) (mode : Mode) (k : Nat) (φ : Formula 0) : Verdict :=
  ds.foldl (fun acc d => if acc.bounds mode k then acc else d.run φ) .unknown

private theorem runPipeline_foldl_sound (ds : List Decider) (mode : Mode) (k : Nat)
    (φ : Formula 0) (acc : Verdict) (hacc : acc.Holds φ) :
    (ds.foldl (fun a d => if a.bounds mode k then a else d.run φ) acc).Holds φ := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hacc
    · exact d.sound φ

theorem runPipeline_sound (ds : List Decider) (mode : Mode) (k : Nat) (φ : Formula 0) :
    (runPipeline ds mode k φ).Holds φ :=
  runPipeline_foldl_sound ds mode k φ .unknown trivial

/-- Filter `l` to formulas not bounded by `runPipeline ds mode k`. -/
def holdoutsPipeline (ds : List Decider) (mode : Mode) (k : Nat) (l : List (Formula 0)) :
    List (Formula 0) :=
  l.filter (fun φ => !(runPipeline ds mode k φ).bounds mode k)

/-- Filter a sub-slice of `enumPrunedFormulas 0 n` to safe-pruned holdouts. -/
def holdoutsPipelineSafe (ds : List Decider) (mode : Mode) (k : Nat) (l : List (Formula 0)) :
    List (Formula 0) :=
  ((l.filter Formula.usesFreeVar).filter (fun f => !f.hasPrunableSafe)).filter
    (fun φ => !(runPipeline ds mode k φ).bounds mode k)

/-! ## Unified Proof Harnesses -/

/-- Prove `IsRayoFOA n kRayo ∧ IsMayoFOA n kMayo` in a single pass over `enumPrunedSafeExact n`.
    Uses `k := min kRayo kMayo` as the shared pipeline bound. -/
theorem isRayoAndMayoFOA_of_pipeline (ds : List Decider) (n kRayo kMayo : Nat)
    (champRayo champMayo : Formula 0)
    (h_sizeR : champRayo.size = n) (h_champR : UniqueSol champRayo kRayo)
    (h_sizeM : champMayo.size = n) (h_champM : MinSol champMayo kMayo)
    (h_prevR : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ kRayo)
    (h_prevM : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ kMayo)
    (h_holdouts : ∀ φ ∈ holdoutsPipelineSafe ds .both (min kRayo kMayo) (enumPrunedFormulas 0 n),
      (∀ m, UniqueSol φ m → m ≤ kRayo) ∧ (∀ m, MinSol φ m → m ≤ kMayo)) :
    IsRayoFOA n kRayo ∧ IsMayoFOA n kMayo := by
  let k := min kRayo kMayo
  have hkR : k ≤ kRayo := Nat.min_le_left _ _
  have hkM : k ≤ kMayo := Nat.min_le_right _ _
  constructor
  · refine ⟨⟨champRayo, h_sizeR, h_champR⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumPrunedSafeExact_step_equiv n φ hφsz with hconst | ⟨s', hs', ψ, hψsz, heq⟩ | ⟨ψ, hψmem, heq⟩
    · have h0 : Sat φ 0 := (hconst m).mp hm.1
      have h1 : Sat φ 1 := (hconst 1).mpr h0
      have := hm.2 0 h0; have := hm.2 1 h1; omega
    · have hψ : UniqueSol ψ m :=
        ⟨(heq m).mpr hm.1, fun m' hm' => hm.2 m' ((heq m').mp hm')⟩
      exact h_prevR s' hs' ψ hψsz m hψ
    · have hψ : UniqueSol ψ m :=
        ⟨(heq m).mpr hm.1, fun m' hm' => hm.2 m' ((heq m').mp hm')⟩
      cases hb : (runPipeline ds .both k ψ).bounds .both k with
      | true =>
        simp only [Verdict.bounds, Bool.and_eq_true] at hb
        exact Nat.le_trans (Verdict.boundsRayo_sound (runPipeline_sound ds .both k ψ) hb.1 m hψ) hkR
      | false =>
        simp only [enumPrunedSafeExact, enumPrunedExact, List.mem_filter] at hψmem
        have hho : ψ ∈ holdoutsPipelineSafe ds .both k (enumPrunedFormulas 0 n) := by
          simp only [holdoutsPipelineSafe, List.mem_filter]
          exact ⟨⟨⟨hψmem.1.1, hψmem.1.2⟩, hψmem.2⟩, by simp [hb]⟩
        exact (h_holdouts ψ hho).1 m hψ
  · refine ⟨⟨champMayo, h_sizeM, h_champM⟩, ?_⟩
    intro φ hφsz m hm
    rcases enumPrunedSafeExact_step_equiv n φ hφsz with hconst | ⟨s', hs', ψ, hψsz, heq⟩ | ⟨ψ, hψmem, heq⟩
    · have h0 : Sat φ 0 := (hconst m).mp hm.1
      have := hm.2 0 h0; omega
    · have hψ : MinSol ψ m := minSol_of_equiv (fun x => (heq x).symm) hm
      exact h_prevM s' hs' ψ hψsz m hψ
    · have hψ : MinSol ψ m := minSol_of_equiv (fun x => (heq x).symm) hm
      cases hb : (runPipeline ds .both k ψ).bounds .both k with
      | true =>
        simp only [Verdict.bounds, Bool.and_eq_true] at hb
        exact Nat.le_trans (Verdict.boundsMayo_sound (runPipeline_sound ds .both k ψ) hb.2 m hψ) hkM
      | false =>
        simp only [enumPrunedSafeExact, enumPrunedExact, List.mem_filter] at hψmem
        have hho : ψ ∈ holdoutsPipelineSafe ds .both k (enumPrunedFormulas 0 n) := by
          simp only [holdoutsPipelineSafe, List.mem_filter]
          exact ⟨⟨⟨hψmem.1.1, hψmem.1.2⟩, hψmem.2⟩, by simp [hb]⟩
        exact (h_holdouts ψ hho).2 m hψ

/-- Convenience wrapper when `Rayo_FOA(n) = Mayo_FOA(n) = k` with the same champion. -/
theorem isRayoAndMayoFOA_same (ds : List Decider) (n k : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : UniqueSol champ k)
    (h_prevR : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, UniqueSol φ m → m ≤ k)
    (h_prevM : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsPipelineSafe ds .both k (enumPrunedFormulas 0 n),
      (∀ m, UniqueSol φ m → m ≤ k) ∧ (∀ m, MinSol φ m → m ≤ k)) :
    IsRayoFOA n k ∧ IsMayoFOA n k := by
  have h := isRayoAndMayoFOA_of_pipeline ds n k k champ champ h_size h_champ h_size h_champ.toMinSol
    h_prevR h_prevM (by simpa [Nat.min_self] using h_holdouts)
  exact h

end RayoFOA
