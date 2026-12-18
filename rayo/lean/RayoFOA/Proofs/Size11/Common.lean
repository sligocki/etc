import RayoFOA.Deciders.Standard

/-!
# Shared Configuration & Slicing Helpers for `Size11`
-/

namespace RayoFOA

def ds11 : List Decider :=
  [ freeVarDecider
  , evalDecider 2 3
  , polyQFDecider
  , pnfDecider
  , univInstDecider
  , conjDecider 9
  , diophDecider 9
  , unitSuccDecider
  , higherDecider
  , higherExtDecider
  , polyPosDecider
  , notExAddBoundDecider 9
  , bivModDecider
  , forallExUnsatDecider
  , forallExBoundDecider 9
  , exBivBoundDecider 9
  , evalDecider 10 9
  , evalExactDecider 3 12 9
  ]

def holdouts11 (l : List (Formula 0)) : List (Formula 0) :=
  holdoutsPipelineSafe ds11 .both 9 l

theorem mem_of_mem_holdouts11_slices6 (l : List (Formula 0)) (c : Nat)
    (hcover : l.length ≤ 6 * c) (φ : Formula 0) (hmem : φ ∈ holdouts11 l) :
    φ ∈ holdouts11 (listSlice l 0 c) ∨
    φ ∈ holdouts11 (listSlice l c c) ∨
    φ ∈ holdouts11 (listSlice l (2 * c) c) ∨
    φ ∈ holdouts11 (listSlice l (3 * c) c) ∨
    φ ∈ holdouts11 (listSlice l (4 * c) c) ∨
    φ ∈ holdouts11 (listSlice l (5 * c) c) := by
  simp only [holdouts11, holdoutsPipelineSafe, List.mem_filter] at hmem ⊢
  obtain ⟨⟨⟨hl, hu⟩, hs⟩, hd⟩ := hmem
  have hsplit : l =
      listSlice l 0 c ++ listSlice l c c ++ listSlice l (2 * c) c ++
      listSlice l (3 * c) c ++ listSlice l (4 * c) c ++ listSlice l (5 * c) c := by
    simp only [listSlice, List.drop_zero]
    have h1 := (List.take_append_drop c l).symm
    have h2 := (List.take_append_drop c (l.drop c)).symm
    have h3 := (List.take_append_drop c (l.drop (2 * c))).symm
    have h4 := (List.take_append_drop c (l.drop (3 * c))).symm
    have h5 := (List.take_append_drop c (l.drop (4 * c))).symm
    have h6 : (l.drop (5 * c)).take c = l.drop (5 * c) :=
      List.take_of_length_le (by simp; omega)
    rw [h6]
    rw [List.drop_drop] at h2 h3 h4 h5
    have e2 : c + c = 2 * c := by omega
    have e3 : 2 * c + c = 3 * c := by omega
    have e4 : 3 * c + c = 4 * c := by omega
    have e5 : 4 * c + c = 5 * c := by omega
    rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        ← h5, ← h4, ← h3, ← h2, ← h1]
  rw [hsplit] at hl
  simp only [List.mem_append] at hl
  rcases hl with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact Or.inl ⟨⟨⟨h1, hu⟩, hs⟩, hd⟩
  · exact Or.inr (Or.inl ⟨⟨⟨h2, hu⟩, hs⟩, hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨⟨h3, hu⟩, hs⟩, hd⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨h4, hu⟩, hs⟩, hd⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨h5, hu⟩, hs⟩, hd⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨⟨h6, hu⟩, hs⟩, hd⟩))))

end RayoFOA
