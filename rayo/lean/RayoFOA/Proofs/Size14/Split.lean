import RayoFOA.Proofs.Size14.Common

/-!
# Low-Memory Modulo Splitting Helper for Size 14 Chunks

Splits `s14EqsAtByTag d s' sa btag` into `n` disjoint buckets `k = 0 .. n-1` by the index of `a`
in `enumPrunedTerms d sa`, keeping every `decide +kernel` file under ~8 GB peak RSS.
-/

namespace RayoFOA

def filterMod {α : Type} (k n : Nat) (l : List α) : List α :=
  (l.zipIdx).filterMap fun (a, i) => if i % n == k then some a else none

def s14EqsAtByTagMod (d s' sa btag k n : Nat) : List (Formula d) :=
  let sb := s' - sa
  (filterMod k n (enumPrunedTerms d sa)).flatMap fun a =>
    (enumPrunedTerms d sb).flatMap fun b =>
      if termTag b == btag && (sa < sb || a.cmp b == .lt) then [.eq a b] else []

theorem mem_filterMod {α : Type} {l : List α} {a : α} (h : a ∈ l) {n : Nat} (hn : 0 < n) :
    ∃ k < n, a ∈ filterMod k n l := by
  have hzip : ∃ i, (a, i) ∈ l.zipIdx := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, by rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by simp⟩⟩
  obtain ⟨i, hi⟩ := hzip
  refine ⟨i % n, Nat.mod_lt i hn, ?_⟩
  simp only [filterMod, List.mem_filterMap]
  exact ⟨(a, i), hi, by simp⟩

theorem mem_s14EqsAtByTagMod {d s' sa : Nat} {a b : Term d}
    (ha : a ∈ enumPrunedTerms d sa) (hb : b ∈ enumPrunedTerms d (s' - sa))
    (hord : (sa < s' - sa || a.cmp b == .lt) = true) {n : Nat} (hn : 0 < n) :
    ∃ k < n, Formula.eq a b ∈ s14EqsAtByTagMod d s' sa (termTag b) k n := by
  obtain ⟨k, hk, hak⟩ := mem_filterMod ha hn
  refine ⟨k, hk, ?_⟩
  simp only [s14EqsAtByTagMod, List.mem_flatMap]
  exact ⟨a, hak, b, hb, by simp [hord]⟩

end RayoFOA
