import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.UnivInst
import RayoFOA.Deciders.PolyPos

/-!
# Decider 7: Conjunction & Negated-Conjunction Decider (`Conj`)

1. If `φ = a ∧ b` and either `a` or `b` is proven unsatisfiable (via `decideQFUnsat`,
   `decideUnivInst`, `decideUnivInst2`, `decideInnerExTaut`, or `decidePolyPos`),
   then `φ` is unsatisfiable.
2. If `φ = a ∧ b` and either `a` or `b` has all solutions `≤ k` (i.e. `qfAsymptotic`
   returns `some (false, B)` and `allFalseRange _ (k + 1) B = true`), then every
   solution of `φ` is `≤ k`.
3. If `φ = ¬(a ∧ b)` and both `a` and `b` are proven valid for all `m` (i.e. `¬a`
   and `¬b` are unsatisfiable), then `φ` is unsatisfiable.
-/

namespace RayoFOA

/-- Unified unsatisfiability check (`∀ m, ¬ Sat φ m`). -/
def decideUnsat (φ : Formula 0) : Bool :=
  decideQFUnsat φ ||
  decideUnivInst φ ||
  decideUnivInst2 φ ||
  decideInnerExTaut φ ||
  decidePolyPos φ

theorem decideUnsat_sound (φ : Formula 0) (h : decideUnsat φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  simp only [decideUnsat, Bool.or_eq_true] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact decideQFUnsat_sound φ h1
  · exact decideUnivInst_sound φ h2
  · exact decideUnivInst2_sound φ h3
  · exact decideInnerExTaut_sound φ h4
  · exact decidePolyPos_unsat φ h5

/-- Returns `true` if `φ` is QF and every `m` with `Sat φ m` satisfies `m ≤ k`. -/
def decideQFAllLe (k : Nat) (φ : Formula 0) : Bool :=
  match qfAsymptotic φ with
  | some (false, B) => allFalseRange φ (k + 1) B
  | _ => false

theorem decideQFAllLe_sound (k : Nat) (φ : Formula 0) (h : decideQFAllLe k φ = true) :
    ∀ m : Nat, Sat φ m → m ≤ k := by
  simp only [decideQFAllLe] at h
  cases hq : qfAsymptotic φ with
  | none => simp [hq] at h
  | some p =>
    rcases p with ⟨v, B⟩
    cases v with
    | true => simp [hq] at h
    | false =>
      simp [hq] at h
      intro m hm
      by_cases hle : m ≤ k
      · exact hle
      · exfalso
        by_cases hB : m ≤ B
        · exact allFalseRange_sound φ (k + 1) B h m (by omega) hB hm
        · exact Bool.false_ne_true ((qfAsymptotic_sound φ false B hq m (by omega)).mp hm)

/-- Decider 7: handles `a ∧ b` and `¬(a ∧ b)`. -/
def decideConj (k : Nat) : Formula 0 → Bool
  | .and a b =>
    decideUnsat a || decideUnsat b || decideQFAllLe k a || decideQFAllLe k b
  | .not (.and a b) =>
    decideUnsat (.not a) && decideUnsat (.not b)
  | _ => false

theorem decideConj_sound (k : Nat) (φ : Formula 0) (h : decideConj k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .and a b =>
    simp only [decideConj, Bool.or_eq_true] at h
    intro m ⟨⟨ha, hb⟩, _⟩
    rcases h with ((h1 | h2) | h3) | h4
    · exact absurd ha (decideUnsat_sound a h1 m)
    · exact absurd hb (decideUnsat_sound b h2 m)
    · exact decideQFAllLe_sound k a h3 m ha
    · exact decideQFAllLe_sound k b h4 m hb
  | .not (.and a b) =>
    simp only [decideConj, Bool.and_eq_true] at h
    intro m ⟨hnot, _⟩
    exfalso
    have ha : Sat a m := Classical.byContradiction (decideUnsat_sound (.not a) h.1 m)
    have hb : Sat b m := Classical.byContradiction (decideUnsat_sound (.not b) h.2 m)
    exact hnot ⟨ha, hb⟩
  | .eq _ _ | .ex _ | .not (.eq _ _) | .not (.not _) | .not (.ex _) =>
    simp [decideConj] at h

end RayoFOA
