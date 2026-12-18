import RayoFOA.Deciders.Verdict
import RayoFOA.Deciders.Bound12

/-!
# Extended `Verdict` Deciders for Size 11+

Wraps proven-sound `unsat` and `allLe` deciders from `PolyPos` and `Bound12`
into `Decider` values that can be appended to `standardDeciders` without
invalidating `Small` / `Size9` / `Size10` `.olean` caches.
-/

namespace RayoFOA

/-- `decideBivMod` as a `Verdict` decider (`.unsat`). -/
def verdictBivMod (φ : Formula 0) : Verdict :=
  if decideBivMod φ then .unsat else .unknown

theorem verdictBivMod_sound (φ : Formula 0) : (verdictBivMod φ).Holds φ := by
  unfold verdictBivMod
  split
  · rename_i h; exact decideBivMod_sound φ h
  · trivial

def bivModDecider : Decider := ⟨verdictBivMod, verdictBivMod_sound⟩

/-- `decideForallExUnsat` as a `Verdict` decider (`.unsat`). -/
def verdictForallExUnsat (φ : Formula 0) : Verdict :=
  if decideForallExUnsat φ then .unsat else .unknown

theorem verdictForallExUnsat_sound (φ : Formula 0) : (verdictForallExUnsat φ).Holds φ := by
  unfold verdictForallExUnsat
  split
  · rename_i h; exact decideForallExUnsat_sound φ h
  · trivial

def forallExUnsatDecider : Decider := ⟨verdictForallExUnsat, verdictForallExUnsat_sound⟩

/-- `decideNotExAddBound k` as a `Verdict` decider (`.allLe k`). -/
def verdictNotExAddBound (k : Nat) (φ : Formula 0) : Verdict :=
  if decideNotExAddBound k φ then .allLe k else .unknown

theorem verdictNotExAddBound_sound (k : Nat) (φ : Formula 0) :
    (verdictNotExAddBound k φ).Holds φ := by
  unfold verdictNotExAddBound
  split
  · rename_i h
    intro m hsat
    by_cases hle : m ≤ k
    · exact hle
    · exfalso
      have hgt : k < m := by omega
      match φ with
      | .not (.ex (.eq a b)) =>
        simp only [decideNotExAddBound, Bool.or_eq_true] at h
        rcases h with (h1 | h2) | h3
        · obtain ⟨y, hy⟩ := addEqSatAbove_sound k a b h1 m hgt; exact hsat ⟨y, hy⟩
        · obtain ⟨y, hy⟩ := addEqSatAbove_sound k b a h2 m hgt; exact hsat ⟨y, hy.symm⟩
        · obtain ⟨y, hy⟩ := bivLinY1SatAbove_sound k a b h3 m hgt; exact hsat ⟨y, hy⟩
      | .not (.ex (.ex (.eq a b))) =>
        simp only [decideNotExAddBound, Bool.or_eq_true] at h
        rcases h with ((h1 | h2) | h3) | h4
        · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h1 m hgt
          rw [Term.eval_substY1, Term.eval_substY1] at hy2; exact hsat ⟨0, y2, hy2⟩
        · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h2 m hgt
          rw [Term.eval_substY1, Term.eval_substY1] at hy2; exact hsat ⟨1, y2, hy2⟩
        · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h3 m hgt
          rw [Term.eval_substY2, Term.eval_substY2] at hy1; exact hsat ⟨y1, 0, hy1⟩
        · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h4 m hgt
          rw [Term.eval_substY2, Term.eval_substY2] at hy1; exact hsat ⟨y1, 1, hy1⟩
      | .eq _ _ | .and _ _ | .ex _
      | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
      | .not (.ex (.not _)) | .not (.ex (.and _ _))
      | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
        simp [decideNotExAddBound] at h
  · trivial

def notExAddBoundDecider (k : Nat) : Decider :=
  ⟨verdictNotExAddBound k, verdictNotExAddBound_sound k⟩

/-- `decideForallExBound k` as a `Verdict` decider (`.allLe k`). -/
def verdictForallExBound (k : Nat) (φ : Formula 0) : Verdict :=
  if decideForallExBound k φ then .allLe k else .unknown

theorem verdictForallExBound_sound (k : Nat) (φ : Formula 0) :
    (verdictForallExBound k φ).Holds φ := by
  unfold verdictForallExBound
  split
  · rename_i h; exact decideForallExBound_allLe k φ h
  · trivial

def forallExBoundDecider (k : Nat) : Decider :=
  ⟨verdictForallExBound k, verdictForallExBound_sound k⟩

/-- `decideExBivBound k` as a `Verdict` decider (`.allLe k`). -/
def verdictExBivBound (k : Nat) (φ : Formula 0) : Verdict :=
  if decideExBivBound k φ then .allLe k else .unknown

theorem verdictExBivBound_sound (k : Nat) (φ : Formula 0) :
    (verdictExBivBound k φ).Holds φ := by
  unfold verdictExBivBound
  split
  · rename_i h; exact decideExBivBound_allLe k φ h
  · trivial

def exBivBoundDecider (k : Nat) : Decider :=
  ⟨verdictExBivBound k, verdictExBivBound_sound k⟩

/-- Extended deciders for Size 11+. -/
def extendedDeciders (k : Nat) : List Decider :=
  [ notExAddBoundDecider k
  , bivModDecider
  , forallExUnsatDecider
  , forallExBoundDecider k
  , exBivBoundDecider k
  ]

end RayoFOA
