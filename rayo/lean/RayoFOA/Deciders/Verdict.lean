import RayoFOA.Defs

/-!
# Shared Logical `Verdict` & `Decider` Framework for `Rayo_FOA` and `Mayo_FOA`

Modeled after the Rust `Decision` / `MayoEvidence` design, every decider returns
a single logical `Verdict` describing what was proven about `Sat φ : Nat → Prop`:

- `unknown`          : no conclusion (holdout)
- `unsat`            : `∀ m, ¬ Sat φ m` (bounds both Rayo & Mayo for any `k`)
- `constSat`         : `∀ m, Sat φ m ↔ Sat φ 0` (subsumes `NoFreeVar` & tautologies)
- `witness w`        : `Sat φ w` (bounds both Rayo & Mayo whenever `w ≤ k`)
- `allLe b`          : `∀ m, Sat φ m → m ≤ b` (bounds both Rayo & Mayo whenever `b ≤ k`)
- `notUnique opt`    : `(¬ ∃ m, UniqueSol φ m) ∧ (∀ w, opt = some w → Sat φ w)`
                       (bounds Rayo for any `k`, and Mayo whenever `opt = some w` with `w ≤ k`)

`Decider` is a first-class bundled interface (`run` + `sound`) so new deciders can
be composed in `Pipeline.lean` without modifying existing proof files.
-/

namespace RayoFOA

inductive Verdict where
  | unknown
  | unsat
  | constSat
  | witness   (w : Nat)
  | allLe     (b : Nat)
  | notUnique (w : Option Nat)
  deriving DecidableEq, Repr

/-- Semantics of a `Verdict` for a predicate `P : Nat → Prop`. -/
def Verdict.HoldsP (P : Nat → Prop) : Verdict → Prop
  | .unknown       => True
  | .unsat         => ∀ m : Nat, ¬ P m
  | .constSat      => ∀ m : Nat, P m ↔ P 0
  | .witness w     => P w
  | .allLe b       => ∀ m : Nat, P m → m ≤ b
  | .notUnique opt =>
      (¬ ∃ m : Nat, P m ∧ ∀ m' : Nat, P m' → m' = m) ∧
      (∀ w : Nat, opt = some w → P w)

/-- Semantics of a `Verdict` for a formula `φ`. -/
def Verdict.Holds (φ : Formula 0) (v : Verdict) : Prop :=
  v.HoldsP (Sat φ)

/-- Target mode for bounding formulas. -/
inductive Mode where
  | rayo
  | mayo
  | both
  deriving DecidableEq, Repr

/-- Whether `v` is strong enough to prove `∀ m, UniqueSol φ m → m ≤ k`. -/
def Verdict.boundsRayo (k : Nat) : Verdict → Bool
  | .unknown     => false
  | .unsat       => true
  | .constSat    => true
  | .witness w   => w ≤ k
  | .allLe b     => b ≤ k
  | .notUnique _ => true

/-- Whether `v` is strong enough to prove `∀ m, MinSol φ m → m ≤ k`. -/
def Verdict.boundsMayo (k : Nat) : Verdict → Bool
  | .unknown            => false
  | .unsat              => true
  | .constSat           => true
  | .witness w          => w ≤ k
  | .allLe b            => b ≤ k
  | .notUnique (some w) => w ≤ k
  | .notUnique none     => false

/-- Whether `v` satisfies the target `mode` at bound `k`. -/
def Verdict.bounds (mode : Mode) (k : Nat) (v : Verdict) : Bool :=
  match mode with
  | .rayo => v.boundsRayo k
  | .mayo => v.boundsMayo k
  | .both => v.boundsRayo k && v.boundsMayo k

theorem Verdict.boundsRayo_sound {φ : Formula 0} {v : Verdict} {k : Nat}
    (hv : v.Holds φ) (hb : v.boundsRayo k = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  cases v with
  | unknown => simp [Verdict.boundsRayo] at hb
  | unsat => exact False.elim (hv m hm.1)
  | constSat =>
    have h0 : Sat φ 0 := (hv m).mp hm.1
    have h1 : Sat φ 1 := (hv 1).mpr h0
    have := hm.2 0 h0; have := hm.2 1 h1; omega
  | witness w =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hm.2 w hv; omega
  | allLe b =>
    simp only [Verdict.boundsRayo, decide_eq_true_eq] at hb
    have := hv m hm.1; omega
  | notUnique opt =>
    exact False.elim (hv.1 ⟨m, hm.1, hm.2⟩)

theorem Verdict.boundsMayo_sound {φ : Formula 0} {v : Verdict} {k : Nat}
    (hv : v.Holds φ) (hb : v.boundsMayo k = true) :
    ∀ m : Nat, MinSol φ m → m ≤ k := by
  intro m hm
  cases v with
  | unknown => simp [Verdict.boundsMayo] at hb
  | unsat => exact False.elim (hv m hm.1)
  | constSat =>
    have h0 : Sat φ 0 := (hv m).mp hm.1
    have := hm.2 0 h0; omega
  | witness w =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hm.2 w hv; omega
  | allLe b =>
    simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
    have := hv m hm.1; omega
  | notUnique opt =>
    cases opt with
    | none => simp [Verdict.boundsMayo] at hb
    | some w =>
      simp only [Verdict.boundsMayo, decide_eq_true_eq] at hb
      have := hm.2 w (hv.2 w rfl); omega

/-- Chain two verdicts: keep `v1` if it already bounds `mode` at `k`, else try `v2`. -/
def Verdict.orElse (mode : Mode) (k : Nat) (v1 v2 : Verdict) : Verdict :=
  if v1.bounds mode k then v1 else v2

theorem Verdict.orElse_soundP {P : Nat → Prop} {mode : Mode} {k : Nat} {v1 v2 : Verdict}
    (h1 : v1.HoldsP P) (h2 : v2.HoldsP P) : (v1.orElse mode k v2).HoldsP P := by
  unfold Verdict.orElse
  split
  · exact h1
  · exact h2

theorem Verdict.orElse_sound {φ : Formula 0} {mode : Mode} {k : Nat} {v1 v2 : Verdict}
    (h1 : v1.Holds φ) (h2 : v2.Holds φ) : (v1.orElse mode k v2).Holds φ :=
  Verdict.orElse_soundP h1 h2

theorem Verdict.holdsP_of_iff {P Q : Nat → Prop} {v : Verdict}
    (heq : ∀ m : Nat, P m ↔ Q m) (hv : v.HoldsP Q) : v.HoldsP P := by
  cases v with
  | unknown => trivial
  | unsat => intro m hm; exact hv m ((heq m).mp hm)
  | constSat => intro m; rw [heq m, heq 0]; exact hv m
  | witness w => exact (heq w).mpr hv
  | allLe b => intro m hm; exact hv m ((heq m).mp hm)
  | notUnique opt =>
    refine ⟨?_, fun w hw => (heq w).mpr (hv.2 w hw)⟩
    rintro ⟨m, hm, huniq⟩
    exact hv.1 ⟨m, (heq m).mp hm, fun m' hm' => huniq m' ((heq m').mpr hm')⟩

theorem Verdict.holds_of_equiv {φ ψ : Formula 0} {v : Verdict}
    (heq : ∀ m : Nat, Sat φ m ↔ Sat ψ m) (hv : v.Holds ψ) : v.Holds φ :=
  Verdict.holdsP_of_iff heq hv

/-- Helper: two distinct witnesses `a ≠ b` give `.notUnique (some (min a b))`. -/
theorem Verdict.holdsP_notUnique_of_two {P : Nat → Prop} {a b : Nat}
    (hab : a ≠ b) (ha : P a) (hb : P b) :
    (Verdict.notUnique (some (min a b))).HoldsP P := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, _, huniq⟩
    have := huniq a ha; have := huniq b hb; omega
  · intro w hw
    injection hw with hw
    subst hw
    by_cases hle : a ≤ b
    · rw [Nat.min_eq_left hle]; exact ha
    · rw [Nat.min_eq_right (by omega)]; exact hb

/-- Helper: `∀ m > b, P m` gives `.notUnique (some (b + 1))`. -/
theorem Verdict.holdsP_notUnique_of_satAbove {P : Nat → Prop} {b : Nat}
    (h : ∀ m : Nat, b < m → P m) :
    (Verdict.notUnique (some (b + 1))).HoldsP P := by
  have h1 := h (b + 1) (by omega)
  have h2 := h (b + 2) (by omega)
  have := Verdict.holdsP_notUnique_of_two (a := b + 1) (b := b + 2) (by omega) h1 h2
  simpa [Nat.min_eq_left (by omega : b + 1 ≤ b + 2)] using this

/-- Shift a verdict on `P(m + 1)` back to `P(m)` when `¬ P 0` is known. -/
def Verdict.shiftSucc : Verdict → Verdict
  | .unknown            => .unknown
  | .unsat              => .unsat
  | .constSat           => .unknown
  | .witness w          => .witness (w + 1)
  | .allLe b            => .allLe (b + 1)
  | .notUnique (some w) => .notUnique (some (w + 1))
  | .notUnique none     => .notUnique none

theorem Verdict.shiftSucc_sound {P : Nat → Prop} {v : Verdict}
    (h0 : ¬ P 0) (hv : v.HoldsP (fun m => P (m + 1))) : v.shiftSucc.HoldsP P := by
  cases v with
  | unknown => trivial
  | unsat =>
    intro m hm
    cases m with
    | zero => exact h0 hm
    | succ m' => exact hv m' hm
  | constSat => trivial
  | witness w => exact hv
  | allLe b =>
    intro m hm
    cases m with
    | zero => exact False.elim (h0 hm)
    | succ m' => have := hv m' hm; omega
  | notUnique opt =>
    cases opt with
    | none =>
      refine ⟨?_, fun _ h => by simp at h⟩
      rintro ⟨m, hm, huniq⟩
      cases m with
      | zero => exact h0 hm
      | succ m' => exact hv.1 ⟨m', hm, fun n hn => by have := huniq (n + 1) hn; omega⟩
    | some w =>
      refine ⟨?_, fun w' hw' => by injection hw' with hw'; subst hw'; exact hv.2 w rfl⟩
      rintro ⟨m, hm, huniq⟩
      cases m with
      | zero => exact h0 hm
      | succ m' => exact hv.1 ⟨m', hm, fun n hn => by have := huniq (n + 1) hn; omega⟩

/-- A first-class sound decider: maps a `Formula 0` to a sound `Verdict`. -/
structure Decider where
  run   : Formula 0 → Verdict
  sound : ∀ φ : Formula 0, (run φ).Holds φ

end RayoFOA
