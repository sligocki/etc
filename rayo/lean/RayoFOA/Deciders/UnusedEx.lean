import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF

/-!
# Decider 5: Unused Quantifier Simplification (`UnusedEx`)

If a formula `φ : Formula 0` contains `∃` quantifiers whose bound variables are
never used (so every variable occurrence is actually the top-level free variable
`Fin.last d`), stripping all those unused `∃` quantifiers yields an equivalent
quantifier-free `Formula 0` that `decidePolyQF` decides 100%!

Purely structural on `{d : Nat}` so it reduces directly in Lean's kernel.
-/

namespace RayoFOA

/-- Lower a term `t : Term d` to `Term 0` if every variable in `t` is the
    top-level free variable `Fin.last d` (no bound variables occur). -/
def Term.toFreeOnly {d : Nat} : Term d → Option (Term 0)
  | .zero    => some .zero
  | .var i   => if i.val == d then some (.var 0) else none
  | .succ s  => (s.toFreeOnly).map .succ
  | .add a b =>
    match a.toFreeOnly, b.toFreeOnly with
    | some a', some b' => some (.add a' b')
    | _, _             => none
  | .mul a b =>
    match a.toFreeOnly, b.toFreeOnly with
    | some a', some b' => some (.mul a' b')
    | _, _             => none

theorem Term.eval_toFreeOnly {d : Nat} (t : Term d) (t' : Term 0)
    (m : Nat) (env : Fin (d + 1) → Nat)
    (hfree : env ⟨d, Nat.lt_succ_self d⟩ = m)
    (h : t.toFreeOnly = some t') :
    t'.eval (fun _ => m) = t.eval env := by
  induction t generalizing t' with
  | zero => simp [Term.toFreeOnly] at h; subst h; rfl
  | var i =>
    simp only [Term.toFreeOnly] at h
    split at h
    · rename_i hi
      simp at hi h; subst h
      have hfin : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi
      rw [hfin]; simp [Term.eval, hfree]
    · simp at h
  | succ s ih =>
    simp only [Term.toFreeOnly, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp [Term.eval, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.toFreeOnly] at h
    cases ha : a.toFreeOnly with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.toFreeOnly with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.toFreeOnly] at h
    cases ha : a.toFreeOnly with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.toFreeOnly with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]

/-- Strip all unused `∃` quantifiers from `φ : Formula d` if no bound variables
    appear anywhere in `φ`, producing an equivalent quantifier-free `Formula 0`. -/
def Formula.stripUnusedEx {d : Nat} : Formula d → Option (Formula 0)
  | .eq a b =>
    match a.toFreeOnly, b.toFreeOnly with
    | some a', some b' => some (.eq a' b')
    | _, _             => none
  | .not f   => (f.stripUnusedEx).map .not
  | .and a b =>
    match a.stripUnusedEx, b.stripUnusedEx with
    | some a', some b' => some (.and a' b')
    | _, _             => none
  | .ex f    => f.stripUnusedEx

theorem Formula.eval_stripUnusedEx {d : Nat} (φ : Formula d) :
    ∀ (ψ : Formula 0) (m : Nat) (env : Fin (d + 1) → Nat),
      env ⟨d, Nat.lt_succ_self d⟩ = m →
      φ.stripUnusedEx = some ψ →
      (Sat ψ m ↔ φ.eval env) := by
  induction φ with
  | eq a b =>
    intro ψ m env hfree h
    simp only [Formula.stripUnusedEx] at h
    cases ha : a.toFreeOnly with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.toFreeOnly with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Sat, Formula.eval, Term.eval_toFreeOnly a a' m env hfree ha,
              Term.eval_toFreeOnly b b' m env hfree hb]
  | not f ih =>
    intro ψ m env hfree h
    simp only [Formula.stripUnusedEx, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp only [Sat, Formula.eval] at ih ⊢
    exact not_congr (ih f' m env hfree hf')
  | and a b iha ihb =>
    intro ψ m env hfree h
    simp only [Formula.stripUnusedEx] at h
    cases ha : a.stripUnusedEx with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.stripUnusedEx with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp only [Sat, Formula.eval] at iha ihb ⊢
        exact and_congr (iha a' m env hfree ha) (ihb b' m env hfree hb)
  | ex f ih =>
    intro ψ m env hfree h
    simp only [Formula.stripUnusedEx] at h
    simp only [Formula.eval]
    constructor
    · intro hsat
      refine ⟨0, (ih ψ m (extendEnv 0 env) ?_ h).mp hsat⟩
      simpa [extendEnv] using hfree
    · rintro ⟨v, hv⟩
      exact (ih ψ m (extendEnv v env) (by simpa [extendEnv] using hfree) h).mpr hv

/-- Decider 5: if stripping unused `∃` yields a QF formula `ψ` decided by
    `decidePolyQF k ψ`, then `∀ m, UniqueSol φ m → m ≤ k`. -/
def decideUnusedEx (k : Nat) (φ : Formula 0) : Bool :=
  match φ.stripUnusedEx with
  | some ψ => decidePolyQF k ψ
  | none   => false

theorem decideUnusedEx_sound (k : Nat) (φ : Formula 0) (h : decideUnusedEx k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  simp only [decideUnusedEx] at h
  cases hs : φ.stripUnusedEx with
  | none => simp [hs] at h
  | some ψ =>
    simp [hs] at h
    intro m ⟨hm, huniq⟩
    have huniq_ψ : UniqueSol ψ m := by
      refine ⟨(Formula.eval_stripUnusedEx φ ψ m (fun _ => m) rfl hs).mpr hm, ?_⟩
      intro m' hm'
      exact huniq m' ((Formula.eval_stripUnusedEx φ ψ m' (fun _ => m') rfl hs).mp hm')
    exact decidePolyQF_sound k ψ h m huniq_ψ

end RayoFOA
