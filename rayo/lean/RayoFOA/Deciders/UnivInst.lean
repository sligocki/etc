import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF

/-!
# Decider 4: Universal Instantiation (`UnivInst`)

For formulas of the form `¬(∃y. body(x, y))` (i.e. `∀y. ¬body(x, y)`), every
solution `x` must satisfy `¬body(x, t(x))` for every term `t : Term 0`.
Instantiating `y` with `0`, `1`, `x`, `S(x)`, or `(0 ∧ 1)` (using purely
structural recursion on free index `{d : Nat}`) proves unsatisfiability.
-/

namespace RayoFOA

/-- Substitute `repl : Term 0` for de Bruijn index `0` in `t : Term d`,
    mapping `Fin.last d` to `x` (`Term.var 0`) and returning `none` if any
    intermediate variable `0 < i < d` occurs. Purely structural on `t`. -/
def Term.subst0Gen {d : Nat} (t : Term d) (repl : Term 0) : Option (Term 0) :=
  match t with
  | .zero   => some .zero
  | .var i  =>
    if i.val == 0 then some repl
    else if i.val == d then some (.var 0)
    else none
  | .succ s  => (s.subst0Gen repl).map .succ
  | .add a b =>
    match a.subst0Gen repl, b.subst0Gen repl with
    | some a', some b' => some (.add a' b')
    | _, _             => none
  | .mul a b =>
    match a.subst0Gen repl, b.subst0Gen repl with
    | some a', some b' => some (.mul a' b')
    | _, _             => none

theorem Term.eval_subst0Gen {d : Nat} (t : Term d) (repl : Term 0) (t' : Term 0)
    (env0 : Fin 1 → Nat) (env : Fin (d + 1) → Nat)
    (h0 : env ⟨0, Nat.zero_lt_succ d⟩ = repl.eval env0)
    (hd : env ⟨d, Nat.lt_succ_self d⟩ = env0 0)
    (h : t.subst0Gen repl = some t') :
    t'.eval env0 = t.eval env := by
  induction t generalizing t' with
  | zero =>
    simp [Term.subst0Gen] at h; subst h; rfl
  | var i =>
    simp only [Term.subst0Gen] at h
    split at h
    · rename_i hi0
      simp at hi0 h; subst h; subst hi0
      exact h0.symm
    · split at h
      · rename_i hid
        simp at hid h; subst h
        have hfin : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
        rw [hfin]; exact hd.symm
      · simp at h
  | succ s ih =>
    simp only [Term.subst0Gen, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp [Term.eval, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.subst0Gen] at h
    cases ha : a.subst0Gen repl with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.subst0Gen repl with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.subst0Gen] at h
    cases ha : a.subst0Gen repl with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.subst0Gen repl with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]

/-- Purely structural substitution of `repl : Term 0` for index `0` in a QF formula. -/
def Formula.subst0QF {d : Nat} (φ : Formula d) (repl : Term 0) : Option (Formula 0) :=
  match φ with
  | .eq a b =>
    match a.subst0Gen repl, b.subst0Gen repl with
    | some a', some b' => some (.eq a' b')
    | _, _             => none
  | .not f   => (f.subst0QF repl).map .not
  | .and a b =>
    match a.subst0QF repl, b.subst0QF repl with
    | some a', some b' => some (.and a' b')
    | _, _             => none
  | .ex _    => none

theorem Formula.eval_subst0QF {d : Nat} (φ : Formula d) (repl : Term 0) :
    ∀ (ψ : Formula 0) (env0 : Fin 1 → Nat) (env : Fin (d + 1) → Nat),
      env ⟨0, Nat.zero_lt_succ d⟩ = repl.eval env0 →
      env ⟨d, Nat.lt_succ_self d⟩ = env0 0 →
      φ.subst0QF repl = some ψ →
      (ψ.eval env0 ↔ φ.eval env) := by
  induction φ with
  | eq a b =>
    intro ψ env0 env h0 hd h
    simp only [Formula.subst0QF] at h
    cases ha : a.subst0Gen repl with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.subst0Gen repl with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Formula.eval, Term.eval_subst0Gen a repl a' env0 env h0 hd ha,
              Term.eval_subst0Gen b repl b' env0 env h0 hd hb]
  | not f ih =>
    intro ψ env0 env h0 hd h
    simp only [Formula.subst0QF, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp only [Formula.eval, ih f' env0 env h0 hd hf']
  | and a b iha ihb =>
    intro ψ env0 env h0 hd h
    simp only [Formula.subst0QF] at h
    cases ha : a.subst0QF repl with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.subst0QF repl with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp only [Formula.eval, iha a' env0 env h0 hd ha, ihb b' env0 env h0 hd hb]
  | ex _ _ =>
    intro _ _ _ _ _ h; simp [Formula.subst0QF] at h

private def instNotQF (body : Formula 1) (t : Term 0) : Option (Formula 0) :=
  (body.subst0QF t).map .not

private theorem sat_of_not_ex_inst (body : Formula 1) (t : Term 0) (ψ : Formula 0)
    (h_inst : instNotQF body t = some ψ) (m : Nat)
    (h_sat : Sat (.not (.ex body)) m) : Sat ψ m := by
  simp only [instNotQF, Option.map_eq_some_iff] at h_inst
  obtain ⟨b', hb', rfl⟩ := h_inst
  simp only [Sat, Formula.eval] at h_sat ⊢
  intro hb'_sat
  have hbody : body.eval (extendEnv (t.eval (fun _ => m)) (fun _ => m)) :=
    (Formula.eval_subst0QF body t b' (fun _ => m) (extendEnv (t.eval (fun _ => m)) (fun _ => m))
      rfl rfl hb').mp hb'_sat
  exact h_sat ⟨t.eval (fun _ => m), hbody⟩

/-- Extract a candidate witness `t : Term 0` from `body : Formula 1` when `body`
    has the form `y = rhs(x)` or `lhs(x) = y`. Soundness does not depend on how
    `tw` is chosen — `sat_of_not_ex_inst` is valid for any `Term 0`! -/
private def extractWitness : Formula 1 → Option (Term 0)
  | .eq (.var ⟨0, _⟩) rhs => rhs.subst0Gen .zero
  | .eq lhs (.var ⟨0, _⟩) => lhs.subst0Gen .zero
  | _ => none

/-- Decider 4: returns `true` if `φ` is `¬(∃y. body)` and instantiating `y`
    with `0`, `1`, `x`, `S(x)`, a syntactic witness `tw`, or `(0 ∧ 1)` yields a
    QF unsatisfiable formula. -/
def decideUnivInst : Formula 0 → Bool
  | .not (.ex body) =>
    let t0 : Term 0 := .zero
    let t1 : Term 0 := .succ .zero
    let tx : Term 0 := .var 0
    let tsx : Term 0 := .succ (.var 0)
    let single (t : Term 0) : Bool :=
      match instNotQF body t with
      | some ψ => decideQFUnsat ψ
      | none   => false
    let wit : Bool :=
      match extractWitness body with
      | some tw => single tw
      | none    => false
    let pair01 : Bool :=
      match instNotQF body t0, instNotQF body t1 with
      | some ψ0, some ψ1 => decideQFUnsat (.and ψ0 ψ1)
      | _, _             => false
    single t0 || single t1 || single tx || single tsx || wit || pair01
  | _ => false

theorem decideUnivInst_sound (φ : Formula 0) (h : decideUnivInst φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  cases φ with
  | eq _ _ => simp [decideUnivInst] at h
  | and _ _ => simp [decideUnivInst] at h
  | ex _ => simp [decideUnivInst] at h
  | not inner =>
    cases inner with
    | eq _ _ => simp [decideUnivInst] at h
    | not _ => simp [decideUnivInst] at h
    | and _ _ => simp [decideUnivInst] at h
    | ex body =>
      simp only [decideUnivInst, Bool.or_eq_true] at h
      intro m hsat
      rcases h with ((((h0 | h1) | hx) | hsx) | hwit) | h01
      · cases hi : instNotQF body .zero with
        | none => simp [hi] at h0
        | some ψ =>
          simp [hi] at h0
          exact decideQFUnsat_sound ψ h0 m (sat_of_not_ex_inst body .zero ψ hi m hsat)
      · cases hi : instNotQF body (.succ .zero) with
        | none => simp [hi] at h1
        | some ψ =>
          simp [hi] at h1
          exact decideQFUnsat_sound ψ h1 m (sat_of_not_ex_inst body (.succ .zero) ψ hi m hsat)
      · cases hi : instNotQF body (.var 0) with
        | none => simp [hi] at hx
        | some ψ =>
          simp [hi] at hx
          exact decideQFUnsat_sound ψ hx m (sat_of_not_ex_inst body (.var 0) ψ hi m hsat)
      · cases hi : instNotQF body (.succ (.var 0)) with
        | none => simp [hi] at hsx
        | some ψ =>
          simp [hi] at hsx
          exact decideQFUnsat_sound ψ hsx m (sat_of_not_ex_inst body (.succ (.var 0)) ψ hi m hsat)
      · cases hw : extractWitness body with
        | none => simp [hw] at hwit
        | some tw =>
          simp [hw] at hwit
          cases hi : instNotQF body tw with
          | none => simp [hi] at hwit
          | some ψ =>
            simp [hi] at hwit
            exact decideQFUnsat_sound ψ hwit m (sat_of_not_ex_inst body tw ψ hi m hsat)
      · cases hi0 : instNotQF body .zero with
        | none => simp [hi0] at h01
        | some ψ0 =>
          cases hi1 : instNotQF body (.succ .zero) with
          | none => simp [hi0, hi1] at h01
          | some ψ1 =>
            simp [hi0, hi1] at h01
            have s0 := sat_of_not_ex_inst body .zero ψ0 hi0 m hsat
            have s1 := sat_of_not_ex_inst body (.succ .zero) ψ1 hi1 m hsat
            exact decideQFUnsat_sound (.and ψ0 ψ1) h01 m ⟨s0, s1⟩

end RayoFOA
