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
    has the form `y = rhs(x)`, `S(y) = S(rhs(x))`, `S(y) = a + S(b)`, etc.
    Soundness does not depend on how `tw` is chosen — `sat_of_not_ex_inst` is
    valid for any `Term 0`! -/
private def extractWitness : Formula 1 → Option (Term 0)
  | .eq (.var ⟨0, _⟩) rhs => rhs.subst0Gen .zero
  | .eq lhs (.var ⟨0, _⟩) => lhs.subst0Gen .zero
  | .eq (.succ (.var ⟨0, _⟩)) (.succ rhs) => rhs.subst0Gen .zero
  | .eq (.succ lhs) (.succ (.var ⟨0, _⟩)) => lhs.subst0Gen .zero
  | .eq (.succ (.var ⟨0, _⟩)) (.add a (.succ b)) => (Term.add a b).subst0Gen .zero
  | .eq (.succ (.var ⟨0, _⟩)) (.add (.succ a) b) => (Term.add a b).subst0Gen .zero
  | .eq (.add a (.succ b)) (.succ (.var ⟨0, _⟩)) => (Term.add a b).subst0Gen .zero
  | .eq (.add (.succ a) b) (.succ (.var ⟨0, _⟩)) => (Term.add a b).subst0Gen .zero
  | _ => none

/-- Decider 4a: returns `true` if `φ` is `¬(∃y. body)` and instantiating `y`
    with `0`, `1`, `2`, `x`, `S(x)`, a syntactic witness `tw`, or `(0 ∧ 1)`
    yields a QF unsatisfiable formula. -/
def decideUnivInst : Formula 0 → Bool
  | .not (.ex body) =>
    let t0 : Term 0 := .zero
    let t1 : Term 0 := .succ .zero
    let t2 : Term 0 := .succ (.succ .zero)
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
    single t0 || single t1 || single t2 || single tx || single tsx || wit || pair01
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
      rcases h with (((((h0 | h1) | h2) | hx) | hsx) | hwit) | h01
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
      · cases hi : instNotQF body (.succ (.succ .zero)) with
        | none => simp [hi] at h2
        | some ψ =>
          simp [hi] at h2
          exact decideQFUnsat_sound ψ h2 m (sat_of_not_ex_inst body (.succ (.succ .zero)) ψ hi m hsat)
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

/-! ## Decider 4b: 2-Variable Universal Instantiation (`¬∃y1. ∃y2. body`) -/

/-- Map a `Term d` into `Term 1` by instantiating index `fixIdx` with `c : Term 1`,
    index `keepIdx` with `y` (`Term.var 0`), and `Fin.last d` with `x` (`Term.var 1`).
    Purely structural on `Term d` (free `d`). -/
def Term.instToDepth1 {d : Nat} (t : Term d) (fixIdx keepIdx : Nat) (c : Term 1) : Option (Term 1) :=
  match t with
  | .zero => some .zero
  | .var i =>
    if i.val == fixIdx then some c
    else if i.val == keepIdx then some (.var 0)
    else if i.val == d then some (.var 1)
    else none
  | .succ s => (s.instToDepth1 fixIdx keepIdx c).map .succ
  | .add a b =>
    match a.instToDepth1 fixIdx keepIdx c, b.instToDepth1 fixIdx keepIdx c with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match a.instToDepth1 fixIdx keepIdx c, b.instToDepth1 fixIdx keepIdx c with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

theorem Term.eval_instToDepth1 {d : Nat} (fixIdx keepIdx : Nat) (c : Term 1)
    (t : Term d) (t' : Term 1) (env1 : Fin 2 → Nat) (env : Fin (d + 1) → Nat)
    (hfix : ∀ i : Fin (d + 1), i.val = fixIdx → env i = c.eval env1)
    (hkeep : ∀ i : Fin (d + 1), i.val ≠ fixIdx → i.val = keepIdx → env i = env1 0)
    (hfree : ∀ i : Fin (d + 1), i.val ≠ fixIdx → i.val ≠ keepIdx → i.val = d → env i = env1 1)
    (h : t.instToDepth1 fixIdx keepIdx c = some t') :
    t'.eval env1 = t.eval env := by
  induction t generalizing t' with
  | zero => simp [Term.instToDepth1] at h; subst h; rfl
  | var i =>
    simp only [Term.instToDepth1] at h
    split at h
    · rename_i h1
      simp at h1 h; subst h
      exact (hfix i h1).symm
    · rename_i h1
      have h1' : i.val ≠ fixIdx := by intro heq; simp [heq] at h1
      split at h
      · rename_i h2
        simp at h2 h; subst h
        exact (hkeep i h1' h2).symm
      · rename_i h2
        have h2' : i.val ≠ keepIdx := by intro heq; simp [heq] at h2
        split at h
        · rename_i h3
          simp at h3 h; subst h
          exact (hfree i h1' h2' h3).symm
        · simp at h
  | succ s ih =>
    simp only [Term.instToDepth1, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp [Term.eval, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.instToDepth1] at h
    cases ha : a.instToDepth1 fixIdx keepIdx c with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.instToDepth1 fixIdx keepIdx c with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.instToDepth1] at h
    cases ha : a.instToDepth1 fixIdx keepIdx c with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.instToDepth1 fixIdx keepIdx c with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]

/-- Purely structural instantiation of a QF `Formula d` into `Formula 1`. -/
def Formula.instToDepth1QF {d : Nat} (φ : Formula d) (fixIdx keepIdx : Nat) (c : Term 1) :
    Option (Formula 1) :=
  match φ with
  | .eq a b =>
    match a.instToDepth1 fixIdx keepIdx c, b.instToDepth1 fixIdx keepIdx c with
    | some a', some b' => some (.eq a' b')
    | _, _ => none
  | .not f => (f.instToDepth1QF fixIdx keepIdx c).map .not
  | .and a b =>
    match a.instToDepth1QF fixIdx keepIdx c, b.instToDepth1QF fixIdx keepIdx c with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .ex _ => none

theorem Formula.eval_instToDepth1QF {d : Nat} (fixIdx keepIdx : Nat) (c : Term 1) (φ : Formula d) :
    ∀ (ψ : Formula 1) (env1 : Fin 2 → Nat) (env : Fin (d + 1) → Nat),
      (∀ i : Fin (d + 1), i.val = fixIdx → env i = c.eval env1) →
      (∀ i : Fin (d + 1), i.val ≠ fixIdx → i.val = keepIdx → env i = env1 0) →
      (∀ i : Fin (d + 1), i.val ≠ fixIdx → i.val ≠ keepIdx → i.val = d → env i = env1 1) →
      φ.instToDepth1QF fixIdx keepIdx c = some ψ →
      (ψ.eval env1 ↔ φ.eval env) := by
  induction φ with
  | eq a b =>
    intro ψ env1 env hfix hkeep hfree h
    simp only [Formula.instToDepth1QF] at h
    cases ha : a.instToDepth1 fixIdx keepIdx c with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.instToDepth1 fixIdx keepIdx c with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Formula.eval, Term.eval_instToDepth1 fixIdx keepIdx c a a' env1 env hfix hkeep hfree ha,
              Term.eval_instToDepth1 fixIdx keepIdx c b b' env1 env hfix hkeep hfree hb]
  | not f ih =>
    intro ψ env1 env hfix hkeep hfree h
    simp only [Formula.instToDepth1QF, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp only [Formula.eval, ih f' env1 env hfix hkeep hfree hf']
  | and a b iha ihb =>
    intro ψ env1 env hfix hkeep hfree h
    simp only [Formula.instToDepth1QF] at h
    cases ha : a.instToDepth1QF fixIdx keepIdx c with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.instToDepth1QF fixIdx keepIdx c with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp only [Formula.eval, iha a' env1 env hfix hkeep hfree ha, ihb b' env1 env hfix hkeep hfree hb]
  | ex _ _ =>
    intro _ _ _ _ _ _ h; simp [Formula.instToDepth1QF] at h

private theorem sat_not_ex_of_fix_y1 (body : Formula 2) (c : Term 1) (ψ : Formula 1)
    (h : body.instToDepth1QF 1 0 c = some ψ) (m : Nat)
    (hsat : Sat (.not (.ex (.ex body))) m) : Sat (.not (.ex ψ)) m := by
  simp only [Sat, Formula.eval] at hsat ⊢
  rintro ⟨v2, hv2⟩
  let env1 : Fin 2 → Nat := extendEnv v2 (fun _ => m)
  let v1 := c.eval env1
  let env2 : Fin 3 → Nat := extendEnv v2 (extendEnv v1 (fun _ => m))
  have hbody : body.eval env2 :=
    (Formula.eval_instToDepth1QF 1 0 c body ψ env1 env2
      (fun ⟨idx, hidx⟩ h1 => by subst h1; rfl)
      (fun ⟨idx, hidx⟩ _ h0 => by subst h0; rfl)
      (fun ⟨idx, hidx⟩ _ _ h2 => by subst h2; rfl)
      h).mp hv2
  exact hsat ⟨v1, v2, hbody⟩

private theorem sat_not_ex_of_fix_y2 (body : Formula 2) (c : Term 1) (ψ : Formula 1)
    (h : body.instToDepth1QF 0 1 c = some ψ) (m : Nat)
    (hsat : Sat (.not (.ex (.ex body))) m) : Sat (.not (.ex ψ)) m := by
  simp only [Sat, Formula.eval] at hsat ⊢
  rintro ⟨v1, hv1⟩
  let env1 : Fin 2 → Nat := extendEnv v1 (fun _ => m)
  let v2 := c.eval env1
  let env2 : Fin 3 → Nat := extendEnv v2 (extendEnv v1 (fun _ => m))
  have hbody : body.eval env2 :=
    (Formula.eval_instToDepth1QF 0 1 c body ψ env1 env2
      (fun ⟨idx, hidx⟩ h0 => by subst h0; rfl)
      (fun ⟨idx, hidx⟩ _ h1 => by subst h1; rfl)
      (fun ⟨idx, hidx⟩ _ _ h2 => by subst h2; rfl)
      h).mp hv1
  exact hsat ⟨v1, v2, hbody⟩

/-- Decider 4b: for `¬(∃y1. ∃y2. body)`, instantiate `y1` or `y2` with
    `0`, `1`, `2`, or `x` (`Term.var 1`) and delegate to `decideUnivInst`. -/
def decideUnivInst2 : Formula 0 → Bool
  | .not (.ex (.ex body)) =>
    let tryY1 (c : Term 1) : Bool :=
      match body.instToDepth1QF 1 0 c with
      | some ψ => decideUnivInst (.not (.ex ψ))
      | none => false
    let tryY2 (c : Term 1) : Bool :=
      match body.instToDepth1QF 0 1 c with
      | some ψ => decideUnivInst (.not (.ex ψ))
      | none => false
    tryY1 .zero || tryY1 (.succ .zero) || tryY1 (.succ (.succ .zero)) || tryY1 (.var 1) ||
    tryY2 .zero || tryY2 (.succ .zero) || tryY2 (.succ (.succ .zero)) || tryY2 (.var 1)
  | _ => false

theorem decideUnivInst2_sound (φ : Formula 0) (h : decideUnivInst2 φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .not (.ex (.ex body)) =>
    simp only [decideUnivInst2, Bool.or_eq_true] at h
    intro m hsat
    have goY1 : ∀ c : Term 1,
        (match body.instToDepth1QF 1 0 c with
         | some ψ => decideUnivInst (.not (.ex ψ))
         | none => false) = true → False := by
      intro c hc
      cases hi : body.instToDepth1QF 1 0 c with
      | none => simp [hi] at hc
      | some ψ =>
        simp [hi] at hc
        exact decideUnivInst_sound _ hc m (sat_not_ex_of_fix_y1 body c ψ hi m hsat)
    have goY2 : ∀ c : Term 1,
        (match body.instToDepth1QF 0 1 c with
         | some ψ => decideUnivInst (.not (.ex ψ))
         | none => false) = true → False := by
      intro c hc
      cases hi : body.instToDepth1QF 0 1 c with
      | none => simp [hi] at hc
      | some ψ =>
        simp [hi] at hc
        exact decideUnivInst_sound _ hc m (sat_not_ex_of_fix_y2 body c ψ hi m hsat)
    rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · exact goY1 .zero h1
    · exact goY1 (.succ .zero) h2
    · exact goY1 (.succ (.succ .zero)) h3
    · exact goY1 (.var 1) h4
    · exact goY2 .zero h5
    · exact goY2 (.succ .zero) h6
    · exact goY2 (.succ (.succ .zero)) h7
    · exact goY2 (.var 1) h8
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _)) =>
    simp [decideUnivInst2] at h

/-! ## Decider 4c: Inner Existential Tautology (`∃y1. ¬(∃y2. y2 = t)` / `¬(y2 = t)`) -/

private def termNoVar0 {d : Nat} : Term d → Bool
  | .zero => true
  | .var i => i.val != 0
  | .succ t => termNoVar0 t
  | .add a b => termNoVar0 a && termNoVar0 b
  | .mul a b => termNoVar0 a && termNoVar0 b

private theorem term_eval_indep_var0 {d : Nat} (t : Term (d + 1)) (h : termNoVar0 t = true)
    (v1 v2 : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v1 env) = t.eval (extendEnv v2 env) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [termNoVar0] at h
    | succ j => rfl
  | succ s ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termNoVar0, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termNoVar0, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

/-- True if `t` evaluates to `0` whenever de Bruijn index `0` is `0`. -/
private def termZeroAtVar0 {d : Nat} : Term d → Bool
  | .zero => true
  | .var i => i.val == 0
  | .succ _ => false
  | .add a b => termZeroAtVar0 a && termZeroAtVar0 b
  | .mul a b => termZeroAtVar0 a || termZeroAtVar0 b

private theorem term_eval_zero_at_var0 {d : Nat} (t : Term (d + 1)) (h : termZeroAtVar0 t = true)
    (env : Fin (d + 1) → Nat) : t.eval (extendEnv 0 env) = 0 := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => rfl
    | succ j => simp [termZeroAtVar0] at h
  | succ _ => simp [termZeroAtVar0] at h
  | add a b iha ihb =>
    simp only [termZeroAtVar0, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termZeroAtVar0, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · rw [iha ha]; simp
    · rw [ihb hb]; simp

/-- True if `t` is strictly increasing in var 0 between `0` and `1`:
    `t.eval (extendEnv 0 env) < t.eval (extendEnv 1 env)`. -/
private def termStrictInVar0 {d : Nat} : Term d → Bool
  | .var i => i.val == 0
  | .succ s => termStrictInVar0 s
  | .add a b => (termStrictInVar0 a && termNoVar0 b) || (termNoVar0 a && termStrictInVar0 b) ||
                (termStrictInVar0 a && termStrictInVar0 b)
  | .mul a b =>
    match a, b with
    | .succ _, _ => termNoVar0 a && termStrictInVar0 b
    | _, .succ _ => termStrictInVar0 a && termNoVar0 b
    | _, _ => false
  | .zero => false

private theorem term_eval_strict_var0 {d : Nat} (t : Term (d + 1)) (h : termStrictInVar0 t = true)
    (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv 0 env) < t.eval (extendEnv 1 env) := by
  induction t with
  | zero => simp [termStrictInVar0] at h
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.eval, extendEnv]
    | succ j => simp [termStrictInVar0] at h
  | succ s ih =>
    simp only [termStrictInVar0] at h
    have := ih h; simp [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termStrictInVar0, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Term.eval]
    rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · have h1 := iha ha; have h2 := term_eval_indep_var0 b hb 0 1 env; omega
    · have h1 := term_eval_indep_var0 a ha 0 1 env; have h2 := ihb hb; omega
    · have h1 := iha ha; have h2 := ihb hb; omega
  | mul a b iha ihb =>
    cases a with
    | succ a' =>
      simp only [termStrictInVar0, Bool.and_eq_true] at h
      have ha := term_eval_indep_var0 (.succ a') h.1 0 1 env
      have hb := ihb h.2
      simp only [Term.eval] at ha ⊢
      rw [← ha]
      exact Nat.mul_lt_mul_of_pos_left hb (Nat.succ_pos _)
    | zero | var _ | add _ _ | mul _ _ =>
      cases b with
      | succ b' =>
        simp only [termStrictInVar0, Bool.and_eq_true] at h
        have ha := iha h.1
        have hb := term_eval_indep_var0 (.succ b') h.2 0 1 env
        simp only [Term.eval] at hb ⊢
        rw [← hb]
        exact Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos _)
      | zero | var _ | add _ _ | mul _ _ => simp [termStrictInVar0] at h

/-- True if `∃y. body` is guaranteed satisfiable for all outer environments `env`. -/
def exAlwaysSat {d : Nat} : Formula (d + 1) → Bool
  | .eq a b =>
    (a == .var ⟨0, Nat.zero_lt_succ _⟩ && termNoVar0 b) ||
    (b == .var ⟨0, Nat.zero_lt_succ _⟩ && termNoVar0 a) ||
    (termZeroAtVar0 a && termZeroAtVar0 b) ||
    match a, b with
    | .succ a', .succ b' =>
      (a' == .var ⟨0, Nat.zero_lt_succ _⟩ && termNoVar0 b') ||
      (b' == .var ⟨0, Nat.zero_lt_succ _⟩ && termNoVar0 a')
    | _, _ => false
  | .not (.eq a b) =>
    (termNoVar0 a && termStrictInVar0 b) ||
    (termStrictInVar0 a && termNoVar0 b)
  | _ => false

theorem exAlwaysSat_sound {d : Nat} (body : Formula (d + 1))
    (h : exAlwaysSat body = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, body.eval (extendEnv v env) := by
  match body with
  | .eq a b =>
    simp only [exAlwaysSat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((⟨rfl, hb⟩ | ⟨rfl, ha⟩) | ⟨ha0, hb0⟩) | hsucc
    · let v := b.eval (extendEnv 0 env)
      refine ⟨v, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      exact term_eval_indep_var0 b hb 0 v env
    · let v := a.eval (extendEnv 0 env)
      refine ⟨v, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      exact (term_eval_indep_var0 a ha 0 v env).symm
    · refine ⟨0, ?_⟩
      simp only [Formula.eval, term_eval_zero_at_var0 a ha0 env, term_eval_zero_at_var0 b hb0 env]
    · cases a with
      | succ a' =>
        cases b with
        | succ b' =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsucc
          rcases hsucc with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
          · let v := b'.eval (extendEnv 0 env)
            refine ⟨v, ?_⟩
            simp only [Formula.eval, Term.eval, extendEnv]
            exact congrArg Nat.succ (term_eval_indep_var0 b' hb 0 v env)
          · let v := a'.eval (extendEnv 0 env)
            refine ⟨v, ?_⟩
            simp only [Formula.eval, Term.eval, extendEnv]
            exact congrArg Nat.succ (term_eval_indep_var0 a' ha 0 v env).symm
        | zero | var _ | add _ _ | mul _ _ => simp at hsucc
      | zero | var _ | add _ _ | mul _ _ => simp at hsucc
  | .not (.eq a b) =>
    simp only [exAlwaysSat, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hlt := term_eval_strict_var0 b hb env
      have haeq := term_eval_indep_var0 a ha 0 1 env
      by_cases h0 : a.eval (extendEnv 0 env) = b.eval (extendEnv 0 env)
      · exact ⟨1, by simp only [Formula.eval]; omega⟩
      · exact ⟨0, by simp only [Formula.eval]; exact h0⟩
    · have hlt := term_eval_strict_var0 a ha env
      have hbeq := term_eval_indep_var0 b hb 0 1 env
      by_cases h0 : a.eval (extendEnv 0 env) = b.eval (extendEnv 0 env)
      · exact ⟨1, by simp only [Formula.eval]; omega⟩
      · exact ⟨0, by simp only [Formula.eval]; exact h0⟩
  | .not (.not _) | .not (.and _ _) | .not (.ex _) | .and _ _ | .ex _ =>
    simp [exAlwaysSat] at h

/-- Decider 4c: proves `∃y1. ¬(∃y2. body)` (or `¬(∃y1. body)`) unsatisfiable
    when the inner `∃` is trivially always satisfiable. -/
def decideInnerExTaut : Formula 0 → Bool
  | .ex (.not (.ex body)) => exAlwaysSat body
  | .not (.ex body) => exAlwaysSat body
  | _ => false

theorem decideInnerExTaut_sound (φ : Formula 0) (h : decideInnerExTaut φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.not (.ex body)) =>
    intro m ⟨v1, hv1⟩
    exact hv1 (exAlwaysSat_sound body h (extendEnv v1 (fun _ => m)))
  | .not (.ex body) =>
    intro m hm
    exact hm (exAlwaysSat_sound body h (fun _ => m))
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _)) =>
    simp [decideInnerExTaut] at h

/-- Decider 4d: if `φ = ¬(∃y1. ¬(∃y2. body))` and `exAlwaysSat body = true`,
    then `Sat φ m` holds for ALL `m` (multiple solutions, hence no unique solution). -/
def decideNotExNotExTaut : Formula 0 → Bool
  | .not (.ex (.not (.ex body))) => exAlwaysSat body
  | _ => false

theorem decideNotExNotExTaut_sound (φ : Formula 0) (h : decideNotExNotExTaut φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  match φ with
  | .not (.ex (.not (.ex body))) =>
    intro m ⟨_, huniq⟩
    have hsat : ∀ k : Nat, Sat (.not (.ex (.not (.ex body)))) k := fun k => by
      rintro ⟨v1, hv1⟩
      exact hv1 (exAlwaysSat_sound body h (extendEnv v1 (fun _ => k)))
    have e0 := huniq 0 (hsat 0)
    have e1 := huniq 1 (hsat 1)
    omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _))) =>
    simp [decideNotExNotExTaut] at h

end RayoFOA
