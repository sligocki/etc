import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.Verdict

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

/-- Recursively peel matching `succ` constructors and extract a candidate witness
    for `var 0` from `a = b`. -/
private def peelSuccWitness : Term 1 → Term 1 → Option (Term 0)
  | .var ⟨0, _⟩, rhs => rhs.subst0Gen .zero
  | lhs, .var ⟨0, _⟩ => lhs.subst0Gen .zero
  | .succ a, .succ b => peelSuccWitness a b
  | _, _ => none

private def extractWitness : Formula 1 → Option (Term 0)
  | .eq a b => peelSuccWitness a b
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

private theorem term_eval_mono_var0 {d : Nat} (t : Term (d + 1)) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv 0 env) ≤ t.eval (extendEnv 1 env) := by
  induction t with
  | zero => exact Nat.le_refl 0
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.eval, extendEnv]
    | succ j => exact Nat.le_refl _
  | succ s ih => simp only [Term.eval]; omega
  | add a b iha ihb => simp only [Term.eval]; omega
  | mul a b iha ihb => simp only [Term.eval]; exact Nat.mul_le_mul iha ihb

private def termPosAt1 {d : Nat} : Term d → Bool
  | .zero => false
  | .var i => i.val == 0
  | .succ _ => true
  | .add a b => termPosAt1 a || termPosAt1 b
  | .mul a b => termPosAt1 a && termPosAt1 b

private theorem term_eval_pos_at1 {d : Nat} (t : Term (d + 1)) (h : termPosAt1 t = true)
    (env : Fin (d + 1) → Nat) : 0 < t.eval (extendEnv 1 env) := by
  induction t with
  | zero => simp [termPosAt1] at h
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.eval, extendEnv]
    | succ j => simp [termPosAt1] at h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [termPosAt1, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termPosAt1, Bool.and_eq_true] at h
    simp only [Term.eval]
    exact Nat.mul_pos (iha h.1) (ihb h.2)

/-- True if `t` is strictly increasing in var 0 between `0` and `1`:
    `t.eval (extendEnv 0 env) < t.eval (extendEnv 1 env)`. -/
private def termStrictInVar0 {d : Nat} : Term d → Bool
  | .var i => i.val == 0
  | .succ s => termStrictInVar0 s
  | .add a b => termStrictInVar0 a || termStrictInVar0 b
  | .mul a b => (termStrictInVar0 a && termPosAt1 b) || (termPosAt1 a && termStrictInVar0 b)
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
    simp only [termStrictInVar0, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have h1 := iha ha; have h2 := term_eval_mono_var0 b env; omega
    · have h1 := term_eval_mono_var0 a env; have h2 := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termStrictInVar0, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 := iha ha
      have h2 := term_eval_mono_var0 b env
      have h3 := term_eval_pos_at1 b hb env
      have hle : a.eval (extendEnv 0 env) * b.eval (extendEnv 0 env) ≤
                 a.eval (extendEnv 0 env) * b.eval (extendEnv 1 env) := Nat.mul_le_mul_left _ h2
      have hlt : a.eval (extendEnv 0 env) * b.eval (extendEnv 1 env) <
                 a.eval (extendEnv 1 env) * b.eval (extendEnv 1 env) := Nat.mul_lt_mul_of_pos_right h1 h3
      omega
    · have h1 := ihb hb
      have h2 := term_eval_mono_var0 a env
      have h3 := term_eval_pos_at1 a ha env
      have hle : a.eval (extendEnv 0 env) * b.eval (extendEnv 0 env) ≤
                 a.eval (extendEnv 1 env) * b.eval (extendEnv 0 env) := Nat.mul_le_mul_right _ h2
      have hlt : a.eval (extendEnv 1 env) * b.eval (extendEnv 0 env) <
                 a.eval (extendEnv 1 env) * b.eval (extendEnv 1 env) := Nat.mul_lt_mul_of_pos_left h1 h3
      omega

/-- True if `t` is always `≥ 1`. -/
private def termPos {d : Nat} : Term d → Bool
  | .succ _ => true
  | .add a b => termPos a || termPos b
  | .mul a b => termPos a && termPos b
  | _ => false

private theorem term_eval_pos {d : Nat} (t : Term d) (h : termPos t = true)
    (env : Fin (d + 1) → Nat) : 0 < t.eval env := by
  induction t with
  | zero | var _ => simp [termPos] at h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [termPos, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termPos, Bool.and_eq_true] at h
    simp only [Term.eval]
    exact Nat.mul_pos (iha h.1) (ihb h.2)

/-- True if for all `env`, either `t(0) = 0` or `t(0) < t(1)` (with respect to `var 0`). -/
private def termZeroOrStrict {d : Nat} : Term (d + 1) → Bool
  | .mul a b => termZeroOrStrict a || termZeroOrStrict b
  | t => termStrictInVar0 t

private theorem term_eval_zero_or_strict {d : Nat} (t : Term (d + 1)) (h : termZeroOrStrict t = true)
    (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv 0 env) = 0 ∨ t.eval (extendEnv 0 env) < t.eval (extendEnv 1 env) := by
  induction t with
  | mul a b iha ihb =>
    simp only [termZeroOrStrict, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · rcases iha ha with ha0 | halt
      · left; rw [ha0]; simp
      · by_cases hb0 : b.eval (extendEnv 0 env) = 0
        · left; rw [hb0]; simp
        · right
          have hbm := term_eval_mono_var0 b env
          have hle : a.eval (extendEnv 0 env) * b.eval (extendEnv 0 env) ≤
                     a.eval (extendEnv 0 env) * b.eval (extendEnv 1 env) := Nat.mul_le_mul_left _ hbm
          have hlt : a.eval (extendEnv 0 env) * b.eval (extendEnv 1 env) <
                     a.eval (extendEnv 1 env) * b.eval (extendEnv 1 env) :=
            Nat.mul_lt_mul_of_pos_right halt (by omega)
          omega
    · rcases ihb hb with hb0 | hblt
      · left; rw [hb0]; simp
      · by_cases ha0 : a.eval (extendEnv 0 env) = 0
        · left; rw [ha0]; simp
        · right
          have ham := term_eval_mono_var0 a env
          have hle : a.eval (extendEnv 0 env) * b.eval (extendEnv 0 env) ≤
                     a.eval (extendEnv 1 env) * b.eval (extendEnv 0 env) := Nat.mul_le_mul_right _ ham
          have hlt : a.eval (extendEnv 1 env) * b.eval (extendEnv 0 env) <
                     a.eval (extendEnv 1 env) * b.eval (extendEnv 1 env) :=
            Nat.mul_lt_mul_of_pos_left hblt (by omega)
          omega
  | zero | var _ | succ _ | add _ _ =>
    exact Or.inr (term_eval_strict_var0 _ h env)

/-- Non-recursive helper: true if `∃y. a ≠ b` is always satisfiable. -/
private def exAlwaysSatNeq {d : Nat} (a b : Term (d + 1)) : Bool :=
  (termNoVar0 a && termStrictInVar0 b) ||
  (termStrictInVar0 a && termNoVar0 b) ||
  (termNoVar0 a && termPos a && termZeroOrStrict b) ||
  (termNoVar0 b && termPos b && termZeroOrStrict a)

private theorem exAlwaysSatNeq_sound {d : Nat} (a b : Term (d + 1))
    (h : exAlwaysSatNeq a b = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, a.eval (extendEnv v env) ≠ b.eval (extendEnv v env) := by
  simp only [exAlwaysSatNeq, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨⟨ha, hapos⟩, hb⟩) | ⟨⟨hb, hbpos⟩, ha⟩
  · have hlt := term_eval_strict_var0 b hb env
    have haeq := term_eval_indep_var0 a ha 0 1 env
    by_cases h0 : a.eval (extendEnv 0 env) = b.eval (extendEnv 0 env)
    · exact ⟨1, by omega⟩
    · exact ⟨0, h0⟩
  · have hlt := term_eval_strict_var0 a ha env
    have hbeq := term_eval_indep_var0 b hb 0 1 env
    by_cases h0 : a.eval (extendEnv 0 env) = b.eval (extendEnv 0 env)
    · exact ⟨1, by omega⟩
    · exact ⟨0, h0⟩
  · have hap := term_eval_pos a hapos (extendEnv 0 env)
    have haeq := term_eval_indep_var0 a ha 0 1 env
    rcases term_eval_zero_or_strict b hb env with hb0 | hlt
    · exact ⟨0, by omega⟩
    · by_cases h0 : a.eval (extendEnv 0 env) = b.eval (extendEnv 0 env)
      · exact ⟨1, by omega⟩
      · exact ⟨0, h0⟩
  · have hbp := term_eval_pos b hbpos (extendEnv 0 env)
    have hbeq := term_eval_indep_var0 b hb 0 1 env
    rcases term_eval_zero_or_strict a ha env with ha0 | hlt
    · exact ⟨0, by omega⟩
    · by_cases h0 : a.eval (extendEnv 0 env) = b.eval (extendEnv 0 env)
      · exact ⟨1, by omega⟩
      · exact ⟨0, h0⟩

/-- Non-recursive helper: true if `∃y. a = b` is always satisfiable. -/
private def exAlwaysSatEq {d : Nat} (a b : Term (d + 1)) : Bool :=
  (a == .var ⟨0, Nat.zero_lt_succ _⟩ && termNoVar0 b) ||
  (b == .var ⟨0, Nat.zero_lt_succ _⟩ && termNoVar0 a) ||
  (termZeroAtVar0 a && termZeroAtVar0 b) ||
  (a == .succ (.var ⟨0, Nat.zero_lt_succ _⟩) && termNoVar0 b && termPos b) ||
  (b == .succ (.var ⟨0, Nat.zero_lt_succ _⟩) && termNoVar0 a && termPos a)

private theorem exAlwaysSatEq_sound {d : Nat} (a b : Term (d + 1))
    (h : exAlwaysSatEq a b = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, a.eval (extendEnv v env) = b.eval (extendEnv v env) := by
  simp only [exAlwaysSatEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((⟨rfl, hb⟩ | ⟨rfl, ha⟩) | ⟨ha0, hb0⟩) | ⟨⟨rfl, hb⟩, hbpos⟩) | ⟨⟨rfl, ha⟩, hapos⟩
  · let v := b.eval (extendEnv 0 env)
    refine ⟨v, ?_⟩
    simp only [Term.eval, extendEnv]
    exact term_eval_indep_var0 b hb 0 v env
  · let v := a.eval (extendEnv 0 env)
    refine ⟨v, ?_⟩
    simp only [Term.eval, extendEnv]
    exact (term_eval_indep_var0 a ha 0 v env).symm
  · refine ⟨0, ?_⟩
    simp only [term_eval_zero_at_var0 a ha0 env, term_eval_zero_at_var0 b hb0 env]
  · let v := b.eval (extendEnv 0 env) - 1
    have hpos := term_eval_pos b hbpos (extendEnv 0 env)
    refine ⟨v, ?_⟩
    simp only [Term.eval, extendEnv]
    rw [term_eval_indep_var0 b hb v 0 env]
    omega
  · let v := a.eval (extendEnv 0 env) - 1
    have hpos := term_eval_pos a hapos (extendEnv 0 env)
    refine ⟨v, ?_⟩
    simp only [Term.eval, extendEnv]
    rw [term_eval_indep_var0 a ha v 0 env]
    omega

/-- Non-recursive helper: true if `t : Term (d + 2)` does not mention `var 1`. -/
private def termNoVar1 {d : Nat} : Term (d + 2) → Bool
  | .zero => true
  | .var i => i.val != 1
  | .succ t => termNoVar1 t
  | .add a b => termNoVar1 a && termNoVar1 b
  | .mul a b => termNoVar1 a && termNoVar1 b

private theorem term_eval_indep_var1 {d : Nat} (t : Term (d + 2)) (h : termNoVar1 t = true)
    (v2 u1 u2 : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v2 (extendEnv u1 env)) = t.eval (extendEnv v2 (extendEnv u2 env)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => simp [termNoVar1] at h
    | n + 2, _ => rfl
  | succ s ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termNoVar1, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termNoVar1, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

/-- True if `∃y. body` is guaranteed satisfiable for all outer environments `env`. -/
def exAlwaysSat {d : Nat} : Formula (d + 1) → Bool
  | .eq a b => exAlwaysSatEq a b
  | .not (.eq a b) => exAlwaysSatNeq a b
  | .not (.and (.eq a b) (.eq c e)) => exAlwaysSatNeq a b || exAlwaysSatNeq c e
  | .not (.and (.eq a b) _) => exAlwaysSatNeq a b
  | .not (.and _ (.eq c e)) => exAlwaysSatNeq c e
  | .ex (.eq a b) =>
    exAlwaysSatEq a b ||
    (a == .var ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ && termNoVar1 b) ||
    (b == .var ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ && termNoVar1 a)
  | .ex (.not (.eq a b)) => exAlwaysSatNeq a b
  | _ => false

theorem exAlwaysSat_sound {d : Nat} (body : Formula (d + 1))
    (h : exAlwaysSat body = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, body.eval (extendEnv v env) := by
  match body with
  | .eq a b => exact exAlwaysSatEq_sound a b h env
  | .not (.eq a b) => exact exAlwaysSatNeq_sound a b h env
  | .not (.and (.eq a b) (.eq c e)) =>
    simp only [exAlwaysSat, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨v, hv⟩ := exAlwaysSatNeq_sound a b h1 env
      exact ⟨v, fun ⟨ha', _⟩ => hv ha'⟩
    · obtain ⟨v, hv⟩ := exAlwaysSatNeq_sound c e h2 env
      exact ⟨v, fun ⟨_, hb'⟩ => hv hb'⟩
  | .not (.and (.eq a b) (.not _)) | .not (.and (.eq a b) (.and _ _)) | .not (.and (.eq a b) (.ex _)) =>
    obtain ⟨v, hv⟩ := exAlwaysSatNeq_sound a b h env
    exact ⟨v, fun ⟨ha', _⟩ => hv ha'⟩
  | .not (.and (.not _) (.eq c e)) | .not (.and (.and _ _) (.eq c e)) | .not (.and (.ex _) (.eq c e)) =>
    obtain ⟨v, hv⟩ := exAlwaysSatNeq_sound c e h env
    exact ⟨v, fun ⟨_, hb'⟩ => hv hb'⟩
  | .ex (.eq a b) =>
    simp only [exAlwaysSat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h1 | ⟨rfl, hb⟩) | ⟨rfl, ha⟩
    · obtain ⟨v2, hv2⟩ := exAlwaysSatEq_sound a b h1 (extendEnv 0 env)
      exact ⟨0, v2, hv2⟩
    · let v1 := b.eval (extendEnv 0 (extendEnv 0 env))
      refine ⟨v1, 0, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      exact term_eval_indep_var1 b hb 0 0 v1 env
    · let v1 := a.eval (extendEnv 0 (extendEnv 0 env))
      refine ⟨v1, 0, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      exact (term_eval_indep_var1 a ha 0 0 v1 env).symm
  | .ex (.not (.eq a b)) =>
    obtain ⟨v2, hv2⟩ := exAlwaysSatNeq_sound a b h (extendEnv 0 env)
    exact ⟨0, v2, hv2⟩
  | .not (.not _) | .not (.ex _) | .and _ _
  | .not (.and (.not _) (.not _)) | .not (.and (.not _) (.and _ _)) | .not (.and (.not _) (.ex _))
  | .not (.and (.and _ _) (.not _)) | .not (.and (.and _ _) (.and _ _)) | .not (.and (.and _ _) (.ex _))
  | .not (.and (.ex _) (.not _)) | .not (.and (.ex _) (.and _ _)) | .not (.and (.ex _) (.ex _))
  | .ex (.and _ _) | .ex (.ex _) | .ex (.not (.not _)) | .ex (.not (.and _ _)) | .ex (.not (.ex _)) =>
    simp [exAlwaysSat] at h

/-- Decider 4c: proves `∃y1. ¬(∃y2. body)`, `∃y1. ∃y2. ¬(∃y3. body)`, or `¬(∃y1. body)`
    unsatisfiable when the inner `∃` is trivially always satisfiable. -/
def decideInnerExTaut : Formula 0 → Bool
  | .ex (.not (.ex body)) => exAlwaysSat body
  | .ex (.ex (.not (.ex body))) => exAlwaysSat body
  | .not (.ex body) => exAlwaysSat body
  | _ => false

theorem decideInnerExTaut_sound (φ : Formula 0) (h : decideInnerExTaut φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.not (.ex body)) =>
    intro m ⟨v1, hv1⟩
    exact hv1 (exAlwaysSat_sound body h (extendEnv v1 (fun _ => m)))
  | .ex (.ex (.not (.ex body))) =>
    intro m ⟨v1, v2, hv2⟩
    exact hv2 (exAlwaysSat_sound body h (extendEnv v2 (extendEnv v1 (fun _ => m))))
  | .not (.ex body) =>
    intro m hm
    exact hm (exAlwaysSat_sound body h (fun _ => m))
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _))) =>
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

/-! ## Decider 4e: 3-Variable Universal Instantiation (`¬∃y1. ∃y2. ∃y3. body`) -/

/-- Map `Term d` to `Term 1` by fixing `fix1 ↦ c1`, `fix2 ↦ c2`, `keep ↦ y` (`var 0`),
    and `Fin.last d ↦ x` (`var 1`). Purely structural on free `d`. -/
def Term.inst3To1 {d : Nat} (t : Term d) (fix1 fix2 keep : Nat) (c1 c2 : Term 1) : Option (Term 1) :=
  match t with
  | .zero => some .zero
  | .var i =>
    if i.val == fix1 then some c1
    else if i.val == fix2 then some c2
    else if i.val == keep then some (.var 0)
    else if i.val == d then some (.var 1)
    else none
  | .succ s => (s.inst3To1 fix1 fix2 keep c1 c2).map .succ
  | .add a b =>
    match a.inst3To1 fix1 fix2 keep c1 c2, b.inst3To1 fix1 fix2 keep c1 c2 with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match a.inst3To1 fix1 fix2 keep c1 c2, b.inst3To1 fix1 fix2 keep c1 c2 with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

theorem Term.eval_inst3To1 {d : Nat} (fix1 fix2 keep : Nat) (c1 c2 : Term 1)
    (t : Term d) (t' : Term 1) (env1 : Fin 2 → Nat) (env : Fin (d + 1) → Nat)
    (hf1 : ∀ i : Fin (d + 1), i.val = fix1 → env i = c1.eval env1)
    (hf2 : ∀ i : Fin (d + 1), i.val ≠ fix1 → i.val = fix2 → env i = c2.eval env1)
    (hk : ∀ i : Fin (d + 1), i.val ≠ fix1 → i.val ≠ fix2 → i.val = keep → env i = env1 0)
    (hfr : ∀ i : Fin (d + 1), i.val ≠ fix1 → i.val ≠ fix2 → i.val ≠ keep → i.val = d → env i = env1 1)
    (h : t.inst3To1 fix1 fix2 keep c1 c2 = some t') :
    t'.eval env1 = t.eval env := by
  induction t generalizing t' with
  | zero => simp [Term.inst3To1] at h; subst h; rfl
  | var i =>
    simp only [Term.inst3To1] at h
    split at h
    · rename_i h1; simp at h1 h; subst h; exact (hf1 i h1).symm
    · rename_i h1
      have h1' : i.val ≠ fix1 := by intro heq; simp [heq] at h1
      split at h
      · rename_i h2; simp at h2 h; subst h; exact (hf2 i h1' h2).symm
      · rename_i h2
        have h2' : i.val ≠ fix2 := by intro heq; simp [heq] at h2
        split at h
        · rename_i h3; simp at h3 h; subst h; exact (hk i h1' h2' h3).symm
        · rename_i h3
          have h3' : i.val ≠ keep := by intro heq; simp [heq] at h3
          split at h
          · rename_i h4; simp at h4 h; subst h; exact (hfr i h1' h2' h3' h4).symm
          · simp at h
  | succ s ih =>
    simp only [Term.inst3To1, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h; simp [Term.eval, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.inst3To1] at h
    cases ha : a.inst3To1 fix1 fix2 keep c1 c2 with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.inst3To1 fix1 fix2 keep c1 c2 with
      | none => simp [ha, hb] at h
      | some b' => simp [ha, hb] at h; subst h; simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.inst3To1] at h
    cases ha : a.inst3To1 fix1 fix2 keep c1 c2 with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.inst3To1 fix1 fix2 keep c1 c2 with
      | none => simp [ha, hb] at h
      | some b' => simp [ha, hb] at h; subst h; simp [Term.eval, iha a' ha, ihb b' hb]

def Formula.inst3To1QF {d : Nat} (φ : Formula d) (fix1 fix2 keep : Nat) (c1 c2 : Term 1) :
    Option (Formula 1) :=
  match φ with
  | .eq a b =>
    match a.inst3To1 fix1 fix2 keep c1 c2, b.inst3To1 fix1 fix2 keep c1 c2 with
    | some a', some b' => some (.eq a' b')
    | _, _ => none
  | .not f => (f.inst3To1QF fix1 fix2 keep c1 c2).map .not
  | .and a b =>
    match a.inst3To1QF fix1 fix2 keep c1 c2, b.inst3To1QF fix1 fix2 keep c1 c2 with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .ex _ => none

theorem Formula.eval_inst3To1QF {d : Nat} (fix1 fix2 keep : Nat) (c1 c2 : Term 1) (φ : Formula d) :
    ∀ (ψ : Formula 1) (env1 : Fin 2 → Nat) (env : Fin (d + 1) → Nat),
      (∀ i : Fin (d + 1), i.val = fix1 → env i = c1.eval env1) →
      (∀ i : Fin (d + 1), i.val ≠ fix1 → i.val = fix2 → env i = c2.eval env1) →
      (∀ i : Fin (d + 1), i.val ≠ fix1 → i.val ≠ fix2 → i.val = keep → env i = env1 0) →
      (∀ i : Fin (d + 1), i.val ≠ fix1 → i.val ≠ fix2 → i.val ≠ keep → i.val = d → env i = env1 1) →
      φ.inst3To1QF fix1 fix2 keep c1 c2 = some ψ →
      (ψ.eval env1 ↔ φ.eval env) := by
  induction φ with
  | eq a b =>
    intro ψ env1 env hf1 hf2 hk hfr h
    simp only [Formula.inst3To1QF] at h
    cases ha : a.inst3To1 fix1 fix2 keep c1 c2 with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.inst3To1 fix1 fix2 keep c1 c2 with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Formula.eval, Term.eval_inst3To1 fix1 fix2 keep c1 c2 a a' env1 env hf1 hf2 hk hfr ha,
              Term.eval_inst3To1 fix1 fix2 keep c1 c2 b b' env1 env hf1 hf2 hk hfr hb]
  | not f ih =>
    intro ψ env1 env hf1 hf2 hk hfr h
    simp only [Formula.inst3To1QF, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h; simp only [Formula.eval, ih f' env1 env hf1 hf2 hk hfr hf']
  | and a b iha ihb =>
    intro ψ env1 env hf1 hf2 hk hfr h
    simp only [Formula.inst3To1QF] at h
    cases ha : a.inst3To1QF fix1 fix2 keep c1 c2 with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.inst3To1QF fix1 fix2 keep c1 c2 with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp only [Formula.eval, iha a' env1 env hf1 hf2 hk hfr ha, ihb b' env1 env hf1 hf2 hk hfr hb]
  | ex _ _ => intro _ _ _ _ _ _ _ h; simp [Formula.inst3To1QF] at h

/-- Decider 4e: for `¬(∃y1. ∃y2. ∃y3. body)`, fix two variables to `0` or `1`
    and delegate to `decideUnivInst`. -/
def decideUnivInst3 : Formula 0 → Bool
  | .not (.ex (.ex (.ex body))) =>
    let check (f1 f2 k : Nat) (c1 c2 : Term 1) : Bool :=
      match body.inst3To1QF f1 f2 k c1 c2 with
      | some ψ => decideUnivInst (.not (.ex ψ))
      | none => false
    check 2 1 0 .zero .zero || check 2 0 1 .zero .zero || check 1 0 2 .zero .zero ||
    check 2 1 0 (.succ .zero) (.succ .zero) || check 1 0 2 (.succ .zero) (.succ .zero)
  | _ => false

theorem decideUnivInst3_sound (φ : Formula 0) (h : decideUnivInst3 φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .not (.ex (.ex (.ex body))) =>
    simp only [decideUnivInst3, Bool.or_eq_true] at h
    intro m hsat
    have go210 : ∀ c1 c2 : Term 1,
        (match body.inst3To1QF 2 1 0 c1 c2 with
         | some ψ => decideUnivInst (.not (.ex ψ)) | none => false) = true → False := by
      intro c1 c2 hc
      cases hi : body.inst3To1QF 2 1 0 c1 c2 with
      | none => simp [hi] at hc
      | some ψ =>
        simp [hi] at hc
        apply decideUnivInst_sound _ hc m
        rintro ⟨v3, hv3⟩
        let env1 : Fin 2 → Nat := extendEnv v3 (fun _ => m)
        let v1 := c1.eval env1; let v2 := c2.eval env1
        let env3 : Fin 4 → Nat := extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))
        have hb := (Formula.eval_inst3To1QF 2 1 0 c1 c2 body ψ env1 env3
          (fun ⟨i, _⟩ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ _ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ _ _ hi => by subst hi; rfl) hi).mp hv3
        exact hsat ⟨v1, v2, v3, hb⟩
    have go201 : ∀ c1 c2 : Term 1,
        (match body.inst3To1QF 2 0 1 c1 c2 with
         | some ψ => decideUnivInst (.not (.ex ψ)) | none => false) = true → False := by
      intro c1 c2 hc
      cases hi : body.inst3To1QF 2 0 1 c1 c2 with
      | none => simp [hi] at hc
      | some ψ =>
        simp [hi] at hc
        apply decideUnivInst_sound _ hc m
        rintro ⟨v2, hv2⟩
        let env1 : Fin 2 → Nat := extendEnv v2 (fun _ => m)
        let v1 := c1.eval env1; let v3 := c2.eval env1
        let env3 : Fin 4 → Nat := extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))
        have hb := (Formula.eval_inst3To1QF 2 0 1 c1 c2 body ψ env1 env3
          (fun ⟨i, _⟩ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ _ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ _ _ hi => by subst hi; rfl) hi).mp hv2
        exact hsat ⟨v1, v2, v3, hb⟩
    have go102 : ∀ c1 c2 : Term 1,
        (match body.inst3To1QF 1 0 2 c1 c2 with
         | some ψ => decideUnivInst (.not (.ex ψ)) | none => false) = true → False := by
      intro c1 c2 hc
      cases hi : body.inst3To1QF 1 0 2 c1 c2 with
      | none => simp [hi] at hc
      | some ψ =>
        simp [hi] at hc
        apply decideUnivInst_sound _ hc m
        rintro ⟨v1, hv1⟩
        let env1 : Fin 2 → Nat := extendEnv v1 (fun _ => m)
        let v2 := c1.eval env1; let v3 := c2.eval env1
        let env3 : Fin 4 → Nat := extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))
        have hb := (Formula.eval_inst3To1QF 1 0 2 c1 c2 body ψ env1 env3
          (fun ⟨i, _⟩ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ _ hi => by subst hi; rfl)
          (fun ⟨i, _⟩ _ _ _ hi => by subst hi; rfl) hi).mp hv1
        exact hsat ⟨v1, v2, v3, hb⟩
    rcases h with (((h1 | h2) | h3) | h4) | h5
    · exact go210 .zero .zero h1
    · exact go201 .zero .zero h2
    · exact go102 .zero .zero h3
    · exact go210 (.succ .zero) (.succ .zero) h4
    · exact go102 (.succ .zero) (.succ .zero) h5
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) =>
    simp [decideUnivInst3] at h

/-- Verdict decider: universal instantiation refutation (`unsat`). -/
def verdictUnivInst (φ : Formula 0) : Verdict :=
  if decideUnivInst φ || decideUnivInst2 φ || decideUnivInst3 φ then .unsat else .unknown

theorem verdictUnivInst_sound (φ : Formula 0) : (verdictUnivInst φ).Holds φ := by
  unfold verdictUnivInst
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · exact decideUnivInst_sound φ h1
    · exact decideUnivInst2_sound φ h2
    · exact decideUnivInst3_sound φ h3
  · trivial

def univInstDecider : Decider := ⟨verdictUnivInst, verdictUnivInst_sound⟩

end RayoFOA
