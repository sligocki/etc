import RayoFOA.Defs
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.UnivInst
import RayoFOA.Deciders.PolyPos
import RayoFOA.Deciders.Verdict

/-!
# Decider 7: Conjunction, Negated-Conjunction & `∃(A ∧ B)` Decider (`Conj`)

1. `a ∧ b`: if either conjunct is UNSAT or has all solutions `≤ k`.
2. `¬(a ∧ b)`: if both `¬a` and `¬b` are UNSAT.
3. `∃y. (a ∧ b)`: if either conjunct is `¬(∃y2. inner)` with `exAlwaysSat inner`,
   or if one conjunct is `y = t(x)` (with `y` not in `t`) and substituting `t(x)`
   into the other conjunct yields a formula that is UNSAT or has all solutions `≤ k`.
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

private def tryExEqSubst (k : Nat) (eqf other : Formula 1) : Bool :=
  let check (t : Term 1) : Bool :=
    match t.toFreeOnly with
    | some t0 =>
      match other.subst0QF t0 with
      | some ψ => decideUnsat ψ || decideQFAllLe k ψ
      | none => false
    | none => false
  match eqf with
  | .eq a b =>
    (a == .var 0 && check b) || (b == .var 0 && check a)
  | _ => false

private theorem tryExEqSubst_sound (k : Nat) (eqf other : Formula 1) (m y : Nat)
    (heq : eqf.eval (extendEnv y (fun _ => m)))
    (hoth : other.eval (extendEnv y (fun _ => m)))
    (h : tryExEqSubst k eqf other = true) : m ≤ k := by
  have check_sound : ∀ (t : Term 1),
      y = t.eval (extendEnv y (fun _ => m)) →
      (match t.toFreeOnly with
       | some t0 =>
         match other.subst0QF t0 with
         | some ψ => decideUnsat ψ || decideQFAllLe k ψ
         | none => false
       | none => false) = true → m ≤ k := by
    intro t hy hchk
    cases ht : t.toFreeOnly with
    | none => simp [ht] at hchk
    | some t0 =>
      simp only [ht] at hchk
      cases ho : other.subst0QF t0 with
      | none => simp [ho] at hchk
      | some ψ =>
        simp only [ho, Bool.or_eq_true] at hchk
        have ht0 : t0.eval (fun _ => m) = t.eval (extendEnv y (fun _ => m)) :=
          Term.eval_toFreeOnly t t0 m (extendEnv y (fun _ => m)) rfl ht
        have hψ : Sat ψ m :=
          (Formula.eval_subst0QF other t0 ψ (fun _ => m) (extendEnv y (fun _ => m))
            (by simp only [extendEnv]; rw [ht0, ← hy]) rfl ho).mpr hoth
        rcases hchk with hu | hle
        · exact absurd hψ (decideUnsat_sound ψ hu m)
        · exact decideQFAllLe_sound k ψ hle m hψ
  match eqf with
  | .eq a b =>
    simp only [tryExEqSubst, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact check_sound b (by simpa [Formula.eval, Term.eval, extendEnv] using heq) hb
    · exact check_sound a (by simpa [Formula.eval, Term.eval, extendEnv] using heq.symm) ha
  | .not _ | .and _ _ | .ex _ => simp [tryExEqSubst] at h

private def innerNotExUnsat : Formula 1 → Bool
  | .not (.ex inner) => exAlwaysSat inner
  | _ => false

private theorem innerNotExUnsat_sound (f : Formula 1) (h : innerNotExUnsat f = true)
    (env : Fin 2 → Nat) : ¬ f.eval env := by
  match f with
  | .not (.ex inner) =>
    intro hf
    exact hf (exAlwaysSat_sound inner h env)
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _) =>
    simp [innerNotExUnsat] at h

/-- Decider 7: handles `a ∧ b`, `¬(a ∧ b)`, and `∃y. (a ∧ b)`. -/
def decideConj (k : Nat) : Formula 0 → Bool
  | .and a b =>
    decideUnsat a || decideUnsat b || decideQFAllLe k a || decideQFAllLe k b
  | .not (.and a b) =>
    decideUnsat (.not a) && decideUnsat (.not b)
  | .ex (.and a b) =>
    innerNotExUnsat a || innerNotExUnsat b || tryExEqSubst k a b || tryExEqSubst k b a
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
  | .ex (.and a b) =>
    simp only [decideConj, Bool.or_eq_true] at h
    intro m ⟨⟨y, ha, hb⟩, _⟩
    rcases h with ((h1 | h2) | h3) | h4
    · exact absurd ha (innerNotExUnsat_sound a h1 _)
    · exact absurd hb (innerNotExUnsat_sound b h2 _)
    · exact tryExEqSubst_sound k a b m y ha hb h3
    · exact tryExEqSubst_sound k b a m y hb ha h4
  | .eq _ _ | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _)
  | .not (.eq _ _) | .not (.not _) | .not (.ex _) =>
    simp [decideConj] at h

/-- Verdict decider for conjunctions: proves `∀ m, Sat φ m → m ≤ k` (`.allLe k`). -/
def verdictConj (k : Nat) (φ : Formula 0) : Verdict :=
  if decideConj k φ then .allLe k else .unknown

theorem verdictConj_sound (k : Nat) (φ : Formula 0) : (verdictConj k φ).Holds φ := by
  unfold verdictConj
  split
  · rename_i h
    match φ with
    | .and a b =>
      simp only [decideConj, Bool.or_eq_true] at h
      intro m ⟨ha, hb⟩
      rcases h with ((h1 | h2) | h3) | h4
      · exact absurd ha (decideUnsat_sound a h1 m)
      · exact absurd hb (decideUnsat_sound b h2 m)
      · exact decideQFAllLe_sound k a h3 m ha
      · exact decideQFAllLe_sound k b h4 m hb
    | .not (.and a b) =>
      simp only [decideConj, Bool.and_eq_true] at h
      intro m hnot
      exfalso
      have ha : Sat a m := Classical.byContradiction (decideUnsat_sound (.not a) h.1 m)
      have hb : Sat b m := Classical.byContradiction (decideUnsat_sound (.not b) h.2 m)
      exact hnot ⟨ha, hb⟩
    | .ex (.and a b) =>
      simp only [decideConj, Bool.or_eq_true] at h
      intro m ⟨y, ha, hb⟩
      rcases h with ((h1 | h2) | h3) | h4
      · exact absurd ha (innerNotExUnsat_sound a h1 _)
      · exact absurd hb (innerNotExUnsat_sound b h2 _)
      · exact tryExEqSubst_sound k a b m y ha hb h3
      · exact tryExEqSubst_sound k b a m y hb ha h4
    | .eq _ _ | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _)
    | .not (.eq _ _) | .not (.not _) | .not (.ex _) =>
      simp [decideConj] at h
  · trivial

def conjDecider (k : Nat) : Decider := ⟨verdictConj k, verdictConj_sound k⟩

end RayoFOA
