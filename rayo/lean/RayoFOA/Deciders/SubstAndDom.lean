import RayoFOA.Deciders.Standard

/-!
# V4 Deciders: Quantified Substitution, `x ≠ 0` Propagation, Grid Domination,
# Parametric Witnesses/Counterexamples, & Trivariate Positivity (`SubstAndDom`)

Provides general-purpose `Verdict`-producing deciders designed for Size 13+
(and applicable to all sizes):
1. `conjSubstDecider`: quantified `∃y. (y = t(x) ∧ ψ)` substitution,
   `∃y. (x = y + c ∧ ψ)` substitution, and `¬(0 = x) ∧ ψ` (`x := x' + 1`) propagation.
2. `notExExGridDecider`: small-`x` witness decider for `¬∃y1 y2. a = b` via
   `(y1, y2)` grid check + shifted univariate/bivariate positivity.
-/

namespace RayoFOA

/-! ## 1. Quantified Substitution & `x ≠ 0` Propagation (`conjSubstDecider`) -/

/-- Lift a closed-in-bound-vars term `Term 0` (using only `x`) to `Term d`
    (where `x` is `Fin.last d`). -/
def Term.liftX (d : Nat) : Term 0 → Term d
  | .zero => .zero
  | .var _ => .var ⟨d, Nat.lt_succ_self d⟩
  | .succ s => .succ (s.liftX d)
  | .add a b => .add (a.liftX d) (b.liftX d)
  | .mul a b => .mul (a.liftX d) (b.liftX d)

theorem Term.eval_liftX (d : Nat) (t : Term 0) (env : Fin (d + 1) → Nat) :
    (t.liftX d).eval env = t.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩) := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ s ih => simp [Term.liftX, Term.eval, ih]
  | add a b iha ihb => simp [Term.liftX, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.liftX, Term.eval, iha, ihb]

/-- Insert a value `v` at index `k` (`k ≤ d`) into `env : Fin (d + 1) → Nat`. -/
def insertEnvAt {d : Nat} (k : Nat) (hk : k ≤ d) (v : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 2) → Nat :=
  fun i =>
    if hlt : i.val < k then
      env ⟨i.val, by omega⟩
    else if i.val == k then
      v
    else
      env ⟨i.val - 1, by omega⟩

private theorem insertEnvAt_zero {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    insertEnvAt 0 (Nat.zero_le d) v env = extendEnv v env := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [insertEnvAt, extendEnv]
  | succ j => simp [insertEnvAt, extendEnv]

private theorem insertEnvAt_succ {d : Nat} (k : Nat) (hk : k ≤ d) (v w : Nat) (env : Fin (d + 1) → Nat) :
    extendEnv w (insertEnvAt k hk v env) = insertEnvAt (k + 1) (Nat.succ_le_succ hk) v (extendEnv w env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [extendEnv, insertEnvAt]
  | succ j =>
    simp only [extendEnv, insertEnvAt]
    by_cases h1 : j < k
    · have h2 : j + 1 < k + 1 := by omega
      simp [h1, h2]
    · by_cases h3 : j = k
      · subst h3
        simp [h1]
      · have h2 : ¬ (j + 1 < k + 1) := by omega
        have h4 : (j + 1 == k + 1) = false := by
          cases h : (j + 1 == k + 1)
          · rfl
          · simp at h; omega
        have h5 : (j == k) = false := by
          cases h : (j == k)
          · rfl
          · simp at h; omega
        simp only [h1, h2, h4, h5, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        cases j with
        | zero => omega
        | succ j' => rfl

/-- Substitute bound variable at de Bruijn index `k` (`k ≤ d`) with `r : Term 0`
    (which only depends on `x = Fin.last d`), lowering `Term (d + 1)` to `Term d`. -/
def substBoundAtTerm {d : Nat} (k : Nat) (hk : k ≤ d) (r : Term 0) : Term (d + 1) → Term d
  | .zero => .zero
  | .var i =>
    if hlt : i.val < k then
      .var ⟨i.val, by omega⟩
    else if i.val == k then
      r.liftX d
    else
      .var ⟨i.val - 1, by omega⟩
  | .succ s => .succ (substBoundAtTerm k hk r s)
  | .add a b => .add (substBoundAtTerm k hk r a) (substBoundAtTerm k hk r b)
  | .mul a b => .mul (substBoundAtTerm k hk r a) (substBoundAtTerm k hk r b)

theorem eval_substBoundAtTerm {d : Nat} (k : Nat) (hk : k ≤ d) (r : Term 0)
    (t : Term (d + 1)) (env : Fin (d + 1) → Nat) :
    (substBoundAtTerm k hk r t).eval env =
      t.eval (insertEnvAt k hk (r.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩)) env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substBoundAtTerm]
    by_cases h1 : i.val < k
    · simp [h1, Term.eval, insertEnvAt]
    · by_cases h2 : i.val = k
      · simp [h2, Term.eval, Term.eval_liftX, insertEnvAt]
      · have h3 : (i.val == k) = false := by
          cases h : (i.val == k)
          · rfl
          · simp at h; omega
        simp [h1, h3, Term.eval, insertEnvAt]
  | succ s ih => simp [substBoundAtTerm, Term.eval, ih]
  | add a b iha ihb => simp [substBoundAtTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substBoundAtTerm, Term.eval, iha, ihb]

/-- Substitute bound variable at index `k` (`k ≤ d`) in a quantified `Formula (d + 1)`
    with `r : Term 0`, producing `Formula d`. -/
def Formula.substBoundAt {d : Nat} (k : Nat) (hk : k ≤ d) (r : Term 0) : Formula (d + 1) → Formula d
  | .eq a b => .eq (substBoundAtTerm k hk r a) (substBoundAtTerm k hk r b)
  | .not f => .not (f.substBoundAt k hk r)
  | .and a b => .and (a.substBoundAt k hk r) (b.substBoundAt k hk r)
  | .ex f => .ex (f.substBoundAt (k + 1) (Nat.succ_le_succ hk) r)

theorem Formula.eval_substBoundAt : {d : Nat} → (k : Nat) → (hk : k ≤ d) → (r : Term 0) →
    (φ : Formula (d + 1)) → (env : Fin (d + 1) → Nat) →
    ((φ.substBoundAt k hk r).eval env ↔
      φ.eval (insertEnvAt k hk (r.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩)) env))
  | _, k, hk, r, .eq a b, env => by
    simp only [Formula.substBoundAt, Formula.eval,
      eval_substBoundAtTerm k hk r a env, eval_substBoundAtTerm k hk r b env]
  | _, k, hk, r, .not f, env => by
    simp only [Formula.substBoundAt, Formula.eval]
    exact not_congr (Formula.eval_substBoundAt k hk r f env)
  | _, k, hk, r, .and a b, env => by
    simp only [Formula.substBoundAt, Formula.eval]
    exact and_congr (Formula.eval_substBoundAt k hk r a env) (Formula.eval_substBoundAt k hk r b env)
  | d, k, hk, r, .ex f, env => by
    simp only [Formula.substBoundAt, Formula.eval]
    refine exists_congr fun w => ?_
    have ih := Formula.eval_substBoundAt (k + 1) (Nat.succ_le_succ hk) r f (extendEnv w env)
    have hlast : extendEnv w env ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = env ⟨d, Nat.lt_succ_self d⟩ := rfl
    rw [hlast, ← insertEnvAt_succ] at ih
    exact ih

private def iterSucc {d : Nat} : Nat → Term d → Term d
  | 0, t => t
  | n + 1, t => .succ (iterSucc n t)

private theorem eval_iterSucc {d : Nat} (c : Nat) (t : Term d) (env : Fin (d + 1) → Nat) :
    (iterSucc c t).eval env = t.eval env + c := by
  induction c with
  | zero => simp [iterSucc]
  | succ n ih => simp [iterSucc, Term.eval, ih]; omega

/-- Shift the free variable `x` (`Fin.last d`) by `+ c` inside any `Term d`. -/
def Term.shiftFreeX {d : Nat} (c : Nat) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then iterSucc c (.var i) else .var i
  | .succ s => .succ (s.shiftFreeX c)
  | .add a b => .add (a.shiftFreeX c) (b.shiftFreeX c)
  | .mul a b => .mul (a.shiftFreeX c) (b.shiftFreeX c)

/-- Environment with its top-level free variable `Fin.last d` shifted by `+ c`. -/
def shiftFreeEnv {d : Nat} (c : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == d then env i + c else env i

private theorem shiftFreeEnv_extend {d : Nat} (c w : Nat) (env : Fin (d + 1) → Nat) :
    shiftFreeEnv c (extendEnv w env) = extendEnv w (shiftFreeEnv c env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [shiftFreeEnv, extendEnv]
  | succ j => simp [shiftFreeEnv, extendEnv]

theorem Term.eval_shiftFreeX {d : Nat} (c : Nat) (t : Term d) (env : Fin (d + 1) → Nat) :
    (t.shiftFreeX c).eval env = t.eval (shiftFreeEnv c env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.shiftFreeX]
    split
    · rename_i h; rw [eval_iterSucc]; simp [Term.eval, shiftFreeEnv, h]
    · rename_i h; simp [Term.eval, shiftFreeEnv, h]
  | succ s ih => simp [Term.shiftFreeX, Term.eval, ih]
  | add a b iha ihb => simp [Term.shiftFreeX, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.shiftFreeX, Term.eval, iha, ihb]

/-- Shift the free variable `x` (`Fin.last d`) by `+ c` inside any `Formula d`. -/
def Formula.shiftFreeX {d : Nat} (c : Nat) : Formula d → Formula d
  | .eq a b => .eq (a.shiftFreeX c) (b.shiftFreeX c)
  | .not f => .not (f.shiftFreeX c)
  | .and a b => .and (a.shiftFreeX c) (b.shiftFreeX c)
  | .ex f => .ex (f.shiftFreeX c)

theorem Formula.eval_shiftFreeX : {d : Nat} → (c : Nat) → (φ : Formula d) →
    (env : Fin (d + 1) → Nat) →
    ((φ.shiftFreeX c).eval env ↔ φ.eval (shiftFreeEnv c env))
  | _, c, .eq a b, env => by
    simp only [Formula.shiftFreeX, Formula.eval, Term.eval_shiftFreeX]
  | _, c, .not f, env => by
    simp only [Formula.shiftFreeX, Formula.eval]
    exact not_congr (Formula.eval_shiftFreeX c f env)
  | _, c, .and a b, env => by
    simp only [Formula.shiftFreeX, Formula.eval]
    exact and_congr (Formula.eval_shiftFreeX c a env) (Formula.eval_shiftFreeX c b env)
  | _, c, .ex f, env => by
    simp only [Formula.shiftFreeX, Formula.eval]
    refine exists_congr fun w => ?_
    rw [← shiftFreeEnv_extend]
    exact Formula.eval_shiftFreeX c f (extendEnv w env)

/-- Cheap UNSAT check on a `Formula 0` combining our fast `.unsat` deciders. -/
private def fastUnsat (φ : Formula 0) : Bool :=
  decideUnsat φ ||
  decideBivMod φ ||
  decideForallExUnsat φ ||
  decideExNotEx2 φ ||
  decideExNotExDiv φ ||
  (match verdictPNF φ with | .unsat => true | _ => false) ||
  (match verdictMultiVarMod φ with | .unsat => true | _ => false) ||
  (match verdictDioph 0 φ with | .unsat => true | _ => false)

private theorem fastUnsat_sound (φ : Formula 0) (h : fastUnsat φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  simp only [fastUnsat, Bool.or_eq_true] at h
  rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact decideUnsat_sound φ h1
  · exact decideBivMod_sound φ h2
  · exact decideForallExUnsat_sound φ h3
  · exact decideExNotEx2_sound φ h4
  · exact decideExNotExDiv_sound φ h5
  · have hs := verdictPNF_sound φ
    cases hv : verdictPNF φ <;> simp [hv] at h6 hs
    exact hs
  · have hs := verdictMultiVarMod_sound φ
    cases hv : verdictMultiVarMod φ <;> simp [hv] at h7 hs
    exact hs
  · have hs := verdictDioph_sound 0 φ
    cases hv : verdictDioph 0 φ <;> simp [hv] at h8 hs
    exact hs

/-- Check if `t : Term 1` is `S^c(var 0)`, returning `some c`. -/
private def asSuccVar0 : Term 1 → Option Nat
  | .var ⟨0, _⟩ => some 0
  | .succ s => (asSuccVar0 s).map (· + 1)
  | _ => none

private theorem asSuccVar0_sound (t : Term 1) (c : Nat) (h : asSuccVar0 t = some c)
    (y m : Nat) : t.eval (extendEnv y (fun _ => m)) = y + c := by
  induction t generalizing c with
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ =>
      have : some 0 = some c := h
      injection this with hc; subst hc; simp [Term.eval, extendEnv]
    | 1, _ => simp [asSuccVar0] at h
  | succ s ih =>
    simp only [asSuccVar0, Option.map_eq_some_iff] at h
    obtain ⟨c', hc', rfl⟩ := h
    simp [Term.eval, ih c' hc']; omega
  | zero | add _ _ | mul _ _ => simp [asSuccVar0] at h

/-- Try to refute `∃y1. (eqf ∧ other)` by substituting `y1 := r(x)` or `x := y1 + c`. -/
private def tryExEqSubstFull (eqf other : Formula 1) : Bool :=
  match eqf with
  | .eq a b =>
    let checkY1 (t : Term 1) : Bool :=
      match t.toFreeOnly with
      | some r => fastUnsat (other.substBoundAt 0 (Nat.zero_le 0) r)
      | none => false
    let checkXShift (t : Term 1) : Bool :=
      match asSuccVar0 t with
      | some c =>
        fastUnsat ((other.shiftFreeX c).substBoundAt 0 (Nat.zero_le 0) (.var 0))
      | none => false
    (a == .var 0 && checkY1 b) || (b == .var 0 && checkY1 a) ||
    (a == .var 1 && checkXShift b) || (b == .var 1 && checkXShift a)
  | _ => false

private theorem tryExEqSubstFull_sound (eqf other : Formula 1)
    (h : tryExEqSubstFull eqf other = true) (m y : Nat)
    (heq : eqf.eval (extendEnv y (fun _ => m)))
    (hoth : other.eval (extendEnv y (fun _ => m))) : False := by
  cases eqf with
  | eq a b =>
    simp only [tryExEqSubstFull, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have goY1 : ∀ t : Term 1,
        y = t.eval (extendEnv y (fun _ => m)) →
        (match t.toFreeOnly with | some r => fastUnsat (other.substBoundAt 0 (Nat.zero_le 0) r) | none => false) = true →
        False := by
      intro t hyt hc
      cases hr : t.toFreeOnly with
      | none => simp [hr] at hc
      | some r =>
        simp [hr] at hc
        have hr_eq : r.eval (fun _ => m) = y := by
          rw [Term.eval_toFreeOnly t r m (extendEnv y (fun _ => m)) rfl hr, ← hyt]
        have hsat : Sat (other.substBoundAt 0 (Nat.zero_le 0) r) m := by
          rw [Sat, Formula.eval_substBoundAt 0 (Nat.zero_le 0) r other (fun _ => m),
              insertEnvAt_zero, hr_eq]
          exact hoth
        exact fastUnsat_sound _ hc m hsat
    have goX : ∀ t : Term 1,
        m = t.eval (extendEnv y (fun _ => m)) →
        (match asSuccVar0 t with | some c => fastUnsat ((other.shiftFreeX c).substBoundAt 0 (Nat.zero_le 0) (.var 0)) | none => false) = true →
        False := by
      intro t hmt hc
      cases ha : asSuccVar0 t with
      | none => simp [ha] at hc
      | some c =>
        simp [ha] at hc
        have hm_eq : m = y + c := by rw [hmt]; exact asSuccVar0_sound t c ha y m
        have hsat : Sat ((other.shiftFreeX c).substBoundAt 0 (Nat.zero_le 0) (.var 0)) y := by
          rw [Sat, Formula.eval_substBoundAt 0 (Nat.zero_le 0) (.var 0) (other.shiftFreeX c) (fun _ => y),
              insertEnvAt_zero, Formula.eval_shiftFreeX]
          have henv : shiftFreeEnv c (extendEnv y (fun (_ : Fin 1) => y)) = extendEnv y (fun (_ : Fin 1) => m) := by
            funext ⟨i, hi⟩
            match i, hi with
            | 0, _ => rfl
            | 1, _ => simp [shiftFreeEnv, extendEnv, hm_eq]
          simp only [Term.eval]
          rw [henv]
          exact hoth
        exact fastUnsat_sound _ hc y hsat
    simp only [Formula.eval] at heq
    rcases h with ((⟨rfl, hc⟩ | ⟨rfl, hc⟩) | ⟨rfl, hc⟩) | ⟨rfl, hc⟩
    · exact goY1 b heq hc
    · exact goY1 a heq.symm hc
    · exact goX b heq hc
    · exact goX a heq.symm hc
  | not _ | and _ _ | ex _ => simp [tryExEqSubstFull] at h

private def isNeqZeroX : Formula 0 → Bool
  | .not (.eq .zero (.var 0)) => true
  | .not (.eq (.var 0) .zero) => true
  | _ => false

private theorem isNeqZeroX_sound (φ : Formula 0) (h : isNeqZeroX φ = true) (m : Nat)
    (hsat : Sat φ m) : m ≠ 0 := by
  match φ with
  | .not (.eq .zero (.var 0)) =>
    intro hm; subst hm; exact hsat rfl
  | .not (.eq (.var 0) .zero) =>
    intro hm; subst hm; exact hsat rfl
  | .eq _ _ | .and _ _ | .ex _
  | .not (.not _) | .not (.and _ _) | .not (.ex _)
  | .not (.eq .zero .zero) | .not (.eq .zero (.succ _)) | .not (.eq .zero (.add _ _)) | .not (.eq .zero (.mul _ _))
  | .not (.eq (.var 0) (.var _)) | .not (.eq (.var 0) (.succ _)) | .not (.eq (.var 0) (.add _ _)) | .not (.eq (.var 0) (.mul _ _))
  | .not (.eq (.succ _) _) | .not (.eq (.add _ _) _) | .not (.eq (.mul _ _) _) =>
    simp [isNeqZeroX] at h

/-- Quantified substitution (`∃y. (y = t(x) ∧ ψ)`, `∃y. (x = y + c ∧ ψ)`) and
    `x ≠ 0` (`¬(0 = x) ∧ ψ`) propagation decider (returns `.unsat`). -/
def verdictConjSubst : Formula 0 → Verdict
  | .ex (.and a b) =>
    if tryExEqSubstFull a b || tryExEqSubstFull b a then .unsat else .unknown
  | .and a b =>
    if (isNeqZeroX a && fastUnsat (b.shiftFreeX 1)) ||
       (isNeqZeroX b && fastUnsat (a.shiftFreeX 1)) then .unsat else .unknown
  | _ => .unknown

theorem verdictConjSubst_sound (φ : Formula 0) : (verdictConjSubst φ).Holds φ := by
  match φ with
  | .ex (.and a b) =>
    simp only [verdictConjSubst]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro m ⟨y, ha, hb⟩
      rcases h with h1 | h2
      · exact tryExEqSubstFull_sound a b h1 m y ha hb
      · exact tryExEqSubstFull_sound b a h2 m y hb ha
    · trivial
  | .and a b =>
    simp only [verdictConjSubst]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro m ⟨ha, hb⟩
      have go : ∀ (p q : Formula 0), isNeqZeroX p = true → fastUnsat (q.shiftFreeX 1) = true →
          Sat p m → Sat q m → False := by
        intro p q hp hq hsp hsq
        have hne := isNeqZeroX_sound p hp m hsp
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hsat' : Sat (q.shiftFreeX 1) m' := by
          rw [Sat, Formula.eval_shiftFreeX]
          have henv : shiftFreeEnv 1 (fun (_ : Fin 1) => m') = (fun (_ : Fin 1) => m' + 1) := by
            funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl
          rw [henv]; exact hsq
        exact fastUnsat_sound _ hq m' hsat'
      rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact go a b hp hq ha hb
      · exact go b a hp hq hb ha
    · trivial
  | .eq _ _ | .not _ | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _) => trivial

def conjSubstDecider : Decider := ⟨verdictConjSubst, verdictConjSubst_sound⟩

/-! ## 2. Small-`x` Grid + Shifted Positivity for `¬∃y1 y2. a = b` (`notExExGridDecider`) -/

private def bivDiffUnsat4 (d1 d2 : BivPoly) : Bool :=
  d1.isStrictlyPosNat || d2.isStrictlyPosNat || d1.isAlwaysOdd

private theorem bivDiffUnsat4_sound (d1 d2 : BivPoly) (h : bivDiffUnsat4 d1 d2 = true)
    (x y : Nat) (hneg : BivPoly.eval d2 (x : Int) (y : Int) = -BivPoly.eval d1 (x : Int) (y : Int)) :
    BivPoly.eval d1 (x : Int) (y : Int) ≠ 0 := by
  simp only [bivDiffUnsat4, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · have := BivPoly.eval_pos_of_isStrictlyPosNat d1 h1 x y; omega
  · have := BivPoly.eval_pos_of_isStrictlyPosNat d2 h2 x y; omega
  · have hodd := BivPoly.eval_odd_of_isAlwaysOdd d1 h3 (x : Int) (y : Int)
    intro hz; rw [hz] at hodd; exact hodd rfl

private def polyDiffUnsat4 (p1 p2 : Poly) : Bool :=
  p1.isStrictlyPosNat || p2.isStrictlyPosNat || p1.isAlwaysOdd

private theorem polyDiffUnsat4_sound (p1 p2 : Poly) (h : polyDiffUnsat4 p1 p2 = true)
    (x : Nat) (hneg : Poly.eval p2 (x : Int) = -Poly.eval p1 (x : Int)) :
    Poly.eval p1 (x : Int) ≠ 0 := by
  simp only [polyDiffUnsat4, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · have := Poly.eval_pos_of_isStrictlyPosNat p1 h1 x; omega
  · have := Poly.eval_pos_of_isStrictlyPosNat p2 h2 x; omega
  · have hodd := Poly.eval_odd_of_isAlwaysOdd p1 h3 (x : Int)
    intro hz; rw [hz] at hodd; exact hodd rfl

/-- Evaluate a `BivPoly` at fixed `x = c` as a univariate `Poly` in `y`. -/
private def bivAtX (c : Int) (bp : BivPoly) : Poly :=
  bp.map (fun p => Poly.eval p c)

private theorem eval_bivAtX (c : Int) (bp : BivPoly) (y : Int) :
    Poly.eval (bivAtX c bp) y = BivPoly.eval bp c y := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [bivAtX, List.map_cons, Poly.eval, BivPoly.eval]
    rw [← ih]; rfl

/-- Evaluate a `BivPoly` at fixed `y = c` as a univariate `Poly` in `x`. -/
private def bivAtY (c : Int) : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.add p (Poly.scale c (bivAtY c ps))

private theorem eval_bivAtY (c : Int) (bp : BivPoly) (x : Int) :
    Poly.eval (bivAtY c bp) x = BivPoly.eval bp x c := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [bivAtY, Poly.eval_add, Poly.eval_scale, BivPoly.eval, ih]

/-- Shift `y` by `+ n` in a `BivPoly`. -/
private def bivShiftYBy : Nat → BivPoly → BivPoly
  | 0, bp => bp
  | n + 1, bp => (bivShiftYBy n bp).shiftY

private theorem eval_bivShiftYBy (n : Nat) (bp : BivPoly) (x y : Int) :
    BivPoly.eval (bivShiftYBy n bp) x y = BivPoly.eval bp x (y + (n : Int)) := by
  induction n generalizing y with
  | zero => simp [bivShiftYBy]
  | succ k ih =>
    simp only [bivShiftYBy, BivPoly.eval_shiftY, ih]
    have : y + 1 + (k : Int) = y + ((k + 1 : Nat) : Int) := by omega
    rw [this]

/-- Proves `∀ x y : Nat, a(x, y) ≠ b(x, y)` by splitting `x < B` / `x ≥ B` and `y < B` / `y ≥ B`:
    1. Grid `x < B, y < B`: direct evaluation.
    2. Strips `x < B, y ≥ B`: univariate `bivAtX x` shifted by `B`.
    3. Strips `x ≥ B, y < B`: univariate `bivAtY y` shifted by `B`.
    4. Tail `x ≥ B, y ≥ B`: bivariate `shiftXBy B` + `bivShiftYBy B`. -/
private def eqBivGridUnsat (B : Nat) (a b : Term 1) : Bool :=
  let d1 := BivPoly.sub a.toBivPoly b.toBivPoly
  let d2 := BivPoly.sub b.toBivPoly a.toBivPoly
  -- 1. Grid x < B, y < B
  ((List.range B).all fun vx =>
    (List.range B).all fun vy =>
      a.eval (extendEnv vy (fun _ => vx)) != b.eval (extendEnv vy (fun _ => vx))) &&
  -- 2. Strips x < B, y ≥ B
  ((List.range B).all fun vx =>
    let p1 := (bivAtX (vx : Int) d1).shiftBy (B : Int)
    let p2 := (bivAtX (vx : Int) d2).shiftBy (B : Int)
    polyDiffUnsat4 p1 p2) &&
  -- 3. Strips x ≥ B, y < B
  ((List.range B).all fun vy =>
    let p1 := (bivAtY (vy : Int) d1).shiftBy (B : Int)
    let p2 := (bivAtY (vy : Int) d2).shiftBy (B : Int)
    polyDiffUnsat4 p1 p2) &&
  -- 4. Tail x ≥ B, y ≥ B
  bivDiffUnsat4 (bivShiftYBy B (d1.shiftXBy (B : Int))) (bivShiftYBy B (d2.shiftXBy (B : Int)))

private theorem eqBivGridUnsat_sound (B : Nat) (a b : Term 1)
    (h : eqBivGridUnsat B a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [eqBivGridUnsat, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] at h
  rcases h with ⟨⟨⟨hgrid, hstripX⟩, hstripY⟩, htail⟩
  by_cases hx : x < B
  · by_cases hy : y < B
    · exact hgrid x hx y hy
    · intro heq
      let y' : Nat := y - B
      have hy' : (y' : Int) + (B : Int) = (y : Int) := by omega
      have hp := hstripX x hx
      have hneg : Poly.eval ((bivAtX (x : Int) (BivPoly.sub b.toBivPoly a.toBivPoly)).shiftBy (B : Int)) (y' : Int) =
          -Poly.eval ((bivAtX (x : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)).shiftBy (B : Int)) (y' : Int) := by
        simp only [Poly.eval_shiftBy, eval_bivAtX, BivPoly.eval_sub]; omega
      have hne := polyDiffUnsat4_sound _ _ hp y' hneg
      rw [Poly.eval_shiftBy, hy', eval_bivAtX, BivPoly.eval_sub,
          Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
      omega
  · by_cases hy : y < B
    · intro heq
      let x' : Nat := x - B
      have hx' : (x' : Int) + (B : Int) = (x : Int) := by omega
      have hp := hstripY y hy
      have hneg : Poly.eval ((bivAtY (y : Int) (BivPoly.sub b.toBivPoly a.toBivPoly)).shiftBy (B : Int)) (x' : Int) =
          -Poly.eval ((bivAtY (y : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)).shiftBy (B : Int)) (x' : Int) := by
        simp only [Poly.eval_shiftBy, eval_bivAtY, BivPoly.eval_sub]; omega
      have hne := polyDiffUnsat4_sound _ _ hp x' hneg
      rw [Poly.eval_shiftBy, hx', eval_bivAtY, BivPoly.eval_sub,
          Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
      omega
    · intro heq
      let x' : Nat := x - B
      let y' : Nat := y - B
      have hx' : (x' : Int) + (B : Int) = (x : Int) := by omega
      have hy' : (y' : Int) + (B : Int) = (y : Int) := by omega
      have hneg : BivPoly.eval (bivShiftYBy B ((BivPoly.sub b.toBivPoly a.toBivPoly).shiftXBy (B : Int))) (x' : Int) (y' : Int) =
          -BivPoly.eval (bivShiftYBy B ((BivPoly.sub a.toBivPoly b.toBivPoly).shiftXBy (B : Int))) (x' : Int) (y' : Int) := by
        simp only [eval_bivShiftYBy, BivPoly.eval_shiftXBy, BivPoly.eval_sub]; omega
      have hne := bivDiffUnsat4_sound _ _ htail x' y' hneg
      rw [eval_bivShiftYBy, hy', BivPoly.eval_shiftXBy, hx', BivPoly.eval_sub,
          Term.eval_toBivPoly, Term.eval_toBivPoly, heq] at hne
      omega

/-- Small-`x` witness decider for `¬∃y1 y2. a = b` (`c ∈ {1, 2, 3, 4}`) using grid + shifted positivity. -/
def verdictNotExExGrid (B : Nat) : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    if eqBivGridUnsat B (a.substX2 1) (b.substX2 1) then .witness 1
    else if eqBivGridUnsat B (a.substX2 2) (b.substX2 2) then .witness 2
    else if eqBivGridUnsat B (a.substX2 3) (b.substX2 3) then .witness 3
    else if eqBivGridUnsat B (a.substX2 4) (b.substX2 4) then .witness 4
    else .unknown
  | _ => .unknown

theorem verdictNotExExGrid_sound (B : Nat) (φ : Formula 0) :
    (verdictNotExExGrid B φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    have satAt : ∀ c : Nat, eqBivGridUnsat B (a.substX2 c) (b.substX2 c) = true →
        Sat (.not (.ex (.ex (.eq a b)))) c := by
      intro c hc
      rintro ⟨y1, y2, hy⟩
      have hne := eqBivGridUnsat_sound B (a.substX2 c) (b.substX2 c) hc y1 y2
      rw [Term.eval_substX2, Term.eval_substX2] at hne
      exact hne hy
    simp only [verdictNotExExGrid]
    split; · exact satAt 1 ‹_›
    split; · exact satAt 2 ‹_›
    split; · exact satAt 3 ‹_›
    split; · exact satAt 4 ‹_›
    trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExExGridDecider (B : Nat := 3) : Decider :=
  ⟨verdictNotExExGrid B, verdictNotExExGrid_sound B⟩

/-! ## 3a. Parametric Counterexample for `∀y1 ∃y2. a = b` (`notExNotExParamDecider`) -/

private def paramXTerms : List (Term 1) :=
  [ .succ (.succ (.var 1))                                        -- x + 2
  , .succ (.succ (.succ (.var 1)))                                -- x + 3
  , .succ (.add (.var 1) (.var 1))                                -- 2x + 1
  , .succ (.succ (.add (.var 1) (.var 1)))                        -- 2x + 2
  , .succ (.mul (.var 1) (.var 1))                                -- x² + 1
  , .succ (.succ (.mul (.var 1) (.var 1)))                        -- x² + 2
  , .succ (.mul (.var 1) (.succ (.var 1)))                        -- x(x+1) + 1
  ]

private theorem paramXTerms_indep (r : Term 1) (hr : r ∈ paramXTerms) (m u : Nat) :
    r.eval (extendEnv u (fun _ => m)) = r.eval (extendEnv 0 (fun _ => m)) := by
  simp only [paramXTerms, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Refutes `¬∃y1. ¬∃y2. a = b` (`∀y1 ∃y2. a = b`) by instantiating `y1 := r(x)`
    and proving `∀ x y2, a ≠ b` via `eqBivGridUnsat 2`. -/
def verdictNotExNotExParam : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if paramXTerms.any fun r => eqBivGridUnsat 2 (a.substY1Term r) (b.substY1Term r) then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictNotExNotExParam_sound (φ : Formula 0) :
    (verdictNotExNotExParam φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    simp only [verdictNotExNotExParam]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨r, hrmem, hr⟩ := h
      intro m hm
      apply hm
      refine ⟨r.eval (extendEnv 0 (fun _ => m)), ?_⟩
      rintro ⟨y2, hy2⟩
      have hne := eqBivGridUnsat_sound 2 (a.substY1Term r) (b.substY1Term r) hr m y2
      rw [Term.eval_substY1Term r a m y2 (paramXTerms_indep r hrmem m),
          Term.eval_substY1Term r b m y2 (paramXTerms_indep r hrmem m)] at hne
      exact hne hy2
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    trivial

def notExNotExParamDecider : Decider :=
  ⟨verdictNotExNotExParam, verdictNotExNotExParam_sound⟩

/-! ## 3b. Parametric Witnesses for `¬∃y1. a = b` and `∃y1. ¬∃y2. a = b` (`paramWitnessDecider`) -/

/-- Substitute `y1` (`var 0`) with `r : Term 0` in `Term 1`, producing `Term 0`. -/
private def substY1Term0 (r : Term 0) : Term 1 → Term 0
  | .zero => .zero
  | .var ⟨0, _⟩ => r
  | .var ⟨1, _⟩ => .var 0
  | .succ s => .succ (substY1Term0 r s)
  | .add a b => .add (substY1Term0 r a) (substY1Term0 r b)
  | .mul a b => .mul (substY1Term0 r a) (substY1Term0 r b)

private theorem eval_substY1Term0 (r : Term 0) (t : Term 1) (m : Nat) :
    (substY1Term0 r t).eval (fun _ => m) = t.eval (extendEnv (r.eval (fun _ => m)) (fun _ => m)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ s ih => simp [substY1Term0, Term.eval, ih]
  | add a b iha ihb => simp [substY1Term0, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY1Term0, Term.eval, iha, ihb]

private def witnessTerms0 : List (Term 0) :=
  [ .zero
  , .succ .zero
  , .succ (.succ .zero)
  , .var 0
  , .succ (.var 0)
  , .succ (.succ (.var 0))
  , .succ (.succ (.succ (.var 0)))
  , .add (.var 0) (.var 0)
  , .mul (.var 0) (.var 0)
  , .succ (.mul (.var 0) (.var 0))
  ]

private def polyEqIdent (a b : Term 0) : Bool :=
  match polyOfTerm a, polyOfTerm b with
  | some pa, some pb => (Poly.sub pa pb).all (· == 0)
  | _, _ => false

private theorem poly_eval_allZero (p : Poly) (h : p.all (· == 0) = true) (x : Int) :
    Poly.eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, ih h.2]

private theorem polyEqIdent_sound (a b : Term 0) (h : polyEqIdent a b = true) (m : Nat) :
    a.eval (fun _ => m) = b.eval (fun _ => m) := by
  simp only [polyEqIdent] at h
  cases ha : polyOfTerm a with
  | none => simp [ha] at h
  | some pa =>
    cases hb : polyOfTerm b with
    | none => simp [ha, hb] at h
    | some pb =>
      simp only [ha, hb] at h
      have hz := poly_eval_allZero _ h (m : Int)
      rw [Poly.eval_sub, polyOfTerm_eval a pa m (fun _ => m) rfl ha,
          polyOfTerm_eval b pb m (fun _ => m) rfl hb] at hz
      omega

private theorem poly_eval_mod2 (p : Poly) (x : Int) :
    Poly.eval p x % 2 = Poly.eval p (x % 2) % 2 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly.eval]
    rw [Int.add_emod, Int.mul_emod, ih, ← Int.mul_emod, ← Int.add_emod]
    simp [Int.add_emod, Int.mul_emod]

/-- True if `d(x, y) = p0(x) - 2*y` where `p0(x) ≥ 0` and `p0(x)` is always even for all `x : Nat`. -/
private def bivDiv2SatAux : BivPoly → Bool
  | p0 :: p1 :: rest =>
    (Poly.trim p1 == [-2]) && BivPoly.allZero rest &&
    p0.allNonNegNat && (Poly.eval p0 0 % 2 == 0) && (Poly.eval p0 1 % 2 == 0)
  | _ => false

private theorem bivDiv2SatAux_sound (d : BivPoly) (h : bivDiv2SatAux d = true) (x : Nat) :
    ∃ y : Nat, BivPoly.eval d (x : Int) (y : Int) = 0 := by
  match d with
  | p0 :: p1 :: rest =>
    simp only [bivDiv2SatAux, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hp1, hrest⟩, hnn⟩, he0⟩, he1⟩
    have hnonneg := Poly.eval_nonneg_of_allNonNegNat p0 hnn x
    have heven : Poly.eval p0 (x : Int) % 2 = 0 := by
      have hm := poly_eval_mod2 p0 (x : Int)
      have hx : (x : Int) % 2 = 0 ∨ (x : Int) % 2 = 1 := by omega
      rcases hx with h0 | h1
      · rw [h0, he0] at hm; exact hm
      · rw [h1, he1] at hm; exact hm
    let y : Nat := (Poly.eval p0 (x : Int) / 2).toNat
    have hy : (y : Int) * 2 = Poly.eval p0 (x : Int) := by
      have hdiv_nn : 0 ≤ Poly.eval p0 (x : Int) / 2 := by omega
      have hto := Int.toNat_of_nonneg hdiv_nn
      change ((Poly.eval p0 (x : Int) / 2).toNat : Int) * 2 = Poly.eval p0 (x : Int)
      rw [hto]; omega
    refine ⟨y, ?_⟩
    have hp1' : Poly.eval p1 (x : Int) = -2 := by rw [← Poly.eval_trim, hp1]; simp [Poly.eval]
    have hrest' := BivPoly.eval_allZero rest hrest (x : Int) (y : Int)
    simp only [BivPoly.eval, hp1', hrest']; omega
  | [] | [_] => simp [bivDiv2SatAux] at h

/-- Also handle `p0(x) = x * (x - 1)`-like polynomials that are non-negative for `x ≥ 1` and `0` at `x = 0`. -/
private def bivDiv2SatShiftAux : BivPoly → Bool
  | p0 :: p1 :: rest =>
    (Poly.trim p1 == [-2]) && BivPoly.allZero rest &&
    (decide (0 ≤ Poly.eval p0 0)) && p0.shiftX.allNonNegNat &&
    (Poly.eval p0 0 % 2 == 0) && (Poly.eval p0 1 % 2 == 0)
  | _ => false

private theorem bivDiv2SatShiftAux_sound (d : BivPoly) (h : bivDiv2SatShiftAux d = true) (x : Nat) :
    ∃ y : Nat, BivPoly.eval d (x : Int) (y : Int) = 0 := by
  match d with
  | p0 :: p1 :: rest =>
    simp only [bivDiv2SatShiftAux, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp1, hrest⟩, h0nn⟩, hs1nn⟩, he0⟩, he1⟩
    have hnonneg : 0 ≤ Poly.eval p0 (x : Int) := by
      cases x with
      | zero => exact h0nn
      | succ x' =>
        have := Poly.eval_nonneg_of_allNonNegNat p0.shiftX hs1nn x'
        rw [Poly.eval_shiftX] at this
        have hc : (x' : Int) + 1 = ((x' + 1 : Nat) : Int) := by omega
        rw [hc] at this; exact this
    have heven : Poly.eval p0 (x : Int) % 2 = 0 := by
      have hm := poly_eval_mod2 p0 (x : Int)
      have hx : (x : Int) % 2 = 0 ∨ (x : Int) % 2 = 1 := by omega
      rcases hx with h0 | h1
      · rw [h0, he0] at hm; exact hm
      · rw [h1, he1] at hm; exact hm
    let y : Nat := (Poly.eval p0 (x : Int) / 2).toNat
    have hy : (y : Int) * 2 = Poly.eval p0 (x : Int) := by
      have hdiv_nn : 0 ≤ Poly.eval p0 (x : Int) / 2 := by omega
      have hto := Int.toNat_of_nonneg hdiv_nn
      change ((Poly.eval p0 (x : Int) / 2).toNat : Int) * 2 = Poly.eval p0 (x : Int)
      rw [hto]; omega
    refine ⟨y, ?_⟩
    have hp1' : Poly.eval p1 (x : Int) = -2 := by rw [← Poly.eval_trim, hp1]; simp [Poly.eval]
    have hrest' := BivPoly.eval_allZero rest hrest (x : Int) (y : Int)
    simp only [BivPoly.eval, hp1', hrest']; omega
  | [] | [_] => simp [bivDiv2SatShiftAux] at h

private def witnessTerms1 : List (Term 1) :=
  [ .zero
  , .succ .zero
  , .var 0
  , .var 1
  , .succ (.var 0)
  , .succ (.var 1)
  , .add (.var 0) (.var 1)
  , .mul (.var 0) (.var 1)
  ]

/-- Refutes `¬∃y1. a = b` and `∃y1. ¬∃y2. a = b` by finding a universal parametric witness. -/
def verdictParamWitness : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    let d1 := BivPoly.sub a.toBivPoly b.toBivPoly
    let d2 := BivPoly.sub b.toBivPoly a.toBivPoly
    if witnessTerms0.any (fun r => polyEqIdent (substY1Term0 r a) (substY1Term0 r b)) ||
       bivDiv2SatAux d1 || bivDiv2SatAux d2 ||
       bivDiv2SatShiftAux d1 || bivDiv2SatShiftAux d2 then
      .unsat
    else .unknown
  | .ex (.not (.ex (.eq a b))) =>
    if witnessTerms1.any (fun r =>
        BivPoly.allZero (BivPoly.sub (a.substY2 r).toBivPoly (b.substY2 r).toBivPoly)) then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictParamWitness_sound (φ : Formula 0) : (verdictParamWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) =>
    simp only [verdictParamWitness]
    split
    · rename_i h
      simp only [Bool.or_eq_true, List.any_eq_true] at h
      intro m hm
      rcases h with (((⟨r, _, hr⟩ | h1) | h2) | h3) | h4
      · refine hm ⟨r.eval (fun _ => m), ?_⟩
        have heq := polyEqIdent_sound _ _ hr m
        rw [eval_substY1Term0, eval_substY1Term0] at heq
        exact heq
      · obtain ⟨y, hy⟩ := bivDiv2SatAux_sound _ h1 m
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
        exact hm ⟨y, by simp only [Formula.eval]; omega⟩
      · obtain ⟨y, hy⟩ := bivDiv2SatAux_sound _ h2 m
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
        exact hm ⟨y, by simp only [Formula.eval]; omega⟩
      · obtain ⟨y, hy⟩ := bivDiv2SatShiftAux_sound _ h3 m
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
        exact hm ⟨y, by simp only [Formula.eval]; omega⟩
      · obtain ⟨y, hy⟩ := bivDiv2SatShiftAux_sound _ h4 m
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
        exact hm ⟨y, by simp only [Formula.eval]; omega⟩
    · trivial
  | .ex (.not (.ex (.eq a b))) =>
    simp only [verdictParamWitness]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨r, _, hr⟩ := h
      intro m ⟨y1, hnot⟩
      refine hnot ⟨r.eval (extendEnv y1 (fun _ => m)), ?_⟩
      have hz := BivPoly.eval_allZero _ hr (m : Int) (y1 : Int)
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
          Term.eval_substY2, Term.eval_substY2] at hz
      simp only [Formula.eval]; omega
    · trivial
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _))) =>
    trivial

def paramWitnessDecider : Decider := ⟨verdictParamWitness, verdictParamWitness_sound⟩

/-! ## 3c. `exForallEq2Decider`: `∃y1. ¬∃y2. ¬(a = b)` with `y2 = 2` instantiation -/

/-- Extends `exForallEqBoundDecider` by also checking `y2 = 2` (and differences with `y2 = 0, 1`),
    returning `.unsat` when `y2 ∈ {0, 1, 2}` already refutes `∀y2. a = b` for all `x, y1`. -/
def verdictExForallEq2 : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.eq a b)))) =>
    let a0 := (a.substY2 .zero).toBivPoly
    let b0 := (b.substY2 .zero).toBivPoly
    let d0 := BivPoly.sub a0 b0
    let a1 := (a.substY2 (.succ .zero)).toBivPoly
    let b1 := (b.substY2 (.succ .zero)).toBivPoly
    let d1 := BivPoly.sub a1 b1
    let a2 := (a.substY2 (.succ (.succ .zero))).toBivPoly
    let b2 := (b.substY2 (.succ (.succ .zero))).toBivPoly
    let d2 := BivPoly.sub a2 b2; let nd2 := BivPoly.sub b2 a2
    let d20 := BivPoly.sub d2 d0; let nd20 := BivPoly.sub d0 d2
    let d21 := BivPoly.sub d2 d1; let nd21 := BivPoly.sub d1 d2
    if bivDiffUnsat4 d2 nd2 || bivDiffUnsat4 d20 nd20 || bivDiffUnsat4 d21 nd21 then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictExForallEq2_sound (φ : Formula 0) : (verdictExForallEq2 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.eq a b)))) =>
    simp only [verdictExForallEq2]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro m ⟨y1, hy1⟩
      have hAt : ∀ c : Nat, a.eval (extendEnv c (extendEnv y1 (fun _ => m))) =
          b.eval (extendEnv c (extendEnv y1 (fun _ => m))) := fun c =>
        Classical.byContradiction fun hne => hy1 ⟨c, hne⟩
      have he0 : BivPoly.eval (BivPoly.sub (a.substY2 .zero).toBivPoly (b.substY2 .zero).toBivPoly) (m : Int) (y1 : Int) = 0 := by
        simp only [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_substY2, Term.eval, hAt 0]; omega
      have he1 : BivPoly.eval (BivPoly.sub (a.substY2 (.succ .zero)).toBivPoly (b.substY2 (.succ .zero)).toBivPoly) (m : Int) (y1 : Int) = 0 := by
        simp only [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_substY2, Term.eval, Nat.zero_add, hAt 1]; omega
      have he2 : BivPoly.eval (BivPoly.sub (a.substY2 (.succ (.succ .zero))).toBivPoly (b.substY2 (.succ (.succ .zero))).toBivPoly) (m : Int) (y1 : Int) = 0 := by
        simp only [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_substY2, Term.eval, Nat.zero_add, hAt (1 + 1)]; omega
      have hneg : ∀ (p q : BivPoly),
          BivPoly.eval (BivPoly.sub q p) (m : Int) (y1 : Int) = -BivPoly.eval (BivPoly.sub p q) (m : Int) (y1 : Int) := by
        intro p q; simp only [BivPoly.eval_sub]; omega
      rcases h with (h2 | h20) | h21
      · exact bivDiffUnsat4_sound _ _ h2 m y1 (hneg _ _) he2
      · have hne := bivDiffUnsat4_sound _ _ h20 m y1 (hneg _ _)
        rw [BivPoly.eval_sub, he2, he0] at hne; omega
      · have hne := bivDiffUnsat4_sound _ _ h21 m y1 (hneg _ _)
        rw [BivPoly.eval_sub, he2, he1] at hne; omega
    · trivial
  | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex _)))) =>
    trivial

def exForallEq2Decider : Decider := ⟨verdictExForallEq2, verdictExForallEq2_sound⟩

/-! ## 4. Trivariate Positivity & `y ∈ {0, ≥ 1}` Split (`exExPosDecider`) -/

/-- Trivariate polynomial in `(x, y1, y2)` represented as `List BivPoly` (coefficients of `y2^j`). -/
abbrev TriPoly := List BivPoly

private def TriPoly.eval (tp : TriPoly) (x y1 y2 : Int) : Int :=
  match tp with
  | [] => 0
  | bp :: rest => BivPoly.eval bp x y1 + y2 * TriPoly.eval rest x y1 y2

private def TriPoly.add : TriPoly → TriPoly → TriPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => BivPoly.add a b :: TriPoly.add as bs

private theorem TriPoly.eval_add (p q : TriPoly) (x y1 y2 : Int) :
    TriPoly.eval (TriPoly.add p q) x y1 y2 = TriPoly.eval p x y1 y2 + TriPoly.eval q x y1 y2 := by
  induction p generalizing q with
  | nil => simp [TriPoly.add, TriPoly.eval]
  | cons a as ih =>
    cases q with
    | nil => simp [TriPoly.add, TriPoly.eval]
    | cons b bs =>
      simp only [TriPoly.add, TriPoly.eval, BivPoly.eval_add, ih, Int.mul_add]; omega

private def TriPoly.neg (tp : TriPoly) : TriPoly := tp.map BivPoly.neg

private theorem TriPoly.eval_neg (tp : TriPoly) (x y1 y2 : Int) :
    TriPoly.eval (TriPoly.neg tp) x y1 y2 = -TriPoly.eval tp x y1 y2 := by
  induction tp with
  | nil => rfl
  | cons a as ih =>
    simp only [TriPoly.neg, List.map_cons, TriPoly.eval, BivPoly.eval_neg]
    have hih : TriPoly.eval (as.map BivPoly.neg) x y1 y2 = -TriPoly.eval as x y1 y2 := ih
    rw [hih, Int.mul_neg]; omega

private def TriPoly.sub (p q : TriPoly) : TriPoly := TriPoly.add p (TriPoly.neg q)

private theorem TriPoly.eval_sub (p q : TriPoly) (x y1 y2 : Int) :
    TriPoly.eval (TriPoly.sub p q) x y1 y2 = TriPoly.eval p x y1 y2 - TriPoly.eval q x y1 y2 := by
  rw [TriPoly.sub, TriPoly.eval_add, TriPoly.eval_neg]; omega

private def TriPoly.scaleBiv (c : BivPoly) (tp : TriPoly) : TriPoly :=
  tp.map (BivPoly.mul c)

private theorem TriPoly.eval_scaleBiv (c : BivPoly) (tp : TriPoly) (x y1 y2 : Int) :
    TriPoly.eval (TriPoly.scaleBiv c tp) x y1 y2 = BivPoly.eval c x y1 * TriPoly.eval tp x y1 y2 := by
  induction tp with
  | nil => simp [TriPoly.scaleBiv, TriPoly.eval]
  | cons a as ih =>
    simp only [TriPoly.scaleBiv, List.map_cons, TriPoly.eval, BivPoly.eval_mul]
    have hih : TriPoly.eval (as.map (BivPoly.mul c)) x y1 y2 = BivPoly.eval c x y1 * TriPoly.eval as x y1 y2 := ih
    rw [hih, Int.mul_add, ← Int.mul_assoc, Int.mul_comm y2 (BivPoly.eval c x y1), Int.mul_assoc]

private def TriPoly.mul : TriPoly → TriPoly → TriPoly
  | [], _ => []
  | a :: as, q => TriPoly.add (TriPoly.scaleBiv a q) ([] :: TriPoly.mul as q)

private theorem TriPoly.eval_mul (p q : TriPoly) (x y1 y2 : Int) :
    TriPoly.eval (TriPoly.mul p q) x y1 y2 = TriPoly.eval p x y1 y2 * TriPoly.eval q x y1 y2 := by
  induction p with
  | nil => simp [TriPoly.mul, TriPoly.eval]
  | cons a as ih =>
    simp only [TriPoly.mul, TriPoly.eval_add, TriPoly.eval_scaleBiv, TriPoly.eval, BivPoly.eval,
      Int.zero_add, ih]
    rw [Int.add_mul, Int.mul_assoc]

private def Term.toTriPoly : Term 2 → TriPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [[1]]]            -- y2
  | .var ⟨1, _⟩ => [[[], [1]]]            -- y1
  | .var ⟨2, _⟩ => [[[0, 1]]]             -- x
  | .succ s => TriPoly.add (Term.toTriPoly s) [[[1]]]
  | .add a b => TriPoly.add (Term.toTriPoly a) (Term.toTriPoly b)
  | .mul a b => TriPoly.mul (Term.toTriPoly a) (Term.toTriPoly b)

private theorem Term.eval_toTriPoly (t : Term 2) (x y1 y2 : Nat) :
    TriPoly.eval (Term.toTriPoly t) (x : Int) (y1 : Int) (y2 : Int) =
      (t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => simp [Term.toTriPoly, TriPoly.eval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1, _ => simp [Term.toTriPoly, TriPoly.eval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 2, _ => simp [Term.toTriPoly, TriPoly.eval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ s ih =>
    simp only [Term.toTriPoly, TriPoly.eval_add, ih, TriPoly.eval, BivPoly.eval, Poly.eval, Term.eval]
    omega
  | add a b iha ihb =>
    simp only [Term.toTriPoly, TriPoly.eval_add, iha, ihb, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [Term.toTriPoly, TriPoly.eval_mul, iha, ihb, Term.eval, Int.natCast_mul]

private def TriPoly.allNonNegNat (tp : TriPoly) : Bool :=
  tp.all BivPoly.allNonNegNat

private theorem TriPoly.eval_nonneg_of_allNonNegNat (tp : TriPoly) (h : tp.allNonNegNat = true)
    (x y1 y2 : Nat) : 0 ≤ TriPoly.eval tp (x : Int) (y1 : Int) (y2 : Int) := by
  induction tp with
  | nil => simp [TriPoly.eval]
  | cons bp rest ih =>
    simp only [TriPoly.allNonNegNat, List.all_cons, Bool.and_eq_true] at h
    simp only [TriPoly.eval]
    have h1 := BivPoly.eval_nonneg_of_allNonNegNat bp h.1 x y1
    have h2 := ih h.2
    have h3 : (0 : Int) ≤ (y2 : Int) * TriPoly.eval rest (x : Int) (y1 : Int) (y2 : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y2) h2
    omega

private def TriPoly.isStrictlyPosNat : TriPoly → Bool
  | [] => false
  | bp :: rest => bp.isStrictlyPosNat && TriPoly.allNonNegNat rest

private theorem TriPoly.eval_pos_of_isStrictlyPosNat (tp : TriPoly) (h : tp.isStrictlyPosNat = true)
    (x y1 y2 : Nat) : 0 < TriPoly.eval tp (x : Int) (y1 : Int) (y2 : Int) := by
  cases tp with
  | nil => simp [TriPoly.isStrictlyPosNat] at h
  | cons bp rest =>
    simp only [TriPoly.isStrictlyPosNat, Bool.and_eq_true] at h
    simp only [TriPoly.eval]
    have h1 := BivPoly.eval_pos_of_isStrictlyPosNat bp h.1 x y1
    have h2 := TriPoly.eval_nonneg_of_allNonNegNat rest h.2 x y1 y2
    have h3 : (0 : Int) ≤ (y2 : Int) * TriPoly.eval rest (x : Int) (y1 : Int) (y2 : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg y2) h2
    omega

/-- Shift all 3 variables `(x, y1, y2)` by `(+0, +1, +1)` inside a `Term 2`. -/
private def Term.shiftY1Y2 : Term 2 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .succ (.var 0)
  | .var ⟨1, _⟩ => .succ (.var 1)
  | .var ⟨2, _⟩ => .var 2
  | .succ s => .succ s.shiftY1Y2
  | .add a b => .add a.shiftY1Y2 b.shiftY1Y2
  | .mul a b => .mul a.shiftY1Y2 b.shiftY1Y2

private theorem Term.eval_shiftY1Y2 (t : Term 2) (x y1 y2 : Nat) :
    t.shiftY1Y2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      t.eval (extendEnv (y2 + 1) (extendEnv (y1 + 1) (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  | succ s ih => simp [Term.shiftY1Y2, Term.eval, ih]
  | add a b iha ihb => simp [Term.shiftY1Y2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.shiftY1Y2, Term.eval, iha, ihb]

/-- Refutes `∃y1 y2. a = b` by splitting `y1 = 0`, `y2 = 0`, and `y1 ≥ 1 ∧ y2 ≥ 1`
    (checking `TriPoly.isStrictlyPosNat` on `a - b` or `b - a`). -/
def verdictExExPos : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) =>
    let y1z := eqBivGridUnsat 2 (a.substY1 0) (b.substY1 0)
    let y2z := eqBivGridUnsat 2 (a.substY2 .zero) (b.substY2 .zero)
    let ta := a.shiftY1Y2.toTriPoly
    let tb := b.shiftY1Y2.toTriPoly
    let pos := (TriPoly.sub ta tb).isStrictlyPosNat || (TriPoly.sub tb ta).isStrictlyPosNat
    if (TriPoly.sub a.toTriPoly b.toTriPoly).isStrictlyPosNat ||
       (TriPoly.sub b.toTriPoly a.toTriPoly).isStrictlyPosNat ||
       (y1z && y2z && pos) then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictExExPos_sound (φ : Formula 0) : (verdictExExPos φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [verdictExExPos]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro m ⟨y1, y2, hy⟩
      simp only [Formula.eval] at hy
      rcases h with (h1 | h2) | ⟨⟨hy1z, hy2z⟩, hpos⟩
      · have hp := TriPoly.eval_pos_of_isStrictlyPosNat _ h1 m y1 y2
        rw [TriPoly.eval_sub, Term.eval_toTriPoly, Term.eval_toTriPoly, hy] at hp; omega
      · have hp := TriPoly.eval_pos_of_isStrictlyPosNat _ h2 m y1 y2
        rw [TriPoly.eval_sub, Term.eval_toTriPoly, Term.eval_toTriPoly, hy] at hp; omega
      · cases y1 with
        | zero =>
          have hne := eqBivGridUnsat_sound 2 (a.substY1 0) (b.substY1 0) hy1z m y2
          rw [Term.eval_substY1, Term.eval_substY1] at hne
          exact hne hy
        | succ y1' =>
          cases y2 with
          | zero =>
            have hne := eqBivGridUnsat_sound 2 (a.substY2 .zero) (b.substY2 .zero) hy2z m (y1' + 1)
            rw [Term.eval_substY2, Term.eval_substY2] at hne
            exact hne hy
          | succ y2' =>
            rcases hpos with hp1 | hp2
            · have hp := TriPoly.eval_pos_of_isStrictlyPosNat _ hp1 m y1' y2'
              rw [TriPoly.eval_sub, Term.eval_toTriPoly, Term.eval_toTriPoly,
                  Term.eval_shiftY1Y2, Term.eval_shiftY1Y2, hy] at hp; omega
            · have hp := TriPoly.eval_pos_of_isStrictlyPosNat _ hp2 m y1' y2'
              rw [TriPoly.eval_sub, Term.eval_toTriPoly, Term.eval_toTriPoly,
                  Term.eval_shiftY1Y2, Term.eval_shiftY1Y2, hy] at hp; omega
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) =>
    trivial

def exExPosDecider : Decider := ⟨verdictExExPos, verdictExExPos_sound⟩

/-! ## 4b. `exExPosXSplitDecider`: `∃y1 y2. a = b` with `x = 0` / `x ≥ 1` + `y1, y2 ∈ {0, ≥ 1}` split -/

private def Term.shiftXY1Y2 : Term 2 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .succ (.var 0)
  | .var ⟨1, _⟩ => .succ (.var 1)
  | .var ⟨2, _⟩ => .succ (.var 2)
  | .succ s => .succ s.shiftXY1Y2
  | .add a b => .add a.shiftXY1Y2 b.shiftXY1Y2
  | .mul a b => .mul a.shiftXY1Y2 b.shiftXY1Y2

private theorem Term.eval_shiftXY1Y2 (t : Term 2) (x y1 y2 : Nat) :
    t.shiftXY1Y2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      t.eval (extendEnv (y2 + 1) (extendEnv (y1 + 1) (fun _ => x + 1))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  | succ s ih => simp [Term.shiftXY1Y2, Term.eval, ih]
  | add a b iha ihb => simp [Term.shiftXY1Y2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.shiftXY1Y2, Term.eval, iha, ihb]

/-- Refutes `∃y1 y2. a = b` by splitting `x = 0`, `y1 = 0`, `y2 = 0`, and `x ≥ 1 ∧ y1 ≥ 1 ∧ y2 ≥ 1`. -/
def verdictExExPosXSplit : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) =>
    let xz  := eqBivGridUnsat 2 (a.substX2 0) (b.substX2 0)
    let y1z := eqBivGridUnsat 2 (a.substY1 0) (b.substY1 0)
    let y2z := eqBivGridUnsat 2 (a.substY2 .zero) (b.substY2 .zero)
    let ta := a.shiftXY1Y2.toTriPoly
    let tb := b.shiftXY1Y2.toTriPoly
    let pos := (TriPoly.sub ta tb).isStrictlyPosNat || (TriPoly.sub tb ta).isStrictlyPosNat
    if xz && y1z && y2z && pos then .unsat else .unknown
  | _ => .unknown

theorem verdictExExPosXSplit_sound (φ : Formula 0) : (verdictExExPosXSplit φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [verdictExExPosXSplit]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨⟨⟨hxz, hy1z⟩, hy2z⟩, hpos⟩
      intro m ⟨y1, y2, hy⟩
      simp only [Formula.eval] at hy
      cases m with
      | zero =>
        have hne := eqBivGridUnsat_sound 2 (a.substX2 0) (b.substX2 0) hxz y1 y2
        rw [Term.eval_substX2, Term.eval_substX2] at hne
        exact hne hy
      | succ m' =>
        cases y1 with
        | zero =>
          have hne := eqBivGridUnsat_sound 2 (a.substY1 0) (b.substY1 0) hy1z (m' + 1) y2
          rw [Term.eval_substY1, Term.eval_substY1] at hne
          exact hne hy
        | succ y1' =>
          cases y2 with
          | zero =>
            have hne := eqBivGridUnsat_sound 2 (a.substY2 .zero) (b.substY2 .zero) hy2z (m' + 1) (y1' + 1)
            rw [Term.eval_substY2, Term.eval_substY2] at hne
            exact hne hy
          | succ y2' =>
            rcases hpos with hp1 | hp2
            · have hp := TriPoly.eval_pos_of_isStrictlyPosNat _ hp1 m' y1' y2'
              rw [TriPoly.eval_sub, Term.eval_toTriPoly, Term.eval_toTriPoly,
                  Term.eval_shiftXY1Y2, Term.eval_shiftXY1Y2, hy] at hp; omega
            · have hp := TriPoly.eval_pos_of_isStrictlyPosNat _ hp2 m' y1' y2'
              rw [TriPoly.eval_sub, Term.eval_toTriPoly, Term.eval_toTriPoly,
                  Term.eval_shiftXY1Y2, Term.eval_shiftXY1Y2, hy] at hp; omega
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) =>
    trivial

def exExPosXSplitDecider : Decider := ⟨verdictExExPosXSplit, verdictExExPosXSplit_sound⟩

/-! ## 5. Extended Conjunction & Negated-Conjunction Decider (`conjSubst2Decider`) -/

/-- Shift bound variable at index `k` by `+ 1` inside a `Term d`. -/
private def shiftVarAtTerm {d : Nat} (k : Nat) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == k then .succ (.var i) else .var i
  | .succ s => .succ (shiftVarAtTerm k s)
  | .add a b => .add (shiftVarAtTerm k a) (shiftVarAtTerm k b)
  | .mul a b => .mul (shiftVarAtTerm k a) (shiftVarAtTerm k b)

private def shiftEnvAt {d : Nat} (k : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == k then env i + 1 else env i

private theorem shiftEnvAt_extend {d : Nat} (k w : Nat) (env : Fin (d + 1) → Nat) :
    shiftEnvAt (k + 1) (extendEnv w env) = extendEnv w (shiftEnvAt k env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [shiftEnvAt, extendEnv]
  | succ j => simp [shiftEnvAt, extendEnv]

private theorem eval_shiftVarAtTerm {d : Nat} (k : Nat) (t : Term d) (env : Fin (d + 1) → Nat) :
    (shiftVarAtTerm k t).eval env = t.eval (shiftEnvAt k env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [shiftVarAtTerm]
    split
    · rename_i h; simp [Term.eval, shiftEnvAt, h]
    · rename_i h; simp [Term.eval, shiftEnvAt, h]
  | succ s ih => simp [shiftVarAtTerm, Term.eval, ih]
  | add a b iha ihb => simp [shiftVarAtTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [shiftVarAtTerm, Term.eval, iha, ihb]

private def shiftVarAtForm {d : Nat} (k : Nat) : Formula d → Formula d
  | .eq a b => .eq (shiftVarAtTerm k a) (shiftVarAtTerm k b)
  | .not f => .not (shiftVarAtForm k f)
  | .and a b => .and (shiftVarAtForm k a) (shiftVarAtForm k b)
  | .ex f => .ex (shiftVarAtForm (k + 1) f)

private theorem eval_shiftVarAtForm : {d : Nat} → (k : Nat) → (φ : Formula d) →
    (env : Fin (d + 1) → Nat) →
    ((shiftVarAtForm k φ).eval env ↔ φ.eval (shiftEnvAt k env))
  | _, k, .eq a b, env => by simp only [shiftVarAtForm, Formula.eval, eval_shiftVarAtTerm]
  | _, k, .not f, env => by simp only [shiftVarAtForm, Formula.eval]; exact not_congr (eval_shiftVarAtForm k f env)
  | _, k, .and a b, env => by
    simp only [shiftVarAtForm, Formula.eval]
    exact and_congr (eval_shiftVarAtForm k a env) (eval_shiftVarAtForm k b env)
  | _, k, .ex f, env => by
    simp only [shiftVarAtForm, Formula.eval]
    refine exists_congr fun w => ?_
    rw [← shiftEnvAt_extend]
    exact eval_shiftVarAtForm (k + 1) f (extendEnv w env)

private def isNeqZeroY1 : Formula 1 → Bool
  | .not (.eq .zero (.var ⟨0, _⟩)) => true
  | .not (.eq (.var ⟨0, _⟩) .zero) => true
  | _ => false

private theorem isNeqZeroY1_sound (φ : Formula 1) (h : isNeqZeroY1 φ = true) (y m : Nat)
    (hsat : φ.eval (extendEnv y (fun _ => m))) : y ≠ 0 := by
  match φ with
  | .not (.eq .zero (.var ⟨0, _⟩)) => intro hy; subst hy; exact hsat rfl
  | .not (.eq (.var ⟨0, _⟩) .zero) => intro hy; subst hy; exact hsat rfl
  | .eq _ _ | .and _ _ | .ex _
  | .not (.not _) | .not (.and _ _) | .not (.ex _)
  | .not (.eq .zero .zero) | .not (.eq .zero (.var ⟨1, _⟩)) | .not (.eq .zero (.succ _))
  | .not (.eq .zero (.add _ _)) | .not (.eq .zero (.mul _ _))
  | .not (.eq (.var ⟨0, _⟩) (.var _)) | .not (.eq (.var ⟨0, _⟩) (.succ _))
  | .not (.eq (.var ⟨0, _⟩) (.add _ _)) | .not (.eq (.var ⟨0, _⟩) (.mul _ _))
  | .not (.eq (.var ⟨1, _⟩) _) | .not (.eq (.succ _) _) | .not (.eq (.add _ _) _) | .not (.eq (.mul _ _) _) =>
    simp [isNeqZeroY1] at h

private def extractY1Eq (eqf : Formula 1) : Option (Term 0) :=
  match eqf with
  | .eq a b =>
    if a == .var 0 then b.toFreeOnly
    else if b == .var 0 then a.toFreeOnly
    else none
  | _ => none

private theorem extractY1Eq_sound (eqf : Formula 1) (r : Term 0) (h : extractY1Eq eqf = some r)
    (y m : Nat) : eqf.eval (extendEnv y (fun _ => m)) ↔ y = r.eval (fun _ => m) := by
  cases eqf with
  | eq a b =>
    simp only [extractY1Eq] at h
    split at h
    · rename_i ha; simp only [beq_iff_eq] at ha; subst ha
      have heq := Term.eval_toFreeOnly b r m (extendEnv y (fun _ => m)) rfl h
      simp only [Formula.eval, Term.eval, extendEnv, heq]
    · split at h
      · rename_i hb; simp only [beq_iff_eq] at hb; subst hb
        have heq := Term.eval_toFreeOnly a r m (extendEnv y (fun _ => m)) rfl h
        simp only [Formula.eval, Term.eval, extendEnv, heq, eq_comm]
      · simp at h
  | not _ | and _ _ | ex _ => simp [extractY1Eq] at h

private def notExAndVerdict (eqf other : Formula 1) : Verdict :=
  match extractY1Eq eqf with
  | some r =>
    let ψ := other.substBoundAt 0 (Nat.zero_le 0) r
    if fastUnsat ψ then .constSat
    else if fastUnsat (.not ψ) then .unsat
    else if evalExact 3 12 (fun _ => 0) ψ == .tfalse then .witness 0
    else if evalExact 3 12 (fun _ => 1) ψ == .tfalse then .witness 1
    else if evalExact 3 12 (fun _ => 2) ψ == .tfalse then .witness 2
    else .unknown
  | none => .unknown

private theorem notExAndVerdict_sound (eqf other : Formula 1) :
    (notExAndVerdict eqf other).Holds (.not (.ex (.and eqf other))) := by
  unfold notExAndVerdict
  cases hr : extractY1Eq eqf with
  | none => trivial
  | some r =>
    let ψ := other.substBoundAt 0 (Nat.zero_le 0) r
    have hiff : ∀ m, Sat (.not (.ex (.and eqf other))) m ↔ ¬ Sat ψ m := fun m => by
      constructor
      · intro hnot hsat
        apply hnot
        refine ⟨r.eval (fun _ => m), (extractY1Eq_sound eqf r hr _ m).mpr rfl, ?_⟩
        rw [Sat, Formula.eval_substBoundAt 0 (Nat.zero_le 0) r other (fun _ => m),
            insertEnvAt_zero] at hsat
        exact hsat
      · intro hnot ⟨y, heq, hoth⟩
        have hy := (extractY1Eq_sound eqf r hr y m).mp heq
        subst hy
        apply hnot
        rw [Sat, Formula.eval_substBoundAt 0 (Nat.zero_le 0) r other (fun _ => m),
            insertEnvAt_zero]
        exact hoth
    dsimp only
    split
    · rename_i hu
      intro m
      have h0 : Sat (.not (.ex (.and eqf other))) 0 := (hiff 0).mpr (fastUnsat_sound ψ hu 0)
      have hm : Sat (.not (.ex (.and eqf other))) m := (hiff m).mpr (fastUnsat_sound ψ hu m)
      exact ⟨fun _ => h0, fun _ => hm⟩
    split
    · rename_i hnu
      intro m hm
      exact fastUnsat_sound (.not ψ) hnu m ((hiff m).mp hm)
    split
    · rename_i h0
      simp only [beq_iff_eq] at h0
      exact (hiff 0).mpr ((evalExact_sound 3 12 ψ (fun _ => 0)).2 h0)
    split
    · rename_i h1
      simp only [beq_iff_eq] at h1
      exact (hiff 1).mpr ((evalExact_sound 3 12 ψ (fun _ => 1)).2 h1)
    split
    · rename_i h2
      simp only [beq_iff_eq] at h2
      exact (hiff 2).mpr ((evalExact_sound 3 12 ψ (fun _ => 2)).2 h2)
    trivial

private theorem eval_indep_of_not_usesVarAt {d : Nat} (k : Nat) (t : Term d)
    (h : t.usesVarAt k = false) (env1 env2 : Fin (d + 1) → Nat)
    (hagree : ∀ i : Fin (d + 1), i.val ≠ k → env1 i = env2 i) :
    t.eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.usesVarAt, beq_eq_false_iff_ne] at h
    exact hagree i h
  | succ s ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]

private def extractDefVar2 (idx : Nat) (hidx : idx < 3) (eqf : Formula 2) : Option (Term 2) :=
  match eqf with
  | .eq a b =>
    if a == .var ⟨idx, hidx⟩ && !b.usesVarAt idx then some b
    else if b == .var ⟨idx, hidx⟩ && !a.usesVarAt idx then some a
    else none
  | _ => none

/-- True if `eq1 ∧ eq2` defines `(y1, y2)` triangularly (so `∃y1 y2. eq1 ∧ eq2` is always true). -/
private def checkTriangular2 (eq1 eq2 : Formula 2) : Bool :=
  -- Case A: eq1 defines y2 without y1 (var 1), eq2 defines y1 without y1
  (match extractDefVar2 0 (by omega) eq1, extractDefVar2 1 (by omega) eq2 with
   | some t2, some _ => !t2.usesVarAt 1
   | _, _ => false) ||
  -- Case B: eq1 defines y1 without y2 (var 0), eq2 defines y2 without y2
  (match extractDefVar2 1 (by omega) eq1, extractDefVar2 0 (by omega) eq2 with
   | some t1, some _ => !t1.usesVarAt 0
   | _, _ => false)

private theorem checkTriangular2_sound (eq1 eq2 : Formula 2)
    (h : checkTriangular2 eq1 eq2 = true) (m : Nat) :
    ∃ y1 y2 : Nat, eq1.eval (extendEnv y2 (extendEnv y1 (fun _ => m))) ∧
                   eq2.eval (extendEnv y2 (extendEnv y1 (fun _ => m))) := by
  have extract_sound : ∀ (idx : Nat) (hidx : idx < 3) (f : Formula 2) (t : Term 2),
      extractDefVar2 idx hidx f = some t →
      t.usesVarAt idx = false ∧
      ∀ (env : Fin 3 → Nat), env ⟨idx, hidx⟩ = t.eval env → f.eval env := by
    intro idx hidx f t hf
    cases f with
    | eq a b =>
      simp only [extractDefVar2] at hf
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        injection hf with ht; subst ht
        refine ⟨hc.2, fun env he => ?_⟩
        simp only [Formula.eval, hc.1, Term.eval]; exact he
      · split at hf
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          injection hf with ht; subst ht
          refine ⟨hc.2, fun env he => ?_⟩
          simp only [Formula.eval, hc.1, Term.eval]; exact he.symm
        · simp at hf
    | not _ | and _ _ | ex _ => simp [extractDefVar2] at hf
  simp only [checkTriangular2, Bool.or_eq_true] at h
  rcases h with hA | hB
  · cases h1 : extractDefVar2 0 (by omega) eq1 with
    | none => simp [h1] at hA
    | some t2 =>
      cases h2 : extractDefVar2 1 (by omega) eq2 with
      | none => simp [h1, h2] at hA
      | some t1 =>
        simp only [h1, h2, Bool.not_eq_true'] at hA
        obtain ⟨ht2_0, heq1⟩ := extract_sound 0 (by omega) eq1 t2 h1
        obtain ⟨ht1_1, heq2⟩ := extract_sound 1 (by omega) eq2 t1 h2
        let y2 := t2.eval (extendEnv 0 (extendEnv 0 (fun _ => m)))
        let y1 := t1.eval (extendEnv y2 (extendEnv 0 (fun _ => m)))
        refine ⟨y1, y2, ?_, ?_⟩
        · apply heq1
          have h1' := eval_indep_of_not_usesVarAt 0 t2 ht2_0
            (extendEnv 0 (extendEnv 0 (fun _ => m))) (extendEnv y2 (extendEnv 0 (fun _ => m)))
            (fun ⟨i, hi⟩ hne => by match i, hi with | 0, _ => exact absurd rfl hne | 1, _ => rfl | 2, _ => rfl)
          have h2' := eval_indep_of_not_usesVarAt 1 t2 hA
            (extendEnv y2 (extendEnv 0 (fun _ => m))) (extendEnv y2 (extendEnv y1 (fun _ => m)))
            (fun ⟨i, hi⟩ hne => by match i, hi with | 0, _ => rfl | 1, _ => exact absurd rfl hne | 2, _ => rfl)
          show y2 = t2.eval (extendEnv y2 (extendEnv y1 (fun _ => m)))
          exact h1'.trans h2'
        · apply heq2
          have h1' := eval_indep_of_not_usesVarAt 1 t1 ht1_1
            (extendEnv y2 (extendEnv 0 (fun _ => m))) (extendEnv y2 (extendEnv y1 (fun _ => m)))
            (fun ⟨i, hi⟩ hne => by match i, hi with | 0, _ => rfl | 1, _ => exact absurd rfl hne | 2, _ => rfl)
          exact h1'
  · cases h1 : extractDefVar2 1 (by omega) eq1 with
    | none => simp [h1] at hB
    | some t1 =>
      cases h2 : extractDefVar2 0 (by omega) eq2 with
      | none => simp [h1, h2] at hB
      | some t2 =>
        simp only [h1, h2, Bool.not_eq_true'] at hB
        obtain ⟨ht1_1, heq1⟩ := extract_sound 1 (by omega) eq1 t1 h1
        obtain ⟨ht2_0, heq2⟩ := extract_sound 0 (by omega) eq2 t2 h2
        let y1 := t1.eval (extendEnv 0 (extendEnv 0 (fun _ => m)))
        let y2 := t2.eval (extendEnv 0 (extendEnv y1 (fun _ => m)))
        refine ⟨y1, y2, ?_, ?_⟩
        · apply heq1
          have h1' := eval_indep_of_not_usesVarAt 1 t1 ht1_1
            (extendEnv 0 (extendEnv 0 (fun _ => m))) (extendEnv 0 (extendEnv y1 (fun _ => m)))
            (fun ⟨i, hi⟩ hne => by match i, hi with | 0, _ => rfl | 1, _ => exact absurd rfl hne | 2, _ => rfl)
          have h2' := eval_indep_of_not_usesVarAt 0 t1 hB
            (extendEnv 0 (extendEnv y1 (fun _ => m))) (extendEnv y2 (extendEnv y1 (fun _ => m)))
            (fun ⟨i, hi⟩ hne => by match i, hi with | 0, _ => exact absurd rfl hne | 1, _ => rfl | 2, _ => rfl)
          show y1 = t1.eval (extendEnv y2 (extendEnv y1 (fun _ => m)))
          exact h1'.trans h2'
        · apply heq2
          have h1' := eval_indep_of_not_usesVarAt 0 t2 ht2_0
            (extendEnv 0 (extendEnv y1 (fun _ => m))) (extendEnv y2 (extendEnv y1 (fun _ => m)))
            (fun ⟨i, hi⟩ hne => by match i, hi with | 0, _ => exact absurd rfl hne | 1, _ => rfl | 2, _ => rfl)
          exact h1'

/-- Extended conjunction decider:
    1. `∃y1. (¬(0 = y1) ∧ ψ)` → shift `y1 := y1' + 1` and check `fastUnsat (.ex ψ')`.
    2. `¬∃y1. (y1 = r(x) ∧ ψ)` → substitute `y1 := r(x)` and return `.constSat`/`.unsat`/`.witness`.
    3. `¬∃y1 y2. (eq1 ∧ eq2)` → triangular definition check (`.unsat`). -/
def verdictConjSubst2 : Formula 0 → Verdict
  | .ex (.and a b) =>
    if (isNeqZeroY1 a && fastUnsat (.ex (shiftVarAtForm 0 b))) ||
       (isNeqZeroY1 b && fastUnsat (.ex (shiftVarAtForm 0 a))) then
      .unsat
    else .unknown
  | .not (.ex (.and a b)) =>
    match notExAndVerdict a b with
    | .unknown => notExAndVerdict b a
    | v => v
  | .not (.ex (.ex (.and a b))) =>
    if checkTriangular2 a b || checkTriangular2 b a then .unsat else .unknown
  | _ => .unknown

theorem verdictConjSubst2_sound (φ : Formula 0) : (verdictConjSubst2 φ).Holds φ := by
  match φ with
  | .ex (.and a b) =>
    simp only [verdictConjSubst2]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro m ⟨y, ha, hb⟩
      have go : ∀ (p q : Formula 1), isNeqZeroY1 p = true →
          fastUnsat (.ex (shiftVarAtForm 0 q)) = true →
          p.eval (extendEnv y (fun _ => m)) → q.eval (extendEnv y (fun _ => m)) → False := by
        intro p q hp hq hsp hsq
        have hne := isNeqZeroY1_sound p hp y m hsp
        obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        apply fastUnsat_sound (.ex (shiftVarAtForm 0 q)) hq m
        refine ⟨y', ?_⟩
        rw [eval_shiftVarAtForm 0 q (extendEnv y' (fun _ => m))]
        have henv : shiftEnvAt 0 (extendEnv y' (fun (_ : Fin 1) => m)) = extendEnv (y' + 1) (fun (_ : Fin 1) => m) := by
          funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
        rw [henv]; exact hsq
      rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact go a b hp hq ha hb
      · exact go b a hp hq hb ha
    · trivial
  | .not (.ex (.and a b)) =>
    simp only [verdictConjSubst2]
    have h1 := notExAndVerdict_sound a b
    have h2 := notExAndVerdict_sound b a
    have hswap : ∀ m, Sat (.not (.ex (.and b a))) m ↔ Sat (.not (.ex (.and a b))) m := fun m => by
      simp only [Sat, Formula.eval, and_comm]
    cases hv : notExAndVerdict a b with
    | unknown =>
      dsimp only
      cases hv2 : notExAndVerdict b a with
      | unknown => trivial
      | unsat => rw [hv2] at h2; intro m hm; exact h2 m ((hswap m).mpr hm)
      | constSat => rw [hv2] at h2; intro m; exact ⟨fun hm => (hswap 0).mp ((h2 m).1 ((hswap m).mpr hm)), fun h0 => (hswap m).mp ((h2 m).2 ((hswap 0).mpr h0))⟩
      | witness w => rw [hv2] at h2; exact (hswap w).mp h2
      | allLe k => rw [hv2] at h2; intro m hm; exact h2 m ((hswap m).mpr hm)
      | notUnique opt =>
        rw [hv2] at h2
        rcases h2 with ⟨hnu, hw⟩
        exact ⟨fun ⟨m, hm, hu⟩ => hnu ⟨m, (hswap m).mpr hm, fun m' hm' => hu m' ((hswap m').mp hm')⟩,
               fun w hopt => (hswap w).mp (hw w hopt)⟩
    | unsat | constSat | witness _ | allLe _ | notUnique _ =>
      rw [hv] at h1; exact h1
  | .not (.ex (.ex (.and a b))) =>
    simp only [verdictConjSubst2]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro m hm
      rcases h with h1 | h2
      · obtain ⟨y1, y2, ha, hb⟩ := checkTriangular2_sound a b h1 m
        exact hm ⟨y1, y2, ha, hb⟩
      · obtain ⟨y1, y2, hb, ha⟩ := checkTriangular2_sound b a h2 m
        exact hm ⟨y1, y2, ha, hb⟩
    · trivial
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _)))
  | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _) =>
    trivial

def conjSubst2Decider : Decider := ⟨verdictConjSubst2, verdictConjSubst2_sound⟩

/-! ## 6. `notExExParamWitnessDecider` & `forallExDiv2DomDecider` & `exNotExExGridDomDecider` -/

private def bivAlwaysSat2 (a b : Term 1) : Bool :=
  let d1 := BivPoly.sub a.toBivPoly b.toBivPoly
  let d2 := BivPoly.sub b.toBivPoly a.toBivPoly
  witnessTerms0.any (fun r => polyEqIdent (substY1Term0 r a) (substY1Term0 r b)) ||
  bivDiv2SatAux d1 || bivDiv2SatAux d2 ||
  bivDiv2SatShiftAux d1 || bivDiv2SatShiftAux d2

private theorem bivAlwaysSat2_sound (a b : Term 1) (h : bivAlwaysSat2 a b = true) (x : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  simp only [bivAlwaysSat2, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (((⟨r, _, hr⟩ | h1) | h2) | h3) | h4
  · refine ⟨r.eval (fun _ => x), ?_⟩
    have heq := polyEqIdent_sound _ _ hr x
    rw [eval_substY1Term0, eval_substY1Term0] at heq
    exact heq
  · obtain ⟨y, hy⟩ := bivDiv2SatAux_sound _ h1 x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    exact ⟨y, by omega⟩
  · obtain ⟨y, hy⟩ := bivDiv2SatAux_sound _ h2 x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    exact ⟨y, by omega⟩
  · obtain ⟨y, hy⟩ := bivDiv2SatShiftAux_sound _ h3 x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    exact ⟨y, by omega⟩
  · obtain ⟨y, hy⟩ := bivDiv2SatShiftAux_sound _ h4 x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    exact ⟨y, by omega⟩

private def y1ChoiceTerms : List (Term 1) :=
  [ .zero
  , .succ .zero
  , .var 1
  , .succ (.var 1)
  , .mul (.var 1) (.var 1)
  , .succ (.mul (.var 1) (.var 1))
  ]

private theorem y1ChoiceTerms_indep (r : Term 1) (hr : r ∈ y1ChoiceTerms) (m u : Nat) :
    r.eval (extendEnv u (fun _ => m)) = r.eval (extendEnv 0 (fun _ => m)) := by
  simp only [y1ChoiceTerms, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Refutes `¬∃y1 y2. a = b` by choosing `y1 := r(x)` and finding a universal `y2` witness. -/
def verdictNotExExParamWitness : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    if y1ChoiceTerms.any fun r => bivAlwaysSat2 (a.substY1Term r) (b.substY1Term r) then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictNotExExParamWitness_sound (φ : Formula 0) :
    (verdictNotExExParamWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExExParamWitness]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨r, hrmem, hr⟩ := h
      intro m hm
      obtain ⟨y2, hy2⟩ := bivAlwaysSat2_sound _ _ hr m
      rw [Term.eval_substY1Term r a m y2 (y1ChoiceTerms_indep r hrmem m),
          Term.eval_substY1Term r b m y2 (y1ChoiceTerms_indep r hrmem m)] at hy2
      exact hm ⟨r.eval (extendEnv 0 (fun _ => m)), y2, hy2⟩
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExExParamWitnessDecider : Decider :=
  ⟨verdictNotExExParamWitness, verdictNotExExParamWitness_sound⟩

/-- Small-`x` witness decider for `¬∃y1. ¬∃y2. a = b` (`c ∈ {0, 1, 2}`) via `bivAlwaysSat2`. -/
def verdictForallExDiv2Dom : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if bivAlwaysSat2 (a.substX2 0) (b.substX2 0) then .witness 0
    else if bivAlwaysSat2 (a.substX2 1) (b.substX2 1) then .witness 1
    else if bivAlwaysSat2 (a.substX2 2) (b.substX2 2) then .witness 2
    else .unknown
  | _ => .unknown

theorem verdictForallExDiv2Dom_sound (φ : Formula 0) :
    (verdictForallExDiv2Dom φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    have satAt : ∀ c : Nat, bivAlwaysSat2 (a.substX2 c) (b.substX2 c) = true →
        Sat (.not (.ex (.not (.ex (.eq a b))))) c := by
      intro c hc ⟨y1, hnot⟩
      obtain ⟨y2, hy2⟩ := bivAlwaysSat2_sound _ _ hc y1
      rw [Term.eval_substX2, Term.eval_substX2] at hy2
      exact hnot ⟨y2, hy2⟩
    simp only [verdictForallExDiv2Dom]
    split; · exact satAt 0 ‹_›
    split; · exact satAt 1 ‹_›
    split; · exact satAt 2 ‹_›
    trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    trivial

def forallExDiv2DomDecider : Decider :=
  ⟨verdictForallExDiv2Dom, verdictForallExDiv2Dom_sound⟩

private def substXY1_4 (cx cy1 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => .var 1
  | .var ⟨2, _⟩ => Term.numeralAt 1 cy1
  | .var ⟨3, _⟩ => Term.numeralAt 1 cx
  | .succ t => .succ (substXY1_4 cx cy1 t)
  | .add a b => .add (substXY1_4 cx cy1 a) (substXY1_4 cx cy1 b)
  | .mul a b => .mul (substXY1_4 cx cy1 a) (substXY1_4 cx cy1 b)

private theorem eval_substXY1_4 (cx cy1 : Nat) (t : Term 3) (y2 y3 : Nat) :
    (substXY1_4 cx cy1 t).eval (extendEnv y3 (fun _ => y2)) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv cy1 (fun _ => cx)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => simp [substXY1_4, Term.eval_numeralAt, Term.eval, extendEnv]
    | 3, _ => simp [substXY1_4, Term.eval_numeralAt, Term.eval, extendEnv]
  | succ s ih => simp [substXY1_4, Term.eval, ih]
  | add a b iha ihb => simp [substXY1_4, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXY1_4, Term.eval, iha, ihb]

private def gridPairs4 : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2)]

/-- Small-`x` witness decider for `∃y1. ¬∃y2 y3. a = b` via `eqBivGridUnsat 2`. -/
def verdictExNotExExGridDom : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    match gridPairs4.find? fun (cx, cy1) =>
        eqBivGridUnsat 2 (substXY1_4 cx cy1 a) (substXY1_4 cx cy1 b) with
    | some (cx, _) => .witness cx
    | none => .unknown
  | _ => .unknown

theorem verdictExNotExExGridDom_sound (φ : Formula 0) :
    (verdictExNotExExGridDom φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    simp only [verdictExNotExExGridDom]
    cases hfind : gridPairs4.find? (fun p => eqBivGridUnsat 2 (substXY1_4 p.1 p.2 a) (substXY1_4 p.1 p.2 b)) with
    | none => trivial
    | some p =>
      rcases p with ⟨cx, cy1⟩
      have hsat := List.find?_some hfind
      dsimp only at hsat
      refine ⟨cy1, ?_⟩
      rintro ⟨y2, y3, hy⟩
      have hne := eqBivGridUnsat_sound 2 (substXY1_4 cx cy1 a) (substXY1_4 cx cy1 b) hsat y2 y3
      rw [eval_substXY1_4, eval_substXY1_4] at hne
      exact hne hy
  | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _))))
  | .ex (.not (.ex (.ex (.ex _)))) =>
    trivial

def exNotExExGridDomDecider : Decider :=
  ⟨verdictExNotExExGridDom, verdictExNotExExGridDom_sound⟩

/-! ## 7. `standardDecidersV4` -/

/-- V4 standard pipeline: adds quantified substitution & `x≠0`/`y1≠0`/triangular conjunction
    deciders, parametric witnesses & counterexamples, grid domination, `y2=2` instantiation,
    and trivariate positivity on top of `V3`. -/
def standardDecidersV4 (exBound k : Nat) : List Decider :=
  [ freeVarDecider
  , evalDecider 2 3
  , polyQFDecider
  , pnfDecider
  , univInstDecider
  , innerExTautDecider
  , conjDecider k
  , conjSubstDecider
  , conjSubst2Decider
  , diophDecider k
  , unitSuccDecider
  , bivModDecider
  , multiVarModDecider
  , notExAddBoundDecider k
  , exBivBoundDecider k
  , higherDecider
  , higherExtDecider
  , forallExUnsatDecider
  , forallExBoundDecider k
  , exNotExDecider
  , paramWitnessDecider
  , notExExParamWitnessDecider
  , notExNotExParamDecider
  , notExExDom2Decider
  , notExExGridDecider 3
  , forallExDom2Decider
  , forallExDiv2DomDecider
  , exForallEqBoundDecider k
  , exForallEq2Decider
  , exNotExExDomDecider
  , exNotExExGridDomDecider
  , exExPosDecider
  , exExPosXSplitDecider
  , polyPosDecider
  , evalDecider exBound k
  , evalExactDecider 3 12 k
  ]

end RayoFOA
