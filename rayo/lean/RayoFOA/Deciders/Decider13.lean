import RayoFOA.Deciders.All12

/-!
# Size-13 Deciders (`Decider13`)

Adds four targeted, sound, kernel-decidable passes on top of `decideAll12`:
1. `decideEqOne`: `1 = t` unit-product unsat / `x = 1` bound for `∃... (1 = t)`.
2. `decideExAndElim`: eliminates `x = S(y1)` and `0 ≠ y1` in `∃y1. (c1 ∧ c2)` and
   delegates back to `decideAll12`.
3. `decideExAllAllNeq13`: expanded surjectivity refutation for `∃y1. ∀y2. ∀y3. a ≠ b`.
4. `decideExAllEx13`: expanded growth/small-`y2` refutation for `∃y1. ∀y2. ∃y3. a = b`.
-/

namespace RayoFOA

/-! ## 1. Unit-product / `1 = t` decider -/

/-- Variable indices forced to equal `1` whenever `t.eval env = 1` (from top-level `mul`). -/
def termForcedOneVars {d : Nat} : Term d → List Nat
  | .var i   => [i.val]
  | .mul a b => termForcedOneVars a ++ termForcedOneVars b
  | _        => []

theorem termForcedOneVars_sound {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat)
    (h1 : t.eval env = 1) :
    ∀ i : Fin (d + 1), i.val ∈ termForcedOneVars t → env i = 1 := by
  induction t with
  | zero => simp [termForcedOneVars]
  | var j =>
    intro i hi
    simp only [termForcedOneVars, List.mem_singleton] at hi
    have hij : i = j := Fin.ext hi
    subst hij
    simpa [Term.eval] using h1
  | succ _ => simp [termForcedOneVars]
  | add _ _ => simp [termForcedOneVars]
  | mul a b iha ihb =>
    intro i hi
    simp only [Term.eval] at h1
    have hab : a.eval env = 1 ∧ b.eval env = 1 := by
      cases ha : a.eval env with
      | zero => rw [ha] at h1; simp at h1
      | succ a' =>
        cases hb : b.eval env with
        | zero => rw [hb] at h1; simp at h1
        | succ b' =>
          rw [ha, hb] at h1
          cases a' with
          | zero => cases b' with | zero => exact ⟨rfl, rfl⟩ | succ _ => simp at h1
          | succ a'' =>
            simp [Nat.mul_add, Nat.add_mul] at h1; omega
    simp only [termForcedOneVars, List.mem_append] at hi
    rcases hi with ha | hb
    · exact iha hab.1 i ha
    · exact ihb hab.2 i hb

/-- Lower bound on `t.eval env` assuming `env i ≥ 1` for all `i.val ∈ ones`. -/
def termMinWithOnes {d : Nat} (ones : List Nat) : Term d → Nat
  | .zero    => 0
  | .var i   => if ones.contains i.val then 1 else 0
  | .succ u  => 1 + termMinWithOnes ones u
  | .add a b => termMinWithOnes ones a + termMinWithOnes ones b
  | .mul a b => termMinWithOnes ones a * termMinWithOnes ones b

theorem termMinWithOnes_le {d : Nat} (ones : List Nat) (t : Term d) (env : Fin (d + 1) → Nat)
    (hones : ∀ i : Fin (d + 1), i.val ∈ ones → 1 ≤ env i) :
    termMinWithOnes ones t ≤ t.eval env := by
  induction t with
  | zero => simp [termMinWithOnes, Term.eval]
  | var i =>
    simp only [termMinWithOnes, Term.eval]
    cases hc : ones.contains i.val with
    | false => exact Nat.zero_le _
    | true =>
      have hmem : i.val ∈ ones := by simpa [List.contains_iff_mem] using hc
      exact hones i hmem
  | succ u ih =>
    simp only [termMinWithOnes, Term.eval]; omega
  | add a b iha ihb =>
    simp only [termMinWithOnes, Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termMinWithOnes, Term.eval]
    exact Nat.mul_le_mul iha ihb

/-- Check if `t = 1` is unsatisfiable over `ℕ` via forced-1 factors or `a + a * c` patterns. -/
def termEqOneUnsat {d : Nat} (t : Term d) : Bool :=
  let ones := termForcedOneVars t
  if termMinWithOnes ones t ≥ 2 then true
  else
    match t with
    | .add a (.mul x y) =>
      (a == x && termMinWithOnes [] y ≥ 1) || (a == y && termMinWithOnes [] x ≥ 1)
    | .add (.mul x y) a =>
      (a == x && termMinWithOnes [] y ≥ 1) || (a == y && termMinWithOnes [] x ≥ 1)
    | _ => false

theorem termEqOneUnsat_sound {d : Nat} (t : Term d) (h : termEqOneUnsat t = true)
    (env : Fin (d + 1) → Nat) : t.eval env ≠ 1 := by
  intro heq
  unfold termEqOneUnsat at h
  by_cases hge : termMinWithOnes (termForcedOneVars t) t ≥ 2
  · have hones : ∀ i : Fin (d + 1), i.val ∈ termForcedOneVars t → 1 ≤ env i := by
      intro i hi; have := termForcedOneVars_sound t env heq i hi; omega
    have hle := termMinWithOnes_le (termForcedOneVars t) t env hones
    omega
  · simp only [hge, ↓reduceIte] at h
    have aux : ∀ x y : Nat, 1 ≤ y → x + x * y ≠ 1 := by
      intro x y hy
      cases x with
      | zero => simp
      | succ k =>
        have : (k + 1) * y ≥ 1 := Nat.mul_pos (Nat.succ_pos k) (by omega)
        omega
    cases t with
    | add l r =>
      have checkMul : ∀ (p x y : Term d),
          ((p == x && decide (termMinWithOnes [] y ≥ 1)) || (p == y && decide (termMinWithOnes [] x ≥ 1))) = true →
          p.eval env + x.eval env * y.eval env = 1 → False := by
        intro p x y hm heq'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        rcases hm with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
        · have hle := termMinWithOnes_le [] y env (by intro _ hi; simp at hi)
          exact aux (p.eval env) (y.eval env) (by omega) heq'
        · have hle := termMinWithOnes_le [] x env (by intro _ hi; simp at hi)
          rw [Nat.mul_comm] at heq'
          exact aux (p.eval env) (x.eval env) (by omega) heq'
      cases r with
      | mul x y =>
        simp only [Term.eval] at heq
        exact checkMul l x y h heq
      | zero | var _ | succ _ | add _ _ =>
        cases l with
        | mul x y =>
          simp only [Term.eval] at heq
          rw [Nat.add_comm] at heq
          exact checkMul _ x y h heq
        | _ => simp at h
    | _ => simp at h

/-- Extract the non-`1` side of an equality `1 = t` or `t = 1`. -/
def extractEqOne {d : Nat} (a b : Term d) : Option (Term d) :=
  if a == .succ .zero then some b
  else if b == .succ .zero then some a
  else none

/-- Peel a chain of `∃` quantifiers to reach `.qf (.eq a b)` and check `1 = t`.
    Returns `(isUnsat, forcesXEq1)`. -/
def checkExEqOne : {d : Nat} → PNF d → Bool × Bool
  | _, .ex body => checkExEqOne body
  | d, .qf (.eq a b) =>
    match extractEqOne a b with
    | none => (false, false)
    | some t =>
      (termEqOneUnsat t, (termForcedOneVars t).contains d)
  | _, _ => (false, false)

theorem checkExEqOne_unsat {d : Nat} (p : PNF d) (h : (checkExEqOne p).1 = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env := by
  induction p with
  | ex body ih =>
    rintro ⟨v, hv⟩
    exact ih h (extendEnv v env) hv
  | all _ => simp [checkExEqOne] at h
  | qf q =>
    cases q with
    | eq a b =>
      simp only [checkExEqOne] at h
      unfold extractEqOne at h
      by_cases ha : a = .succ .zero
      · subst ha; simp only [beq_self_eq_true, ↓reduceIte] at h
        intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
        exact termEqOneUnsat_sound b h env heq.symm
      · have hba : (a == .succ .zero) = false := beq_false_of_ne ha
        simp only [hba, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : b = .succ .zero
        · subst hb; simp only [beq_self_eq_true, ↓reduceIte] at h
          intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
          exact termEqOneUnsat_sound a h env heq
        · have hbb : (b == .succ .zero) = false := beq_false_of_ne hb
          simp [hbb] at h
    | neq _ _ => simp [checkExEqOne] at h
    | and _ _ => simp [checkExEqOne] at h
    | or _ _ => simp [checkExEqOne] at h

theorem checkExEqOne_x1 {d : Nat} (p : PNF d) (h : (checkExEqOne p).2 = true)
    (env : Fin (d + 1) → Nat) (hp : p.eval env) : env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  induction p with
  | ex body ih =>
    rcases hp with ⟨v, hv⟩
    have := ih h (extendEnv v env) hv
    simpa [extendEnv] using this
  | all _ => simp [checkExEqOne] at h
  | qf q =>
    cases q with
    | eq a b =>
      simp only [checkExEqOne] at h
      unfold extractEqOne at h
      by_cases ha : a = .succ .zero
      · subst ha; simp only [beq_self_eq_true, ↓reduceIte] at h
        simp only [PNF.eval, QF.eval, Term.eval] at hp
        have hmem : _ ∈ termForcedOneVars b := List.contains_iff_mem.mp h
        exact termForcedOneVars_sound b env hp.symm ⟨_, Nat.lt_succ_self _⟩ hmem
      · have hba : (a == .succ .zero) = false := beq_false_of_ne ha
        simp only [hba, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb : b = .succ .zero
        · subst hb; simp only [beq_self_eq_true, ↓reduceIte] at h
          simp only [PNF.eval, QF.eval, Term.eval] at hp
          have hmem : _ ∈ termForcedOneVars a := List.contains_iff_mem.mp h
          exact termForcedOneVars_sound a env hp ⟨_, Nat.lt_succ_self _⟩ hmem
        · have hbb : (b == .succ .zero) = false := beq_false_of_ne hb
          simp [hbb] at h
    | neq _ _ => simp [checkExEqOne] at h
    | and _ _ => simp [checkExEqOne] at h
    | or _ _ => simp [checkExEqOne] at h

def decideEqOne (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex neg p =>
    let (unsat, x1) := checkExEqOne p
    if unsat then true
    else if !neg && x1 && k ≥ 1 then true
    else false
  | .qf _ => false

theorem decideEqOne_sound (k : Nat) (φ : Formula 0) (h : decideEqOne k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold decideEqOne at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h
    dsimp only at h
    by_cases hunsat : (checkExEqOne p).1 = true
    · exfalso
      have hnot : ∀ n, ¬ (∃ v, p.eval (extendEnv v (fun _ => n))) := by
        intro n ⟨v, hv⟩; exact checkExEqOne_unsat p hunsat (extendEnv v (fun _ => n)) hv
      cases neg with
      | false =>
        have hsat := (hm_epnf m).mpr hm.1
        rw [he] at hsat; exact hnot m hsat
      | true =>
        have h0 : Sat φ 0 := (hm_epnf 0).mp (by rw [he]; exact hnot 0)
        have h1 : Sat φ 1 := (hm_epnf 1).mp (by rw [he]; exact hnot 1)
        have := hm.2 0 h0; have := hm.2 1 h1; omega
    · simp only [hunsat, Bool.false_eq_true, ↓reduceIte] at h
      cases neg with
      | true => simp at h
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        · rename_i hcond
          rcases hcond with ⟨hx1, hk⟩
          have hsat := (hm_epnf m).mpr hm.1
          rw [he] at hsat
          rcases hsat with ⟨v, hv⟩
          have hm1 := checkExEqOne_x1 p hx1 (extendEnv v (fun _ => m)) hv
          simp only [extendEnv] at hm1
          omega
        · simp at h

/-! ## 2. `∃(∧)` elimination for `x = S(y1)` and `0 ≠ y1` -/

/-- Convert a `QF d` back to a `Formula d` (for delegating to `decideAll12`). -/
def qfToFormula {d : Nat} : QF d → Formula d
  | .eq a b  => .eq a b
  | .neq a b => .not (.eq a b)
  | .and a b => .and (qfToFormula a) (qfToFormula b)
  | .or a b  => .not (.and (.not (qfToFormula a)) (.not (qfToFormula b)))

theorem qfToFormula_eval {d : Nat} (q : QF d) (env : Fin (d + 1) → Nat) :
    (qfToFormula q).eval env ↔ q.eval env := by
  induction q with
  | eq a b => simp [qfToFormula, Formula.eval, QF.eval]
  | neq a b => simp [qfToFormula, Formula.eval, QF.eval]
  | and a b iha ihb => simp [qfToFormula, Formula.eval, QF.eval, iha, ihb]
  | or a b iha ihb =>
    simp only [qfToFormula, Formula.eval, QF.eval, iha, ihb]
    exact ⟨fun h => by
             match Classical.em (a.eval env), Classical.em (b.eval env) with
             | Or.inl ha, _ => exact Or.inl ha
             | _, Or.inl hb => exact Or.inr hb
             | Or.inr na, Or.inr nb => exact False.elim (h ⟨na, nb⟩),
           fun h ⟨na, nb⟩ => h.elim na nb⟩

/-- Substitute `var 1 ↦ S(var 0)` and drop depth `1 → 0`. -/
def termSubstXSuccY : Term 1 → Term 0
  | .zero    => .zero
  | .var i   => if i.val == 0 then .var ⟨0, by omega⟩ else .succ (.var ⟨0, by omega⟩)
  | .succ t  => .succ (termSubstXSuccY t)
  | .add a b => .add (termSubstXSuccY a) (termSubstXSuccY b)
  | .mul a b => .mul (termSubstXSuccY a) (termSubstXSuccY b)

theorem termSubstXSuccY_eval (t : Term 1) (y : Nat) :
    (termSubstXSuccY t).eval (fun _ => y) = t.eval (extendEnv y (fun _ => y + 1)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | iv' + 2 => omega
  | succ u ih => simp [termSubstXSuccY, Term.eval, ih]
  | add a b iha ihb => simp [termSubstXSuccY, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [termSubstXSuccY, Term.eval, iha, ihb]

def qfSubstXSuccY : QF 1 → QF 0
  | .eq a b  => .eq (termSubstXSuccY a) (termSubstXSuccY b)
  | .neq a b => .neq (termSubstXSuccY a) (termSubstXSuccY b)
  | .and a b => .and (qfSubstXSuccY a) (qfSubstXSuccY b)
  | .or a b  => .or (qfSubstXSuccY a) (qfSubstXSuccY b)

theorem qfSubstXSuccY_eval (q : QF 1) (y : Nat) :
    (qfSubstXSuccY q).eval (fun _ => y) ↔ q.eval (extendEnv y (fun _ => y + 1)) := by
  induction q with
  | eq a b => simp [qfSubstXSuccY, QF.eval, termSubstXSuccY_eval]
  | neq a b => simp [qfSubstXSuccY, QF.eval, termSubstXSuccY_eval]
  | and a b iha ihb => simp [qfSubstXSuccY, QF.eval, iha, ihb]
  | or a b iha ihb => simp [qfSubstXSuccY, QF.eval, iha, ihb]

/-- Substitute `var 0 ↦ S(var 0)` at depth 1. -/
def termSubstYSucc : Term 1 → Term 1
  | .zero    => .zero
  | .var i   => if i.val == 0 then .succ (.var ⟨0, by omega⟩) else .var i
  | .succ t  => .succ (termSubstYSucc t)
  | .add a b => .add (termSubstYSucc a) (termSubstYSucc b)
  | .mul a b => .mul (termSubstYSucc a) (termSubstYSucc b)

theorem termSubstYSucc_eval (t : Term 1) (y m : Nat) :
    (termSubstYSucc t).eval (extendEnv y (fun _ => m)) = t.eval (extendEnv (y + 1) (fun _ => m)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | iv' + 2 => omega
  | succ u ih => simp [termSubstYSucc, Term.eval, ih]
  | add a b iha ihb => simp [termSubstYSucc, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [termSubstYSucc, Term.eval, iha, ihb]

def qfSubstYSucc : QF 1 → QF 1
  | .eq a b  => .eq (termSubstYSucc a) (termSubstYSucc b)
  | .neq a b => .neq (termSubstYSucc a) (termSubstYSucc b)
  | .and a b => .and (qfSubstYSucc a) (qfSubstYSucc b)
  | .or a b  => .or (qfSubstYSucc a) (qfSubstYSucc b)

theorem qfSubstYSucc_eval (q : QF 1) (y m : Nat) :
    (qfSubstYSucc q).eval (extendEnv y (fun _ => m)) ↔ q.eval (extendEnv (y + 1) (fun _ => m)) := by
  induction q with
  | eq a b => simp [qfSubstYSucc, QF.eval, termSubstYSucc_eval]
  | neq a b => simp [qfSubstYSucc, QF.eval, termSubstYSucc_eval]
  | and a b iha ihb => simp [qfSubstYSucc, QF.eval, iha, ihb]
  | or a b iha ihb => simp [qfSubstYSucc, QF.eval, iha, ihb]

def isXEqSuccY (q : QF 1) : Bool :=
  q == .eq (.var ⟨1, by omega⟩) (.succ (.var ⟨0, by omega⟩)) ||
  q == .eq (.succ (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)

theorem isXEqSuccY_eval (q : QF 1) (h : isXEqSuccY q = true) (y m : Nat) :
    q.eval (extendEnv y (fun _ => m)) ↔ m = y + 1 := by
  unfold isXEqSuccY at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · simp [QF.eval, Term.eval, extendEnv]
  · simp [QF.eval, Term.eval, extendEnv, eq_comm]

def isYNeqZero (q : QF 1) : Bool :=
  q == .neq .zero (.var ⟨0, by omega⟩) ||
  q == .neq (.var ⟨0, by omega⟩) .zero

theorem isYNeqZero_eval (q : QF 1) (h : isYNeqZero q = true) (y m : Nat) :
    q.eval (extendEnv y (fun _ => m)) ↔ y ≠ 0 := by
  unfold isYNeqZero at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · simp [QF.eval, Term.eval, extendEnv, ne_comm]
  · simp [QF.eval, Term.eval, extendEnv]

def decideExAndElim (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex false (.qf (.and c1 c2)) =>
    if k ≥ 1 && isXEqSuccY c1 then
      decideAll12 (k - 1) (qfToFormula (qfSubstXSuccY c2))
    else if k ≥ 1 && isXEqSuccY c2 then
      decideAll12 (k - 1) (qfToFormula (qfSubstXSuccY c1))
    else if isYNeqZero c1 then
      decideAll12 k (.ex (qfToFormula (qfSubstYSucc c2)))
    else if isYNeqZero c2 then
      decideAll12 k (.ex (qfToFormula (qfSubstYSucc c1)))
    else false
  | _ => false

theorem decideExAndElim_sound (k : Nat) (φ : Formula 0) (h : decideExAndElim k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold decideExAndElim at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h
    cases neg with
    | true => simp at h
    | false =>
      cases p with
      | all _ => simp at h
      | ex _ => simp at h
      | qf q =>
        cases q with
        | eq _ _ => simp at h
        | neq _ _ => simp at h
        | or _ _ => simp at h
        | and c1 c2 =>
          dsimp only at h
          have helperXSucc : ∀ (ca cb : QF 1), k ≥ 1 → isXEqSuccY ca = true →
              (∀ n, (∃ v, ca.eval (extendEnv v (fun _ => n)) ∧ cb.eval (extendEnv v (fun _ => n))) ↔ Sat φ n) →
              decideAll12 (k - 1) (qfToFormula (qfSubstXSuccY cb)) = true → m ≤ k := by
            intro ca cb hk hca hequiv hdec
            have hsat := (hequiv m).mpr hm.1
            rcases hsat with ⟨y, hya, hyb⟩
            have hmy : m = y + 1 := (isXEqSuccY_eval ca hca y m).mp hya
            subst hmy
            have huniq_y : UniqueSol (qfToFormula (qfSubstXSuccY cb)) y := by
              refine ⟨?_, ?_⟩
              · exact (qfToFormula_eval _ _).mpr ((qfSubstXSuccY_eval cb y).mpr hyb)
              · intro y' hy'
                have hy'b := (qfSubstXSuccY_eval cb y').mp ((qfToFormula_eval _ _).mp hy')
                have hsat' : Sat φ (y' + 1) := (hequiv (y' + 1)).mp
                  ⟨y', (isXEqSuccY_eval ca hca y' (y' + 1)).mpr rfl, hy'b⟩
                have := hm.2 (y' + 1) hsat'
                omega
            have hle := decideAll12_sound (k - 1) _ hdec y huniq_y
            omega
          have helperYNeq0 : ∀ (ca cb : QF 1), isYNeqZero ca = true →
              (∀ n, (∃ v, ca.eval (extendEnv v (fun _ => n)) ∧ cb.eval (extendEnv v (fun _ => n))) ↔ Sat φ n) →
              decideAll12 k (.ex (qfToFormula (qfSubstYSucc cb))) = true → m ≤ k := by
            intro ca cb hca hequiv hdec
            have heq_ex : ∀ n, Sat (.ex (qfToFormula (qfSubstYSucc cb))) n ↔ Sat φ n := by
              intro n
              rw [← hequiv n]
              constructor
              · rintro ⟨y', hy'⟩
                have hy'b := (qfSubstYSucc_eval cb y' n).mp ((qfToFormula_eval _ _).mp hy')
                exact ⟨y' + 1, (isYNeqZero_eval ca hca (y' + 1) n).mpr (Nat.succ_ne_zero y'), hy'b⟩
              · rintro ⟨y, hya, hyb⟩
                have hy0 : y ≠ 0 := (isYNeqZero_eval ca hca y n).mp hya
                cases y with
                | zero => exact absurd rfl hy0
                | succ y' =>
                  exact ⟨y', (qfToFormula_eval _ _).mpr ((qfSubstYSucc_eval cb y' n).mpr hyb)⟩
            have huniq' : UniqueSol (.ex (qfToFormula (qfSubstYSucc cb))) m :=
              ⟨(heq_ex m).mpr hm.1, fun n hn => hm.2 n ((heq_ex n).mp hn)⟩
            exact decideAll12_sound k _ hdec m huniq'
          have heq12 : ∀ n, (∃ v, c1.eval (extendEnv v (fun _ => n)) ∧ c2.eval (extendEnv v (fun _ => n))) ↔ Sat φ n := by
            intro n; have := hm_epnf n; rw [he] at this; exact this
          have heq21 : ∀ n, (∃ v, c2.eval (extendEnv v (fun _ => n)) ∧ c1.eval (extendEnv v (fun _ => n))) ↔ Sat φ n := by
            intro n; rw [← heq12 n]; exact ⟨fun ⟨v, h2, h1⟩ => ⟨v, h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact helperXSucc c1 c2 hc.1 hc.2 heq12 h
          · split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact helperXSucc c2 c1 hc.1 hc.2 heq21 h
            · split at h
              · rename_i hc
                exact helperYNeq0 c1 c2 hc heq12 h
              · split at h
                · rename_i hc
                  exact helperYNeq0 c2 c1 hc heq21 h
                · simp at h

/-! ## 3. Expanded `∃∀∀(≠)` refutation -/

/-- Check if `t : Term 3` is `S^c(var i)` and return `some (i, c)`. -/
def peelVarSucc3 : Term 3 → Option (Nat × Nat)
  | .var i => some (i.val, 0)
  | .succ u => (peelVarSucc3 u).map (fun (i, c) => (i, c + 1))
  | _ => none

theorem peelVarSucc3_eval (t : Term 3) (i c : Nat) (h : peelVarSucc3 t = some (i, c))
    (env : Fin 4 → Nat) : ∃ hi : i < 4, t.eval env = env ⟨i, hi⟩ + c := by
  induction t generalizing c with
  | var j =>
    simp only [peelVarSucc3, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨j.isLt, by simp [Term.eval]⟩
  | succ u ih =>
    simp only [peelVarSucc3, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨i', c'⟩, hu, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    rcases ih c' hu with ⟨hi, hev⟩
    exact ⟨hi, by simp [Term.eval, hev]; omega⟩
  | zero => simp [peelVarSucc3] at h
  | add _ _ => simp [peelVarSucc3] at h
  | mul _ _ => simp [peelVarSucc3] at h

/-- Check if `t` is independent of `y2` (var 1) and `y3` (var 0). -/
def indepY2Y3 (t : Term 3) : Bool :=
  !t.usesVarAt 0 && !t.usesVarAt 1

theorem indepY2Y3_eval (t : Term 3) (h : indepY2Y3 t = true) (x y1 y2 y3 y2' y3' : Nat) :
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
    t.eval (extendEnv y3' (extendEnv y2' (extendEnv y1 (fun _ => x)))) := by
  simp only [indepY2Y3, Bool.and_eq_true, Bool.not_eq_true'] at h
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp [Term.usesVarAt] at h
    | 1 => simp [Term.usesVarAt] at h
    | 2 => rfl
    | 3 => rfl
    | iv' + 4 => omega
  | succ u ih =>
    simp only [Term.usesVarAt] at h
    simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha ⟨h.1.1, h.2.1⟩, ihb ⟨h.1.2, h.2.2⟩]
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha ⟨h.1.1, h.2.1⟩, ihb ⟨h.1.2, h.2.2⟩]

/-- If `b` is `y2 + t` or `t + y2` where `t` is independent of `y2, y3`, return `some t`. -/
def extractAddY2Indep (b : Term 3) : Option (Term 3) :=
  match b with
  | .add b1 b2 =>
    if b1 == .var ⟨1, by omega⟩ && indepY2Y3 b2 then some b2
    else if b2 == .var ⟨1, by omega⟩ && indepY2Y3 b1 then some b1
    else none
  | _ => none

theorem extractAddY2Indep_sound (b t : Term 3) (h : extractAddY2Indep b = some t)
    (x y1 y2 y3 : Nat) :
    indepY2Y3 t = true ∧
    b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      y2 + t.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) := by
  unfold extractAddY2Indep at h
  cases b with
  | add b1 b2 =>
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at h
      rcases hc with ⟨rfl, hb2⟩; subst h
      refine ⟨hb2, ?_⟩
      simp only [Term.eval, extendEnv]
      rw [indepY2Y3_eval b2 hb2 x y1 y2 y3 0 0]
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.some.injEq] at h
        rcases hc with ⟨rfl, hb1⟩; subst h
        refine ⟨hb1, ?_⟩
        simp only [Term.eval, extendEnv]
        rw [indepY2Y3_eval b1 hb1 x y1 y2 y3 0 0, Nat.add_comm]
      · simp at h
  | _ => simp at h

/-- Check if `a = b` is solvable in `(y2, y3)` for all `(x, y1)` (proving `∃y1. ∀y2. ∀y3. a ≠ b` is AlwaysFalse). -/
def exAllAllNeqPair13 (a b : Term 3) : Bool :=
  -- (a) `y3 + y2 = t` or `y2 + y3 = t` with `t` indep of y2, y3
  if (a == .add (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) ||
      a == .add (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)) && indepY2Y3 b then true
  -- (b) `y3 + c = y2 + t` or `t + y2` with `t` indep of y2, y3
  else match peelVarSucc3 a, extractAddY2Indep b with
  | some (0, _), some _ => true
  | _, some _ => a == .mul (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩)
  | _, none => false

theorem exAllAllNeqPair13_sound (a b : Term 3) (h : exAllAllNeqPair13 a b = true) (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold exAllAllNeqPair13 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl | rfl, hb⟩
    · let tv := b.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
      refine ⟨0, tv, ?_⟩
      rw [indepY2Y3_eval b hb x y1 0 tv 0 0]
      simp [Term.eval, extendEnv, tv]
    · let tv := b.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
      refine ⟨0, tv, ?_⟩
      rw [indepY2Y3_eval b hb x y1 0 tv 0 0]
      simp [Term.eval, extendEnv, tv]
  · cases hb : extractAddY2Indep b with
    | none =>
      rw [hb] at h
      cases hpa : peelVarSucc3 a <;> simp [hpa] at h
    | some t =>
      rw [hb] at h
      cases hpa : peelVarSucc3 a with
      | some p =>
        rcases p with ⟨i, c⟩
        rw [hpa] at h
        match i with
        | 0 =>
          let tv := t.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
          refine ⟨c, tv, ?_⟩
          rcases peelVarSucc3_eval a 0 c hpa (extendEnv tv (extendEnv c (extendEnv y1 (fun _ => x)))) with ⟨_, haev⟩
          have hbev := (extractAddY2Indep_sound b t hb x y1 c tv).2
          rw [haev, hbev]; simp [extendEnv, tv]; omega
        | i' + 1 =>
          simp only [beq_iff_eq] at h
          subst h; simp [peelVarSucc3] at hpa
      | none =>
        rw [hpa] at h
        simp only [beq_iff_eq] at h
        subst h
        let tv := t.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
        refine ⟨tv * tv - tv, tv, ?_⟩
        have hbev := (extractAddY2Indep_sound b t hb x y1 (tv * tv - tv) tv).2
        rw [hbev]; simp only [Term.eval, extendEnv]
        have hle : tv ≤ tv * tv := by cases tv with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
        omega

def decideExAllAllNeq13 (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex _ (.all (.all (.qf (.neq a b)))) =>
    exAllAllNeqPair13 a b || exAllAllNeqPair13 b a
  | _ => false

theorem decideExAllAllNeq13_sound (k : Nat) (φ : Formula 0) (h : decideExAllAllNeq13 φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold decideExAllAllNeq13 at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h
    cases p with
    | all p1 =>
      cases p1 with
      | all p2 =>
        cases p2 with
        | qf q =>
          cases q with
          | neq a b =>
            dsimp only at h
            simp only [Bool.or_eq_true] at h
            have hnot : ∀ n, ¬ (∃ y1, ∀ y2 y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => n)))) ≠
                b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => n))))) := by
              intro n ⟨y1, hy1⟩
              rcases h with h1 | h2
              · rcases exAllAllNeqPair13_sound a b h1 n y1 with ⟨y2, y3, heq⟩
                exact hy1 y2 y3 heq
              · rcases exAllAllNeqPair13_sound b a h2 n y1 with ⟨y2, y3, heq⟩
                exact hy1 y2 y3 heq.symm
            exfalso
            cases neg with
            | false =>
              have hsat := (hm_epnf m).mpr hm.1
              rw [he] at hsat; exact hnot m hsat
            | true =>
              have h0 : Sat φ 0 := (hm_epnf 0).mp (by rw [he]; exact hnot 0)
              have h1 : Sat φ 1 := (hm_epnf 1).mp (by rw [he]; exact hnot 1)
              have := hm.2 0 h0; have := hm.2 1 h1; omega
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

/-! ## 4. Expanded `∃∀∃(=)` refutation -/

/-- Check if `t : Term 3` is always `≥ y2` (var 1). -/
def termGeY2 : Term 3 → Bool
  | .var i => i.val == 1
  | .succ u => termGeY2 u
  | .add a b => termGeY2 a || termGeY2 b
  | .mul a b => (termGeY2 a && termMinWithOnes [] b ≥ 1) || (termGeY2 b && termMinWithOnes [] a ≥ 1)
  | .zero => false

theorem termGeY2_sound (t : Term 3) (h : termGeY2 t = true) (env : Fin 4 → Nat) :
    env ⟨1, by omega⟩ ≤ t.eval env := by
  induction t with
  | zero => simp [termGeY2] at h
  | var i =>
    simp only [termGeY2, beq_iff_eq] at h
    have hi : i = ⟨1, by omega⟩ := Fin.ext h
    rw [hi]; exact Nat.le_refl _
  | succ u ih =>
    simp only [termGeY2] at h
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeY2, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeY2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 := ihb hb
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
      have h3 : b.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- If `b` is `t * S(u)` or `S(u) * t` with `t` indep of `y2, y3`, return `some t`. -/
def extractMulSuccIndep (b : Term 3) : Option (Term 3) :=
  match b with
  | .mul b1 (.succ _) => if indepY2Y3 b1 then some b1 else none
  | .mul (.succ _) b2 => if indepY2Y3 b2 then some b2 else none
  | _ => none

theorem extractMulSuccIndep_sound (b t : Term 3) (h : extractMulSuccIndep b = some t)
    (x y1 y2 y3 : Nat) :
    let tv := t.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
    (tv = 0 → b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) = 0) ∧
    (tv ≠ 0 → 1 ≤ b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
  unfold extractMulSuccIndep at h
  cases b with
  | mul b1 b2 =>
    match b2 with
    | .succ u =>
      dsimp only at h
      split at h
      · rename_i hb1
        simp only [Option.some.injEq] at h; subst h
        refine ⟨fun h0 => ?_, fun hne => ?_⟩
        · simp only [Term.eval]
          rw [indepY2Y3_eval b1 hb1 x y1 y2 y3 0 0, h0]; simp
        · simp only [Term.eval]
          rw [indepY2Y3_eval b1 hb1 x y1 y2 y3 0 0]
          exact Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.succ_pos _)
      · simp at h
    | .zero | .var _ | .add _ _ | .mul _ _ =>
      cases b1 with
      | succ u =>
        dsimp only at h
        split at h
        · rename_i hb2i
          simp only [Option.some.injEq] at h; subst h
          have hev := indepY2Y3_eval _ hb2i x y1 y2 y3 0 0
          refine ⟨fun h0 => ?_, fun hne => ?_⟩
          · rw [Term.eval, hev, h0]; simp
          · rw [Term.eval, hev, Term.eval]
            exact Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hne)
        · simp at h
      | _ => simp at h
  | _ => simp at h

/-- Check if `a = b` makes `∃y1. ∀y2. ∃y3. a = b` AlwaysFalse. -/
def exAllExUnsatPair (a b : Term 3) : Bool :=
  -- (a) `a` indep of y2, y3 and `b ≥ y2`
  if indepY2Y3 a && termGeY2 b then true
  -- (b) `a = y2` and `b = t * S(u)` or `b = t + u * S(v)`
  else if a == .var ⟨1, by omega⟩ then
    if (extractMulSuccIndep b).isSome then true
    else match b with
    | .add t r => indepY2Y3 t && (extractMulSuccIndep r).isSome
    | _ => false
  else false

theorem exAllExUnsatPair_sound (a b : Term 3) (h : exAllExUnsatPair a b = true) (x y1 : Nat) :
    ∃ y2 : Nat, ∀ y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) ≠
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold exAllExUnsatPair at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    let tv := a.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
    refine ⟨tv + 1, fun y3 => ?_⟩
    rw [indepY2Y3_eval a hc.1 x y1 (tv + 1) y3 0 0]
    have hge := termGeY2_sound b hc.2 (extendEnv y3 (extendEnv (tv + 1) (extendEnv y1 (fun _ => x))))
    simp only [extendEnv] at hge
    omega
  · split at h
    · rename_i haeq
      have ha : a = .var ⟨1, by omega⟩ := by simpa [beq_iff_eq] using haeq
      subst ha
      cases hmb : extractMulSuccIndep b with
      | some t =>
        let tv := t.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
        by_cases htv : tv = 0
        · refine ⟨1, fun y3 => ?_⟩
          have h0 := (extractMulSuccIndep_sound b t hmb x y1 1 y3).1 htv
          simp only [Term.eval, extendEnv]; omega
        · refine ⟨0, fun y3 => ?_⟩
          have h1 := (extractMulSuccIndep_sound b t hmb x y1 0 y3).2 htv
          simp only [Term.eval, extendEnv]; omega
      | none =>
        rw [hmb] at h; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        cases b with
        | add t r =>
          simp only [Bool.and_eq_true] at h
          cases hmr : extractMulSuccIndep r with
          | none => rw [hmr] at h; simp at h
          | some u =>
            let tv := t.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
            let uv := u.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
            by_cases h0 : tv = 0 ∧ uv = 0
            · refine ⟨1, fun y3 => ?_⟩
              have hr0 := (extractMulSuccIndep_sound r u hmr x y1 1 y3).1 h0.2
              simp only [Term.eval, extendEnv]
              rw [indepY2Y3_eval t h.1 x y1 1 y3 0 0]; omega
            · refine ⟨0, fun y3 => ?_⟩
              simp only [Term.eval, extendEnv]
              rw [indepY2Y3_eval t h.1 x y1 0 y3 0 0]
              by_cases ht0 : tv = 0
              · have hu0 : uv ≠ 0 := fun hu => h0 ⟨ht0, hu⟩
                have hr1 := (extractMulSuccIndep_sound r u hmr x y1 0 y3).2 hu0
                omega
              · omega
        | _ => simp at h
    · simp at h

def decideExAllEx13 (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex _ (.all (.ex (.qf (.eq a b)))) =>
    exAllExUnsatPair a b || exAllExUnsatPair b a
  | _ => false

theorem decideExAllEx13_sound (k : Nat) (φ : Formula 0) (h : decideExAllEx13 φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold decideExAllEx13 at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h
    cases p with
    | all p1 =>
      cases p1 with
      | ex p2 =>
        cases p2 with
        | qf q =>
          cases q with
          | eq a b =>
            dsimp only at h
            simp only [Bool.or_eq_true] at h
            have hnot : ∀ n, ¬ (∃ y1, ∀ y2, ∃ y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => n)))) =
                b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => n))))) := by
              intro n ⟨y1, hy1⟩
              rcases h with h1 | h2
              · rcases exAllExUnsatPair_sound a b h1 n y1 with ⟨y2, hy2⟩
                rcases hy1 y2 with ⟨y3, hy3⟩
                exact hy2 y3 hy3
              · rcases exAllExUnsatPair_sound b a h2 n y1 with ⟨y2, hy2⟩
                rcases hy1 y2 with ⟨y3, hy3⟩
                exact hy2 y3 hy3.symm
            exfalso
            cases neg with
            | false =>
              have hsat := (hm_epnf m).mpr hm.1
              rw [he] at hsat; exact hnot m hsat
            | true =>
              have h0 : Sat φ 0 := (hm_epnf 0).mp (by rw [he]; exact hnot 0)
              have h1 : Sat φ 1 := (hm_epnf 1).mp (by rw [he]; exact hnot 1)
              have := hm.2 0 h0; have := hm.2 1 h1; omega
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

/-! ## 5. `S(v) = rhs` decider (`decideSuccEq`) -/

/-- Check if `t.eval env ≥ env v` for all `env`. -/
def termGeVar {d : Nat} (v : Nat) : Term d → Bool
  | .var i => i.val == v
  | .succ u => termGeVar v u
  | .add a b => termGeVar v a || termGeVar v b
  | .mul a b => (termGeVar v a && termMinWithOnes [] b ≥ 1) || (termGeVar v b && termMinWithOnes [] a ≥ 1)
  | .zero => false

theorem termGeVar_sound {d : Nat} (v : Fin (d + 1)) (t : Term d) (h : termGeVar v.val t = true)
    (env : Fin (d + 1) → Nat) : env v ≤ t.eval env := by
  induction t with
  | zero => simp [termGeVar] at h
  | var i =>
    simp only [termGeVar, beq_iff_eq] at h
    have hi : i = v := Fin.ext h
    rw [hi]; exact Nat.le_refl _
  | succ u ih =>
    simp only [termGeVar] at h
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVar, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 := ihb hb
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
      have h3 : b.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Check if `t.eval env ≥ env v + 1` for all `env`. -/
def termGeSuccVar {d : Nat} (v : Nat) : Term d → Bool
  | .succ u => termGeVar v u
  | .add a b => (termGeVar v a && termMinWithOnes [] b ≥ 1) ||
                (termGeVar v b && termMinWithOnes [] a ≥ 1) ||
                termGeSuccVar v a || termGeSuccVar v b
  | .mul a b => (termGeSuccVar v a && termMinWithOnes [] b ≥ 1) ||
                (termGeSuccVar v b && termMinWithOnes [] a ≥ 1)
  | _ => false

theorem termGeSuccVar_sound {d : Nat} (v : Fin (d + 1)) (t : Term d) (h : termGeSuccVar v.val t = true)
    (env : Fin (d + 1) → Nat) : env v + 1 ≤ t.eval env := by
  induction t with
  | zero => simp [termGeSuccVar] at h
  | var _ => simp [termGeSuccVar] at h
  | succ u =>
    simp only [termGeSuccVar] at h
    have := termGeVar_sound v u h env; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeSuccVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ((⟨ha, hb⟩ | ⟨hb, ha⟩) | ha) | hb
    · have h1 := termGeVar_sound v a ha env
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi); omega
    · have h1 := termGeVar_sound v b hb env
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi); omega
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeSuccVar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha
      have h2 := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      have h3 : a.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have h1 := ihb hb
      have h2 := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
      have h3 : b.eval env ≤ a.eval env * b.eval env := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Check if `t.eval env ≥ env v + 2` assuming `env i ≥ 1` for `i ∈ ones`. -/
def termGtSuccVarWithOnes {d : Nat} (v : Nat) (ones : List Nat) : Term d → Bool
  | .succ u =>
    match u with
    | .add a b => (termGeVar v a && termMinWithOnes ones b ≥ 1) ||
                  (termGeVar v b && termMinWithOnes ones a ≥ 1)
    | .succ w => termGeVar v w
    | _ => false
  | _ => false

theorem termGtSuccVarWithOnes_sound {d : Nat} (v : Fin (d + 1)) (ones : List Nat) (t : Term d)
    (h : termGtSuccVarWithOnes v.val ones t = true) (env : Fin (d + 1) → Nat)
    (hones : ∀ i : Fin (d + 1), i.val ∈ ones → 1 ≤ env i) :
    env v + 2 ≤ t.eval env := by
  cases t with
  | succ u =>
    cases u with
    | add a b =>
      simp only [termGtSuccVarWithOnes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Term.eval]
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have h1 := termGeVar_sound v a ha env
        have h2 := termMinWithOnes_le ones b env hones; omega
      · have h1 := termGeVar_sound v b hb env
        have h2 := termMinWithOnes_le ones a env hones; omega
    | succ w =>
      simp only [termGtSuccVarWithOnes] at h
      have h1 := termGeVar_sound v w h env
      simp only [Term.eval]; omega
    | _ => simp [termGtSuccVarWithOnes] at h
  | _ => simp [termGtSuccVarWithOnes] at h

/-- Check `S(v) = rhs`: returns `(isUnsat, forcesXEq1)`. -/
def checkSuccVarEq {d : Nat} (v : Fin (d + 1)) (rhs : Term d) : Bool × Bool :=
  match rhs with
  | .add a b =>
    if a == .var v then (termEqOneUnsat b, (termForcedOneVars b).contains d)
    else if b == .var v then (termEqOneUnsat a, (termForcedOneVars a).contains d)
    else (false, false)
  | .mul a b =>
    -- (A) `S(v) = v * b` with `b ≥ 3` → unsat
    if a == .var v && termMinWithOnes [] b ≥ 3 then (true, false)
    else if b == .var v && termMinWithOnes [] a ≥ 3 then (true, false)
    -- (B/C) `S(v) = a * b` with `b ≥ S(v)` → `a = 1` forced!
    else if termGeSuccVar v.val b then
      let ones := termForcedOneVars a
      let unsat := termMinWithOnes ones a ≥ 2 || termGtSuccVarWithOnes v.val ones b
      (unsat, ones.contains d)
    else if termGeSuccVar v.val a then
      let ones := termForcedOneVars b
      let unsat := termMinWithOnes ones b ≥ 2 || termGtSuccVarWithOnes v.val ones a
      (unsat, ones.contains d)
    else (false, false)
  | _ => (false, false)

theorem checkSuccVarEq_unsat {d : Nat} (v : Fin (d + 1)) (rhs : Term d)
    (h : (checkSuccVarEq v rhs).1 = true) (env : Fin (d + 1) → Nat) :
    env v + 1 ≠ rhs.eval env := by
  intro heq
  unfold checkSuccVarEq at h
  cases rhs with
  | add a b =>
    dsimp only at h
    split at h
    · rename_i ha; have : a = .var v := by simpa [beq_iff_eq] using ha
      subst this; simp only [Term.eval] at heq
      exact termEqOneUnsat_sound b h env (by omega)
    · split at h
      · rename_i hb; have : b = .var v := by simpa [beq_iff_eq] using hb
        subst this; simp only [Term.eval] at heq
        exact termEqOneUnsat_sound a h env (by omega)
      · simp at h
  | mul a b =>
    dsimp only at h
    have aux3 : ∀ x y : Nat, y ≥ 3 → x + 1 ≠ x * y := by
      intro x y hy he
      cases x with
      | zero => simp at he
      | succ k =>
        have : (k + 1) * y ≥ (k + 1) * 3 := Nat.mul_le_mul_left (k + 1) hy
        omega
    have auxGe : ∀ (p q : Term d), termGeSuccVar v.val q = true →
        (decide (termMinWithOnes (termForcedOneVars p) p ≥ 2) ||
         termGtSuccVarWithOnes v.val (termForcedOneVars p) q) = true →
        env v + 1 = p.eval env * q.eval env → False := by
      intro p q hq hcond heq'
      have hqle := termGeSuccVar_sound v q hq env
      have hp1 : p.eval env = 1 := by
        cases hp : p.eval env with
        | zero => rw [hp] at heq'; simp at heq'
        | succ p' =>
          cases p' with
          | zero => rfl
          | succ p'' =>
            have : (p'' + 1 + 1) * q.eval env ≥ 2 * (env v + 1) := Nat.mul_le_mul (by omega) hqle
            rw [hp] at heq'; omega
      have hones : ∀ i : Fin (d + 1), i.val ∈ termForcedOneVars p → 1 ≤ env i := by
        intro i hi; have := termForcedOneVars_sound p env hp1 i hi; omega
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with h2 | hgt
      · have := termMinWithOnes_le (termForcedOneVars p) p env hones; omega
      · have := termGtSuccVarWithOnes_sound v (termForcedOneVars p) q hgt env hones
        rw [hp1, Nat.one_mul] at heq'; omega
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨rfl, hb⟩
      have := termMinWithOnes_le [] b env (by intro _ hi; simp at hi)
      simp only [Term.eval] at heq
      exact aux3 (env v) (b.eval env) (by omega) heq
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨rfl, ha⟩
        have := termMinWithOnes_le [] a env (by intro _ hi; simp at hi)
        simp only [Term.eval] at heq; rw [Nat.mul_comm] at heq
        exact aux3 (env v) (a.eval env) (by omega) heq
      · split at h
        · rename_i hq; simp only [Term.eval] at heq
          exact auxGe a b hq h heq
        · split at h
          · rename_i hq; simp only [Term.eval] at heq; rw [Nat.mul_comm] at heq
            exact auxGe b a hq h heq
          · simp at h
  | _ => simp at h

theorem checkSuccVarEq_x1 {d : Nat} (v : Fin (d + 1)) (rhs : Term d)
    (h : (checkSuccVarEq v rhs).2 = true) (env : Fin (d + 1) → Nat)
    (heq : env v + 1 = rhs.eval env) : env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  unfold checkSuccVarEq at h
  cases rhs with
  | add a b =>
    dsimp only at h
    split at h
    · rename_i ha; have : a = .var v := by simpa [beq_iff_eq] using ha
      subst this; simp only [Term.eval] at heq
      have hmem : d ∈ termForcedOneVars b := List.contains_iff_mem.mp h
      exact termForcedOneVars_sound b env (by omega) ⟨d, Nat.lt_succ_self d⟩ hmem
    · split at h
      · rename_i hb; have : b = .var v := by simpa [beq_iff_eq] using hb
        subst this; simp only [Term.eval] at heq
        have hmem : d ∈ termForcedOneVars a := List.contains_iff_mem.mp h
        exact termForcedOneVars_sound a env (by omega) ⟨d, Nat.lt_succ_self d⟩ hmem
      · simp at h
  | mul a b =>
    dsimp only at h
    have auxGe : ∀ (p q : Term d), termGeSuccVar v.val q = true →
        (termForcedOneVars p).contains d = true →
        env v + 1 = p.eval env * q.eval env → env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
      intro p q hq hmem heq'
      have hqle := termGeSuccVar_sound v q hq env
      have hp1 : p.eval env = 1 := by
        cases hp : p.eval env with
        | zero => rw [hp] at heq'; simp at heq'
        | succ p' =>
          cases p' with
          | zero => rfl
          | succ p'' =>
            have : (p'' + 1 + 1) * q.eval env ≥ 2 * (env v + 1) := Nat.mul_le_mul (by omega) hqle
            rw [hp] at heq'; omega
      exact termForcedOneVars_sound p env hp1 ⟨d, Nat.lt_succ_self d⟩ (List.contains_iff_mem.mp hmem)
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i hq; simp only [Term.eval] at heq
          exact auxGe a b hq h heq
        · split at h
          · rename_i hq; simp only [Term.eval] at heq; rw [Nat.mul_comm] at heq
            exact auxGe b a hq h heq
          · simp at h
  | _ => simp at h

def checkExSuccEq : {d : Nat} → PNF d → Bool × Bool
  | _, .ex body => checkExSuccEq body
  | _, .qf (.eq (.succ (.var v)) rhs) => checkSuccVarEq v rhs
  | _, .qf (.eq lhs (.succ (.var v))) => checkSuccVarEq v lhs
  | _, _ => (false, false)

theorem checkExSuccEq_unsat {d : Nat} (p : PNF d) (h : (checkExSuccEq p).1 = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env := by
  induction p with
  | ex body ih =>
    rintro ⟨v, hv⟩; exact ih h (extendEnv v env) hv
  | all _ => simp [checkExSuccEq] at h
  | qf q =>
    cases q with
    | eq a b =>
      cases a with
      | succ a' =>
        cases a' with
        | var v =>
          simp only [checkExSuccEq] at h
          intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
          exact checkSuccVarEq_unsat v b h env heq
        | _ =>
          cases b with
          | succ b' =>
            cases b' with
            | var v =>
              simp only [checkExSuccEq] at h
              intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
              exact checkSuccVarEq_unsat v _ h env heq.symm
            | _ => simp [checkExSuccEq] at h
          | _ => simp [checkExSuccEq] at h
      | _ =>
        cases b with
        | succ b' =>
          cases b' with
          | var v =>
            simp only [checkExSuccEq] at h
            intro heq; simp only [PNF.eval, QF.eval, Term.eval] at heq
            exact checkSuccVarEq_unsat v _ h env heq.symm
          | _ => simp [checkExSuccEq] at h
        | _ => simp [checkExSuccEq] at h
    | _ => simp [checkExSuccEq] at h

theorem checkExSuccEq_x1 {d : Nat} (p : PNF d) (h : (checkExSuccEq p).2 = true)
    (env : Fin (d + 1) → Nat) (hp : p.eval env) : env ⟨d, Nat.lt_succ_self d⟩ = 1 := by
  induction p with
  | ex body ih =>
    rcases hp with ⟨v, hv⟩
    have := ih h (extendEnv v env) hv
    simpa [extendEnv] using this
  | all _ => simp [checkExSuccEq] at h
  | qf q =>
    cases q with
    | eq a b =>
      cases a with
      | succ a' =>
        cases a' with
        | var v =>
          simp only [checkExSuccEq] at h
          simp only [PNF.eval, QF.eval, Term.eval] at hp
          exact checkSuccVarEq_x1 v b h env hp
        | _ =>
          cases b with
          | succ b' =>
            cases b' with
            | var v =>
              simp only [checkExSuccEq] at h
              simp only [PNF.eval, QF.eval, Term.eval] at hp
              exact checkSuccVarEq_x1 v _ h env hp.symm
            | _ => simp [checkExSuccEq] at h
          | _ => simp [checkExSuccEq] at h
      | _ =>
        cases b with
        | succ b' =>
          cases b' with
          | var v =>
            simp only [checkExSuccEq] at h
            simp only [PNF.eval, QF.eval, Term.eval] at hp
            exact checkSuccVarEq_x1 v _ h env hp.symm
          | _ => simp [checkExSuccEq] at h
        | _ => simp [checkExSuccEq] at h
    | _ => simp [checkExSuccEq] at h

def decideSuccEq (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex neg p =>
    let (unsat, x1) := checkExSuccEq p
    if unsat then true
    else if !neg && x1 && k ≥ 1 then true
    else false
  | .qf _ => false

theorem decideSuccEq_sound (k : Nat) (φ : Formula 0) (h : decideSuccEq k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold decideSuccEq at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h; dsimp only at h
    by_cases hunsat : (checkExSuccEq p).1 = true
    · exfalso
      have hnot : ∀ n, ¬ (∃ v, p.eval (extendEnv v (fun _ => n))) := by
        intro n ⟨v, hv⟩; exact checkExSuccEq_unsat p hunsat (extendEnv v (fun _ => n)) hv
      cases neg with
      | false =>
        have hsat := (hm_epnf m).mpr hm.1
        rw [he] at hsat; exact hnot m hsat
      | true =>
        have h0 : Sat φ 0 := (hm_epnf 0).mp (by rw [he]; exact hnot 0)
        have h1 : Sat φ 1 := (hm_epnf 1).mp (by rw [he]; exact hnot 1)
        have := hm.2 0 h0; have := hm.2 1 h1; omega
    · simp only [hunsat, Bool.false_eq_true, ↓reduceIte] at h
      cases neg with
      | true => simp at h
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        · rename_i hcond
          rcases hcond with ⟨hx1, hk⟩
          have hsat := (hm_epnf m).mpr hm.1
          rw [he] at hsat
          rcases hsat with ⟨v, hv⟩
          have hm1 := checkExSuccEq_x1 p hx1 (extendEnv v (fun _ => m)) hv
          simp only [extendEnv] at hm1; omega
        · simp at h

/-! ## 6. `∃(∧)` elimination for `y1 = 0` (`0 = y1+y1`, `0 = y1*y1`, `y1 = y1+y1`) -/

def termSubstYZero : Term 1 → Term 0
  | .zero    => .zero
  | .var i   => if i.val == 0 then .zero else .var ⟨0, by omega⟩
  | .succ t  => .succ (termSubstYZero t)
  | .add a b => .add (termSubstYZero a) (termSubstYZero b)
  | .mul a b => .mul (termSubstYZero a) (termSubstYZero b)

theorem termSubstYZero_eval (t : Term 1) (m : Nat) :
    (termSubstYZero t).eval (fun _ => m) = t.eval (extendEnv 0 (fun _ => m)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with | 0 => rfl | 1 => rfl | iv' + 2 => omega
  | succ u ih => simp [termSubstYZero, Term.eval, ih]
  | add a b iha ihb => simp [termSubstYZero, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [termSubstYZero, Term.eval, iha, ihb]

def qfSubstYZero : QF 1 → QF 0
  | .eq a b  => .eq (termSubstYZero a) (termSubstYZero b)
  | .neq a b => .neq (termSubstYZero a) (termSubstYZero b)
  | .and a b => .and (qfSubstYZero a) (qfSubstYZero b)
  | .or a b  => .or (qfSubstYZero a) (qfSubstYZero b)

theorem qfSubstYZero_eval (q : QF 1) (m : Nat) :
    (qfSubstYZero q).eval (fun _ => m) ↔ q.eval (extendEnv 0 (fun _ => m)) := by
  induction q with
  | eq a b => simp [qfSubstYZero, QF.eval, termSubstYZero_eval]
  | neq a b => simp [qfSubstYZero, QF.eval, termSubstYZero_eval]
  | and a b iha ihb => simp [qfSubstYZero, QF.eval, iha, ihb]
  | or a b iha ihb => simp [qfSubstYZero, QF.eval, iha, ihb]

def isYEqZero (q : QF 1) : Bool :=
  let y : Term 1 := .var ⟨0, by omega⟩
  q == .eq .zero (.add y y) || q == .eq (.add y y) .zero ||
  q == .eq .zero (.mul y y) || q == .eq (.mul y y) .zero ||
  q == .eq y (.add y y) || q == .eq (.add y y) y

theorem isYEqZero_eval (q : QF 1) (h : isYEqZero q = true) (y m : Nat) :
    q.eval (extendEnv y (fun _ => m)) ↔ y = 0 := by
  unfold isYEqZero at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · simp [QF.eval, Term.eval, extendEnv]; omega
  · simp [QF.eval, Term.eval, extendEnv]
  · simp only [QF.eval, Term.eval, extendEnv]
    exact ⟨fun h1 => (Nat.mul_eq_zero.mp h1.symm).elim id id, fun h1 => by simp [h1]⟩
  · simp only [QF.eval, Term.eval, extendEnv]
    exact ⟨fun h1 => (Nat.mul_eq_zero.mp h1).elim id id, fun h1 => by simp [h1]⟩
  · simp [QF.eval, Term.eval, extendEnv]
  · simp [QF.eval, Term.eval, extendEnv]

def decideExAndYZero (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex false (.qf (.and c1 c2)) =>
    if isYEqZero c1 then decideAll12 k (qfToFormula (qfSubstYZero c2))
    else if isYEqZero c2 then decideAll12 k (qfToFormula (qfSubstYZero c1))
    else false
  | _ => false

theorem decideExAndYZero_sound (k : Nat) (φ : Formula 0) (h : decideExAndYZero k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  unfold decideExAndYZero at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h
    cases neg with
    | true => simp at h
    | false =>
      cases p with
      | qf q =>
        cases q with
        | and c1 c2 =>
          dsimp only at h
          have helper : ∀ (ca cb : QF 1), isYEqZero ca = true →
              (∀ n, (∃ v, ca.eval (extendEnv v (fun _ => n)) ∧ cb.eval (extendEnv v (fun _ => n))) ↔ Sat φ n) →
              decideAll12 k (qfToFormula (qfSubstYZero cb)) = true → m ≤ k := by
            intro ca cb hca hequiv hdec
            have heq : ∀ n, Sat (qfToFormula (qfSubstYZero cb)) n ↔ Sat φ n := by
              intro n; rw [← hequiv n]
              constructor
              · intro hn
                exact ⟨0, (isYEqZero_eval ca hca 0 n).mpr rfl, (qfSubstYZero_eval cb n).mp ((qfToFormula_eval _ _).mp hn)⟩
              · rintro ⟨v, hva, hvb⟩
                have hv0 : v = 0 := (isYEqZero_eval ca hca v n).mp hva
                subst hv0
                exact (qfToFormula_eval _ _).mpr ((qfSubstYZero_eval cb n).mpr hvb)
            exact decideAll12_sound k _ hdec m ⟨(heq m).mpr hm.1, fun n hn => hm.2 n ((heq n).mp hn)⟩
          have heq12 : ∀ n, (∃ v, c1.eval (extendEnv v (fun _ => n)) ∧ c2.eval (extendEnv v (fun _ => n))) ↔ Sat φ n := by
            intro n; have := hm_epnf n; rw [he] at this; exact this
          have heq21 : ∀ n, (∃ v, c2.eval (extendEnv v (fun _ => n)) ∧ c1.eval (extendEnv v (fun _ => n))) ↔ Sat φ n := by
            intro n; rw [← heq12 n]; exact ⟨fun ⟨v, h2, h1⟩ => ⟨v, h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
          split at h
          · rename_i hc; exact helper c1 c2 hc heq12 h
          · split at h
            · rename_i hc; exact helper c2 c1 hc heq21 h
            · simp at h
        | _ => simp at h
      | _ => simp at h

/-! ## 7. Combined `decideAll13` -/

def decideAll13 (k : Nat) (φ : Formula 0) : Bool :=
  decideAll12 k φ || decideEqOne k φ || decideExAndElim k φ ||
  decideExAllAllNeq13 φ || decideExAllEx13 φ ||
  decideSuccEq k φ || decideExAndYZero k φ

theorem decideAll13_sound (k : Nat) (φ : Formula 0) (h : decideAll13 k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  unfold decideAll13 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact decideAll12_sound k φ h1
  · exact decideEqOne_sound k φ h2
  · exact decideExAndElim_sound k φ h3
  · exact decideExAllAllNeq13_sound k φ h4
  · exact decideExAllEx13_sound k φ h5
  · exact decideSuccEq_sound k φ h6
  · exact decideExAndYZero_sound k φ h7

def holdoutsSafe13 (l : List (Formula 0)) : List (Formula 0) :=
  ((l.filter Formula.usesFreeVar).filter (fun f => !f.hasPrunableSafe)).filter (fun f => !decideAll13 18 f)

end RayoFOA
