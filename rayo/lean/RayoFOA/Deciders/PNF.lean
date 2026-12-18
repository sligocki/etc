import RayoFOA.Defs
import RayoFOA.Deciders.PolyPos
import RayoFOA.Deciders.UnivInst
import RayoFOA.Deciders.Verdict

/-!
# Prenex Normal Form (PNF) & Unified Quantifier Decider

Converts any `Formula d` into a `PNF d` (a prefix of `∀` / `∃` quantifiers over a
quantifier-free Negation Normal Form `QF` matrix with `=`, `≠`, `∧`, `∨`), proves
`Formula.eval_toPNF`, and provides unified structural `isAlwaysTrue` / `isAlwaysFalse`
and small-`x` domination deciders on `PNF`.
-/

namespace RayoFOA

/-! ## 1. `QF` (Negation Normal Form) and `PNF` -/

inductive QF (d : Nat) where
  | eq  : Term d → Term d → QF d
  | neq : Term d → Term d → QF d
  | and : QF d → QF d → QF d
  | or  : QF d → QF d → QF d
  deriving Repr, DecidableEq

def QF.eval {d : Nat} (env : Fin (d + 1) → Nat) : QF d → Prop
  | .eq a b  => a.eval env = b.eval env
  | .neq a b => a.eval env ≠ b.eval env
  | .and a b => a.eval env ∧ b.eval env
  | .or a b  => a.eval env ∨ b.eval env

def QF.neg {d : Nat} : QF d → QF d
  | .eq a b  => .neq a b
  | .neq a b => .eq a b
  | .and a b => .or a.neg b.neg
  | .or a b  => .and a.neg b.neg

theorem QF.eval_neg {d : Nat} (q : QF d) (env : Fin (d + 1) → Nat) :
    q.neg.eval env ↔ ¬ q.eval env := by
  induction q with
  | eq a b => simp [QF.neg, QF.eval]
  | neq a b => simp [QF.neg, QF.eval]
  | and a b iha ihb =>
    simp only [QF.neg, QF.eval, iha, ihb]
    exact ⟨fun h ⟨ha, hb⟩ => h.elim (fun na => na ha) (fun nb => nb hb),
           fun h => by
             match Classical.em (a.eval env) with
             | Or.inl ha => exact Or.inr (fun hb => h ⟨ha, hb⟩)
             | Or.inr na => exact Or.inl na⟩
  | or a b iha ihb =>
    simp only [QF.neg, QF.eval, iha, ihb]
    exact ⟨fun ⟨na, nb⟩ h => h.elim na nb,
           fun h => ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩⟩

inductive PNF : Nat → Type where
  | qf     : QF d → PNF d
  | all    : PNF (d + 1) → PNF d
  | ex     : PNF (d + 1) → PNF d

def PNF.eval : {d : Nat} → (Fin (d + 1) → Nat) → PNF d → Prop
  | _, env, .qf q  => q.eval env
  | _, env, .all p => ∀ v : Nat, p.eval (extendEnv v env)
  | _, env, .ex p  => ∃ v : Nat, p.eval (extendEnv v env)

def PNF.neg : {d : Nat} → PNF d → PNF d
  | _, .qf q  => .qf q.neg
  | _, .all p => .ex p.neg
  | _, .ex p  => .all p.neg

theorem PNF.eval_neg : {d : Nat} → (p : PNF d) → (env : Fin (d + 1) → Nat) →
    p.neg.eval env ↔ ¬ p.eval env
  | _, .qf q, env => q.eval_neg env
  | _, .all p, env => by
    simp only [PNF.neg, PNF.eval]
    constructor
    · rintro ⟨v, hv⟩ hall
      exact ((p.eval_neg (extendEnv v env)).mp hv) (hall v)
    · intro hnot
      match Classical.em (∃ v, ¬ p.eval (extendEnv v env)) with
      | Or.inl ⟨v, hv⟩ => exact ⟨v, (p.eval_neg (extendEnv v env)).mpr hv⟩
      | Or.inr h =>
        exfalso; apply hnot; intro v
        match Classical.em (p.eval (extendEnv v env)) with
        | Or.inl hp => exact hp
        | Or.inr hnp => exact absurd ⟨v, hnp⟩ h
  | _, .ex p, env => by
    simp only [PNF.neg, PNF.eval]
    constructor
    · intro hall ⟨v, hv⟩
      exact ((p.eval_neg (extendEnv v env)).mp (hall v)) hv
    · intro hnot v
      exact (p.eval_neg (extendEnv v env)).mpr (fun hv => hnot ⟨v, hv⟩)

/-! ## 2. Weakening (`lift0`: insert a new unused `var 0`) -/

def Term.liftAt {d : Nat} (k : Nat) : Term d → Term (d + 1)
  | .zero => .zero
  | .var i =>
    if i.val < k then .var ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    else .var ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  | .succ t => .succ (t.liftAt k)
  | .add a b => .add (a.liftAt k) (b.liftAt k)
  | .mul a b => .mul (a.liftAt k) (b.liftAt k)

def pnfInsertEnv {d : Nat} (k : Nat) (v : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 2) → Nat :=
  fun i =>
    if h : i.val < k then
      if h' : i.val < d + 1 then env ⟨i.val, h'⟩ else v
    else if i.val = k then v
    else env ⟨i.val - 1, by omega⟩

theorem pnfInsertEnv_zero {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    pnfInsertEnv 0 v env = extendEnv v env := by
  funext ⟨idx, hidx⟩
  cases idx with
  | zero => rfl
  | succ n => rfl

private theorem pnfInsertEnv_succ {d : Nat} (k : Nat) (hk : k ≤ d + 1) (v w : Nat) (env : Fin (d + 1) → Nat) :
    extendEnv w (pnfInsertEnv k v env) = pnfInsertEnv (k + 1) v (extendEnv w env) := by
  funext ⟨idx, hidx⟩
  cases idx with
  | zero => rfl
  | succ n =>
    simp only [extendEnv, pnfInsertEnv]
    by_cases h1 : n < k
    · have h1' : n + 1 < k + 1 := by omega
      have hlt1 : n < d + 1 := by omega
      have hlt2 : n + 1 < d + 2 := by omega
      simp [h1, h1', hlt1, hlt2]
    · have h1' : ¬ (n + 1 < k + 1) := by omega
      by_cases h2 : n = k
      · simp [h2]
      · cases n with
        | zero => omega
        | succ n' => simp [h1, h1', h2]

theorem Term.eval_liftAt {d : Nat} (k : Nat) (_hk : k ≤ d + 1) (t : Term d) (v : Nat) (env : Fin (d + 1) → Nat) :
    (t.liftAt k).eval (pnfInsertEnv k v env) = t.eval env := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.liftAt]
    split
    · rename_i h
      simp [Term.eval, pnfInsertEnv, h, i.isLt]
    · rename_i h
      have h1 : ¬ (i.val + 1 < k) := by omega
      have h2 : ¬ (i.val + 1 = k) := by omega
      simp [Term.eval, pnfInsertEnv, h1, h2]
  | succ s ih => simp [Term.liftAt, Term.eval, ih]
  | add a b iha ihb => simp [Term.liftAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.liftAt, Term.eval, iha, ihb]

def QF.liftAt {d : Nat} (k : Nat) : QF d → QF (d + 1)
  | .eq a b  => .eq (a.liftAt k) (b.liftAt k)
  | .neq a b => .neq (a.liftAt k) (b.liftAt k)
  | .and a b => .and (a.liftAt k) (b.liftAt k)
  | .or a b  => .or (a.liftAt k) (b.liftAt k)

theorem QF.eval_liftAt {d : Nat} (k : Nat) (hk : k ≤ d + 1) (q : QF d) (v : Nat) (env : Fin (d + 1) → Nat) :
    (q.liftAt k).eval (pnfInsertEnv k v env) ↔ q.eval env := by
  induction q with
  | eq a b => simp [QF.liftAt, QF.eval, Term.eval_liftAt k hk]
  | neq a b => simp [QF.liftAt, QF.eval, Term.eval_liftAt k hk]
  | and a b iha ihb => simp [QF.liftAt, QF.eval, iha, ihb]
  | or a b iha ihb => simp [QF.liftAt, QF.eval, iha, ihb]

def PNF.liftAt : {d : Nat} → Nat → PNF d → PNF (d + 1)
  | _, k, .qf q  => .qf (q.liftAt k)
  | _, k, .all p => .all (p.liftAt (k + 1))
  | _, k, .ex p  => .ex (p.liftAt (k + 1))

theorem PNF.eval_liftAt : {d : Nat} → (k : Nat) → (hk : k ≤ d + 1) → (p : PNF d) → (v : Nat) →
    (env : Fin (d + 1) → Nat) → (p.liftAt k).eval (pnfInsertEnv k v env) ↔ p.eval env
  | _, k, hk, .qf q, v, env => q.eval_liftAt k hk v env
  | _, k, hk, .all p, v, env => by
    simp only [PNF.liftAt, PNF.eval]
    constructor
    · intro h w; exact (p.eval_liftAt (k + 1) (by omega) v (extendEnv w env)).mp (by rw [← pnfInsertEnv_succ k hk]; exact h w)
    · intro h w; rw [pnfInsertEnv_succ k hk]; exact (p.eval_liftAt (k + 1) (by omega) v (extendEnv w env)).mpr (h w)
  | _, k, hk, .ex p, v, env => by
    simp only [PNF.liftAt, PNF.eval]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, (p.eval_liftAt (k + 1) (by omega) v (extendEnv w env)).mp (by rw [← pnfInsertEnv_succ k hk]; exact hw)⟩
    · rintro ⟨w, hw⟩; exact ⟨w, by rw [pnfInsertEnv_succ k hk]; exact (p.eval_liftAt (k + 1) (by omega) v (extendEnv w env)).mpr hw⟩

theorem PNF.eval_lift0 {d : Nat} (p : PNF d) (v : Nat) (env : Fin (d + 1) → Nat) :
    (p.liftAt 0).eval (extendEnv v env) ↔ p.eval env := by
  rw [← pnfInsertEnv_zero]; exact p.eval_liftAt 0 (Nat.zero_le _) v env

/-! ## 3. Conjunction & `Formula.toPNF` -/

/-- Pull quantifiers out of `a ∧ b` (structural on `a` then `b`). -/
def PNF.andQF : {d : Nat} → QF d → PNF d → PNF d
  | _, a, .qf b  => .qf (.and a b)
  | _, a, .all b => .all (PNF.andQF (a.liftAt 0) b)
  | _, a, .ex b  => .ex (PNF.andQF (a.liftAt 0) b)

theorem PNF.eval_andQF : {d : Nat} → (a : QF d) → (b : PNF d) → (env : Fin (d + 1) → Nat) →
    (PNF.andQF a b).eval env ↔ a.eval env ∧ b.eval env
  | _, a, .qf b, env => Iff.rfl
  | _, a, .all b, env => by
    simp only [PNF.andQF, PNF.eval]
    constructor
    · intro h
      have h0 := (PNF.eval_andQF (a.liftAt 0) b (extendEnv 0 env)).mp (h 0)
      have ha0 : a.eval env := (QF.eval_liftAt 0 (Nat.zero_le _) a 0 env).mp (by rw [pnfInsertEnv_zero]; exact h0.1)
      exact ⟨ha0, fun v => ((PNF.eval_andQF (a.liftAt 0) b (extendEnv v env)).mp (h v)).2⟩
    · rintro ⟨ha, hb⟩ v
      exact (PNF.eval_andQF (a.liftAt 0) b (extendEnv v env)).mpr
        ⟨by rw [← pnfInsertEnv_zero]; exact (QF.eval_liftAt 0 (Nat.zero_le _) a v env).mpr ha, hb v⟩
  | _, a, .ex b, env => by
    simp only [PNF.andQF, PNF.eval]
    constructor
    · rintro ⟨v, hv⟩
      have h := (PNF.eval_andQF (a.liftAt 0) b (extendEnv v env)).mp hv
      have ha0 : a.eval env := (QF.eval_liftAt 0 (Nat.zero_le _) a v env).mp (by rw [pnfInsertEnv_zero]; exact h.1)
      exact ⟨ha0, v, h.2⟩
    · rintro ⟨ha, v, hb⟩
      exact ⟨v, (PNF.eval_andQF (a.liftAt 0) b (extendEnv v env)).mpr
        ⟨by rw [← pnfInsertEnv_zero]; exact (QF.eval_liftAt 0 (Nat.zero_le _) a v env).mpr ha, hb⟩⟩

def PNF.and : {d : Nat} → PNF d → PNF d → PNF d
  | _, .qf a, b  => PNF.andQF a b
  | _, .all a, b => .all (PNF.and a (b.liftAt 0))
  | _, .ex a, b  => .ex (PNF.and a (b.liftAt 0))

theorem PNF.eval_and : {d : Nat} → (a b : PNF d) → (env : Fin (d + 1) → Nat) →
    (PNF.and a b).eval env ↔ a.eval env ∧ b.eval env
  | _, .qf a, b, env => PNF.eval_andQF a b env
  | _, .all a, b, env => by
    simp only [PNF.and, PNF.eval]
    constructor
    · intro h
      have h0 := (PNF.eval_and a (b.liftAt 0) (extendEnv 0 env)).mp (h 0)
      rw [PNF.eval_lift0] at h0
      exact ⟨fun v => ((PNF.eval_and a (b.liftAt 0) (extendEnv v env)).mp (h v)).1, h0.2⟩
    · rintro ⟨ha, hb⟩ v
      exact (PNF.eval_and a (b.liftAt 0) (extendEnv v env)).mpr
        ⟨ha v, (PNF.eval_lift0 b v env).mpr hb⟩
  | _, .ex a, b, env => by
    simp only [PNF.and, PNF.eval]
    constructor
    · rintro ⟨v, hv⟩
      have h := (PNF.eval_and a (b.liftAt 0) (extendEnv v env)).mp hv
      rw [PNF.eval_lift0] at h
      exact ⟨⟨v, h.1⟩, h.2⟩
    · rintro ⟨⟨v, ha⟩, hb⟩
      exact ⟨v, (PNF.eval_and a (b.liftAt 0) (extendEnv v env)).mpr
        ⟨ha, (PNF.eval_lift0 b v env).mpr hb⟩⟩

def Formula.toPNF {d : Nat} : Formula d → PNF d
  | .eq a b  => .qf (.eq a b)
  | .not f   => f.toPNF.neg
  | .and a b => PNF.and a.toPNF b.toPNF
  | .ex f    => .ex f.toPNF

theorem Formula.eval_toPNF {d : Nat} (φ : Formula d) (env : Fin (d + 1) → Nat) :
    φ.toPNF.eval env ↔ φ.eval env := by
  induction φ with
  | eq a b => exact Iff.rfl
  | not f ih => simp [Formula.toPNF, PNF.eval_neg, Formula.eval, ih]
  | and a b iha ihb => simp [Formula.toPNF, PNF.eval_and, Formula.eval, iha, ihb]
  | ex f ih =>
    simp only [Formula.toPNF, PNF.eval, Formula.eval]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, (ih _).mp hv⟩, fun ⟨v, hv⟩ => ⟨v, (ih _).mpr hv⟩⟩

/-! ## 4. Substitution (`substAt k r`: eliminate `var k` by replacing with `r`) -/

def Term.substAt {d : Nat} (k : Nat) (r : Term d) : Term (d + 1) → Term d
  | .zero => .zero
  | .var i =>
    if h : i.val < k then
      if h' : i.val < d + 1 then .var ⟨i.val, h'⟩ else r
    else if i.val = k then r
    else .var ⟨i.val - 1, by omega⟩
  | .succ t => .succ (Term.substAt k r t)
  | .add a b => .add (Term.substAt k r a) (Term.substAt k r b)
  | .mul a b => .mul (Term.substAt k r a) (Term.substAt k r b)

theorem Term.eval_substAt {d : Nat} (k : Nat) (r : Term d) (t : Term (d + 1)) (env : Fin (d + 1) → Nat) :
    (Term.substAt k r t).eval env = t.eval (pnfInsertEnv k (r.eval env) env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.substAt]
    split
    · rename_i h
      split
      · rename_i h'; simp [Term.eval, pnfInsertEnv, h, h']
      · rename_i h'; simp [Term.eval, pnfInsertEnv, h, h']
    · rename_i h
      split
      · rename_i h2; simp [Term.eval, pnfInsertEnv, h2]
      · rename_i h2; simp [Term.eval, pnfInsertEnv, h, h2]
  | succ s ih => simp [Term.substAt, Term.eval, ih]
  | add a b iha ihb => simp [Term.substAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substAt, Term.eval, iha, ihb]

def QF.substAt {d : Nat} (k : Nat) (r : Term d) : QF (d + 1) → QF d
  | .eq a b  => .eq (Term.substAt k r a) (Term.substAt k r b)
  | .neq a b => .neq (Term.substAt k r a) (Term.substAt k r b)
  | .and a b => .and (QF.substAt k r a) (QF.substAt k r b)
  | .or a b  => .or (QF.substAt k r a) (QF.substAt k r b)

theorem QF.eval_substAt {d : Nat} (k : Nat) (r : Term d) (q : QF (d + 1)) (env : Fin (d + 1) → Nat) :
    (QF.substAt k r q).eval env ↔ q.eval (pnfInsertEnv k (r.eval env) env) := by
  induction q with
  | eq a b => simp [QF.substAt, QF.eval, Term.eval_substAt]
  | neq a b => simp [QF.substAt, QF.eval, Term.eval_substAt]
  | and a b iha ihb => simp [QF.substAt, QF.eval, iha, ihb]
  | or a b iha ihb => simp [QF.substAt, QF.eval, iha, ihb]

def PNF.substAtAux : {d : Nat} → Nat → Nat → Term d → PNF (d + 1) → PNF d
  | _, _, k, r, .qf q  => .qf (QF.substAt k r q)
  | _, 0, _, _, _      => .qf (.eq .zero .zero)
  | _, fuel + 1, k, r, .all p => .all (PNF.substAtAux fuel (k + 1) (r.liftAt 0) p)
  | _, fuel + 1, k, r, .ex p  => .ex (PNF.substAtAux fuel (k + 1) (r.liftAt 0) p)

def PNF.depth : {d : Nat} → PNF d → Nat
  | _, .qf _  => 0
  | _, .all p => p.depth + 1
  | _, .ex p  => p.depth + 1

def PNF.substAt {d : Nat} (k : Nat) (r : Term d) (p : PNF (d + 1)) : PNF d :=
  PNF.substAtAux p.depth k r p

private theorem PNF.eval_substAtAux : {d : Nat} → (fuel : Nat) → (k : Nat) → (hk : k ≤ d + 1) →
    (r : Term d) → (p : PNF (d + 1)) → (hfuel : p.depth ≤ fuel) →
    (env : Fin (d + 1) → Nat) → (PNF.substAtAux fuel k r p).eval env ↔ p.eval (pnfInsertEnv k (r.eval env) env)
  | _, _, k, _, r, .qf q, _, env => by simp only [PNF.substAtAux, PNF.eval]; exact QF.eval_substAt k r q env
  | _, 0, _, _, _, .all _, hfuel, _ => by simp [PNF.depth] at hfuel
  | _, 0, _, _, _, .ex _, hfuel, _ => by simp [PNF.depth] at hfuel
  | _, fuel + 1, k, hk, r, .all p, hfuel, env => by
    simp only [PNF.substAtAux, PNF.eval]
    have hlift : ∀ w, (r.liftAt 0).eval (extendEnv w env) = r.eval env := fun w => by
      rw [← pnfInsertEnv_zero]; exact r.eval_liftAt 0 (Nat.zero_le _) w env
    have hd : p.depth ≤ fuel := by simp [PNF.depth] at hfuel; omega
    constructor
    · intro h w
      have hw := (PNF.eval_substAtAux fuel (k + 1) (by omega) (r.liftAt 0) p hd (extendEnv w env)).mp (h w)
      rw [hlift w, ← pnfInsertEnv_succ k hk] at hw; exact hw
    · intro h w
      refine (PNF.eval_substAtAux fuel (k + 1) (by omega) (r.liftAt 0) p hd (extendEnv w env)).mpr ?_
      rw [hlift w, ← pnfInsertEnv_succ k hk]; exact h w
  | _, fuel + 1, k, hk, r, .ex p, hfuel, env => by
    simp only [PNF.substAtAux, PNF.eval]
    have hlift : ∀ w, (r.liftAt 0).eval (extendEnv w env) = r.eval env := fun w => by
      rw [← pnfInsertEnv_zero]; exact r.eval_liftAt 0 (Nat.zero_le _) w env
    have hd : p.depth ≤ fuel := by simp [PNF.depth] at hfuel; omega
    constructor
    · rintro ⟨w, hw⟩
      have hw' := (PNF.eval_substAtAux fuel (k + 1) (by omega) (r.liftAt 0) p hd (extendEnv w env)).mp hw
      rw [hlift w, ← pnfInsertEnv_succ k hk] at hw'; exact ⟨w, hw'⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, (PNF.eval_substAtAux fuel (k + 1) (by omega) (r.liftAt 0) p hd (extendEnv w env)).mpr ?_⟩
      rw [hlift w, ← pnfInsertEnv_succ k hk]; exact hw

theorem PNF.eval_substAt {d : Nat} (k : Nat) (hk : k ≤ d + 1) (r : Term d) (p : PNF (d + 1))
    (env : Fin (d + 1) → Nat) : (PNF.substAt k r p).eval env ↔ p.eval (pnfInsertEnv k (r.eval env) env) :=
  PNF.eval_substAtAux p.depth k hk r p (Nat.le_refl _) env

theorem PNF.eval_subst0 {d : Nat} (r : Term d) (p : PNF (d + 1)) (env : Fin (d + 1) → Nat) :
    (PNF.substAt 0 r p).eval env ↔ p.eval (extendEnv (r.eval env) env) := by
  rw [← pnfInsertEnv_zero]; exact PNF.eval_substAt 0 (Nat.zero_le _) r p env

/-! ## 5. Unified `QF` & `PNF` Validity / Unsatisfiability Deciders -/

/-- Algebraic simplification of a `Term d` after instantiation (`0 + t`, `1 * t`, `0 * t`, etc.). -/
def Term.simp {d : Nat} : Term d → Term d
  | .zero => .zero
  | .var i => .var i
  | .succ t => .succ t.simp
  | .add a b =>
    match a.simp, b.simp with
    | .zero, b' => b'
    | a', .zero => a'
    | .succ a', b' => .succ (.add a' b')
    | a', .succ b' => .succ (.add a' b')
    | a', b' => .add a' b'
  | .mul a b =>
    match a.simp, b.simp with
    | .zero, _ => .zero
    | _, .zero => .zero
    | .succ .zero, b' => b'
    | a', .succ .zero => a'
    | a', b' => .mul a' b'

theorem Term.eval_simp {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    t.simp.eval env = t.eval env := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ s ih => simp [Term.simp, Term.eval, ih]
  | add a b iha ihb =>
    simp only [Term.simp, Term.eval]
    rw [← iha, ← ihb]
    cases a.simp <;> cases b.simp <;> simp [Term.eval] <;> omega
  | mul a b iha ihb =>
    simp only [Term.simp, Term.eval]
    rw [← iha, ← ihb]
    cases ha : a.simp with
    | zero => simp [Term.eval]
    | succ a' =>
      cases a' with
      | zero => cases b.simp <;> simp [Term.eval]
      | var _ | succ _ | add _ _ | mul _ _ =>
        cases hb : b.simp with
        | zero => simp [Term.eval]
        | succ b' =>
          cases b' <;> simp [Term.eval]
        | var _ | add _ _ | mul _ _ => simp [Term.eval]
    | var _ | add _ _ | mul _ _ =>
      cases hb : b.simp with
      | zero => simp [Term.eval]
      | succ b' => cases b' <;> simp [Term.eval]
      | var _ | add _ _ | mul _ _ => simp [Term.eval]

/-- Lower a `Term (d + 1)` that does not use `var 0` to `Term d`. -/
def Term.lower0? {d : Nat} : Term (d + 1) → Option (Term d)
  | .zero => some .zero
  | .var ⟨0, _⟩ => none
  | .var ⟨i + 1, h⟩ => some (.var ⟨i, Nat.lt_of_succ_lt_succ h⟩)
  | .succ t => (t.lower0?).map .succ
  | .add a b =>
    match a.lower0?, b.lower0? with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match a.lower0?, b.lower0? with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

/-- Lower a `Term (d + k)` that does not use `var 0 .. var (k - 1)` down to `Term d`. -/
def Term.lowerAt? {d : Nat} (k : Nat) : Term (d + k) → Option (Term d)
  | .zero => some .zero
  | .var i =>
    if h : k ≤ i.val then some (.var ⟨i.val - k, by omega⟩) else none
  | .succ t => (t.lowerAt? k).map .succ
  | .add a b =>
    match a.lowerAt? k, b.lowerAt? k with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match a.lowerAt? k, b.lowerAt? k with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

/-- Collect candidate witness terms `t : Term d` for `var k` from `var k = t` or `var k ≠ t` in `QF (d + k + 1)`. -/
def QF.varKWitnesses {d : Nat} (k : Nat) : QF (d + k + 1) → List (Term d)
  | .eq a b | .neq a b =>
    let vk : Term (d + k + 1) := .var ⟨k, by omega⟩
    (if a == vk then match b.lowerAt? (k + 1) with | some t => [t] | none => [] else []) ++
    (if b == vk then match a.lowerAt? (k + 1) with | some t => [t] | none => [] else [])
  | .and a b | .or a b => a.varKWitnesses k ++ b.varKWitnesses k

def PNF.varKWitnessesAux {d : Nat} : (fuel : Nat) → (k : Nat) → PNF (d + k + 1) → List (Term d)
  | 0, _, _ => []
  | _, k, .qf q  => q.varKWitnesses k
  | fuel + 1, k, .all p => PNF.varKWitnessesAux fuel (k + 1) p
  | fuel + 1, k, .ex p  => PNF.varKWitnessesAux fuel (k + 1) p

def PNF.var0Witnesses {d : Nat} (p : PNF (d + 1)) : List (Term d) :=
  PNF.varKWitnessesAux 8 0 p

/-- True if `q : QF d` holds for ALL environments `env`. -/
def QF.isAlwaysTrue {d : Nat} : QF d → Bool
  | .eq a b  =>
    let a' := a.simp; let b' := b.simp
    a' == b'
  | .neq a b =>
    let a' := a.simp; let b' := b.simp
    a'.gtTerm2 b' || b'.gtTerm2 a' || eqProdOneUnsat a' b'
  | .and a b => a.isAlwaysTrue && b.isAlwaysTrue
  | .or a b  => a.isAlwaysTrue || b.isAlwaysTrue || (a == b.neg) || (a.neg == b)

/-- True if `q : QF d` is FALSE for ALL environments `env`. -/
def QF.isAlwaysFalse {d : Nat} : QF d → Bool
  | .eq a b  =>
    let a' := a.simp; let b' := b.simp
    a'.gtTerm2 b' || b'.gtTerm2 a' || eqProdOneUnsat a' b'
  | .neq a b =>
    let a' := a.simp; let b' := b.simp
    a' == b'
  | .and a b => a.isAlwaysFalse || b.isAlwaysFalse || (a == b.neg) || (a.neg == b)
  | .or a b  => a.isAlwaysFalse && b.isAlwaysFalse

theorem QF.eval_of_isAlwaysTrue {d : Nat} (q : QF d) (h : q.isAlwaysTrue = true)
    (env : Fin (d + 1) → Nat) : q.eval env := by
  induction q with
  | eq a b =>
    simp only [QF.isAlwaysTrue, beq_iff_eq] at h
    simp only [QF.eval, ← Term.eval_simp a env, ← Term.eval_simp b env, h]
  | neq a b =>
    simp only [QF.isAlwaysTrue, Bool.or_eq_true] at h
    simp only [QF.eval, ← Term.eval_simp a env, ← Term.eval_simp b env]
    rcases h with (h1 | h2) | h3
    · have := Term.eval_gtTerm2 a.simp b.simp h1 env; omega
    · have := Term.eval_gtTerm2 b.simp a.simp h2 env; omega
    · exact eqProdOneUnsat_sound a.simp b.simp h3 env
  | and a b iha ihb =>
    simp only [QF.isAlwaysTrue, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb =>
    simp only [QF.isAlwaysTrue, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h1 | h2) | h3) | h4
    · exact Or.inl (iha h1)
    · exact Or.inr (ihb h2)
    · subst h3
      match Classical.em (b.eval env) with
      | Or.inl hb => exact Or.inr hb
      | Or.inr hnb => exact Or.inl ((b.eval_neg env).mpr hnb)
    · subst h4
      match Classical.em (a.eval env) with
      | Or.inl ha => exact Or.inl ha
      | Or.inr hna => exact Or.inr ((a.eval_neg env).mpr hna)

theorem QF.not_eval_of_isAlwaysFalse {d : Nat} (q : QF d) (h : q.isAlwaysFalse = true)
    (env : Fin (d + 1) → Nat) : ¬ q.eval env := by
  induction q with
  | eq a b =>
    simp only [QF.isAlwaysFalse, Bool.or_eq_true] at h
    simp only [QF.eval, ← Term.eval_simp a env, ← Term.eval_simp b env]
    rcases h with (h1 | h2) | h3
    · have := Term.eval_gtTerm2 a.simp b.simp h1 env; omega
    · have := Term.eval_gtTerm2 b.simp a.simp h2 env; omega
    · exact eqProdOneUnsat_sound a.simp b.simp h3 env
  | neq a b =>
    simp only [QF.isAlwaysFalse, beq_iff_eq] at h
    simp only [QF.eval, ← Term.eval_simp a env, ← Term.eval_simp b env, h]
    exact fun hne => hne rfl
  | and a b iha ihb =>
    simp only [QF.isAlwaysFalse, Bool.or_eq_true, beq_iff_eq] at h
    rintro ⟨ha, hb⟩
    rcases h with ((h1 | h2) | h3) | h4
    · exact iha h1 ha
    · exact ihb h2 hb
    · subst h3; exact ((b.eval_neg env).mp ha) hb
    · subst h4; exact ((a.eval_neg env).mp hb) ha
  | or a b iha ihb =>
    simp only [QF.isAlwaysFalse, Bool.and_eq_true] at h
    rintro (ha | hb)
    · exact iha h.1 ha
    · exact ihb h.2 hb

def baseTerms (d : Nat) : List (Term d) :=
  [ .zero, .succ .zero, .var ⟨d, Nat.lt_succ_self d⟩, .succ (.var ⟨d, Nat.lt_succ_self d⟩) ] ++
  (List.finRange d).map fun i => .var ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def PNF.qdepth : {d : Nat} → PNF d → Nat
  | _, .qf _  => 0
  | _, .all p => p.qdepth + 1
  | _, .ex p  => p.qdepth + 1

/-- Structurally recursive on `fuel : Nat`: true if `p` holds for ALL environments `env`. -/
def PNF.isAlwaysTrueAux : Nat → {d : Nat} → PNF d → Bool
  | _, _, .qf q  => q.isAlwaysTrue
  | 0, _, _      => false
  | fuel + 1, _, .all p => PNF.isAlwaysTrueAux fuel p
  | fuel + 1, d, .ex p  =>
    (p.var0Witnesses ++ baseTerms d).any fun r => PNF.isAlwaysTrueAux fuel (PNF.substAt 0 r p)

/-- Structurally recursive on `fuel : Nat`: true if `p` is FALSE for ALL environments `env`. -/
def PNF.isAlwaysFalseAux : Nat → {d : Nat} → PNF d → Bool
  | _, _, .qf q  => q.isAlwaysFalse
  | 0, _, _      => false
  | fuel + 1, _, .ex p  => PNF.isAlwaysFalseAux fuel p
  | fuel + 1, d, .all p =>
    (p.var0Witnesses ++ baseTerms d).any fun r => PNF.isAlwaysFalseAux fuel (PNF.substAt 0 r p)

def PNF.isAlwaysTrue {d : Nat} (p : PNF d) : Bool := PNF.isAlwaysTrueAux p.qdepth p
def PNF.isAlwaysFalse {d : Nat} (p : PNF d) : Bool := PNF.isAlwaysFalseAux p.qdepth p

theorem PNF.eval_of_isAlwaysTrueAux : (fuel : Nat) → {d : Nat} → (p : PNF d) →
    PNF.isAlwaysTrueAux fuel p = true → (env : Fin (d + 1) → Nat) → p.eval env
  | 0, _, .qf q, h, env => q.eval_of_isAlwaysTrue h env
  | _ + 1, _, .qf q, h, env => q.eval_of_isAlwaysTrue h env
  | 0, _, .all _, h, _ => by simp [PNF.isAlwaysTrueAux] at h
  | 0, _, .ex _, h, _ => by simp [PNF.isAlwaysTrueAux] at h
  | fuel + 1, _, .all p, h, env => fun v => PNF.eval_of_isAlwaysTrueAux fuel p h (extendEnv v env)
  | fuel + 1, d, .ex p, h, env => by
    simp only [PNF.isAlwaysTrueAux, List.any_eq_true] at h
    obtain ⟨r, _, hr⟩ := h
    exact ⟨r.eval env, (PNF.eval_subst0 r p env).mp (PNF.eval_of_isAlwaysTrueAux fuel (PNF.substAt 0 r p) hr env)⟩

theorem PNF.not_eval_of_isAlwaysFalseAux : (fuel : Nat) → {d : Nat} → (p : PNF d) →
    PNF.isAlwaysFalseAux fuel p = true → (env : Fin (d + 1) → Nat) → ¬ p.eval env
  | 0, _, .qf q, h, env => q.not_eval_of_isAlwaysFalse h env
  | _ + 1, _, .qf q, h, env => q.not_eval_of_isAlwaysFalse h env
  | 0, _, .all _, h, _ => by simp [PNF.isAlwaysFalseAux] at h
  | 0, _, .ex _, h, _ => by simp [PNF.isAlwaysFalseAux] at h
  | fuel + 1, _, .ex p, h, env => fun ⟨v, hv⟩ => PNF.not_eval_of_isAlwaysFalseAux fuel p h (extendEnv v env) hv
  | fuel + 1, d, .all p, h, env => by
    simp only [PNF.isAlwaysFalseAux, List.any_eq_true] at h
    obtain ⟨r, _, hr⟩ := h
    intro hall
    exact PNF.not_eval_of_isAlwaysFalseAux fuel (PNF.substAt 0 r p) hr env ((PNF.eval_subst0 r p env).mpr (hall (r.eval env)))

theorem PNF.eval_of_isAlwaysTrue {d : Nat} (p : PNF d) (h : p.isAlwaysTrue = true)
    (env : Fin (d + 1) → Nat) : p.eval env :=
  PNF.eval_of_isAlwaysTrueAux p.qdepth p h env

theorem PNF.not_eval_of_isAlwaysFalse {d : Nat} (p : PNF d) (h : p.isAlwaysFalse = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env :=
  PNF.not_eval_of_isAlwaysFalseAux p.qdepth p h env

/-! ## 6. Top-level `decidePNF k` -/

/-- Specialize `x` (`Fin.last d`) to constant `c : Nat` in a `Term d`. -/
def Term.substX {d : Nat} (c : Nat) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then Term.numeralAt d c else .var i
  | .succ t => .succ (t.substX c)
  | .add a b => .add (a.substX c) (b.substX c)
  | .mul a b => .mul (a.substX c) (b.substX c)

theorem Term.eval_substX {d : Nat} (c : Nat) (t : Term d) (env : Fin (d + 1) → Nat)
    (hx : env ⟨d, Nat.lt_succ_self d⟩ = c) : (t.substX c).eval env = t.eval env := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.substX]
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq
      have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext heq
      subst hi; simp [Term.eval_numeralAt, Term.eval, hx]
    · rfl
  | succ s ih => simp [Term.substX, Term.eval, ih]
  | add a b iha ihb => simp [Term.substX, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substX, Term.eval, iha, ihb]

def QF.substX {d : Nat} (c : Nat) : QF d → QF d
  | .eq a b  => .eq (a.substX c) (b.substX c)
  | .neq a b => .neq (a.substX c) (b.substX c)
  | .and a b => .and (a.substX c) (b.substX c)
  | .or a b  => .or (a.substX c) (b.substX c)

theorem QF.eval_substX {d : Nat} (c : Nat) (q : QF d) (env : Fin (d + 1) → Nat)
    (hx : env ⟨d, Nat.lt_succ_self d⟩ = c) : (q.substX c).eval env ↔ q.eval env := by
  induction q with
  | eq a b => simp [QF.substX, QF.eval, Term.eval_substX c _ env hx]
  | neq a b => simp [QF.substX, QF.eval, Term.eval_substX c _ env hx]
  | and a b iha ihb => simp [QF.substX, QF.eval, iha, ihb]
  | or a b iha ihb => simp [QF.substX, QF.eval, iha, ihb]

def PNF.substX : {d : Nat} → Nat → PNF d → PNF d
  | _, c, .qf q  => .qf (q.substX c)
  | _, c, .all p => .all (p.substX c)
  | _, c, .ex p  => .ex (p.substX c)

theorem PNF.eval_substX : {d : Nat} → (c : Nat) → (p : PNF d) → (env : Fin (d + 1) → Nat) →
    env ⟨d, Nat.lt_succ_self d⟩ = c → ((p.substX c).eval env ↔ p.eval env)
  | _, c, .qf q, env, hx => q.eval_substX c env hx
  | _, c, .all p, env, hx => by
    simp only [PNF.substX, PNF.eval]
    exact ⟨fun h v => (p.eval_substX c (extendEnv v env) hx).mp (h v),
           fun h v => (p.eval_substX c (extendEnv v env) hx).mpr (h v)⟩
  | _, c, .ex p, env, hx => by
    simp only [PNF.substX, PNF.eval]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, (p.eval_substX c (extendEnv v env) hx).mp hv⟩,
           fun ⟨v, hv⟩ => ⟨v, (p.eval_substX c (extendEnv v env) hx).mpr hv⟩⟩

/-- Soundness of `Term.lower0?`: if `t.lower0? = some t'`, then `t.eval (extendEnv v env) = t'.eval env`. -/
private theorem Term.eval_lower0? {d : Nat} (t : Term (d + 1)) (t' : Term d)
    (h : t.lower0? = some t') (v : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v env) = t'.eval env := by
  induction t generalizing t' with
  | zero => simp [Term.lower0?] at h; subst h; rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.lower0?] at h
    | succ n => simp [Term.lower0?] at h; subst h; rfl
  | succ s ih =>
    simp only [Term.lower0?, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h; simp [Term.eval, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.lower0?] at h
    cases ha : a.lower0? with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lower0? with
      | none => simp [ha, hb] at h
      | some b' => simp [ha, hb] at h; subst h; simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.lower0?] at h
    cases ha : a.lower0? with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lower0? with
      | none => simp [ha, hb] at h
      | some b' => simp [ha, hb] at h; subst h; simp [Term.eval, iha a' ha, ihb b' hb]

/-- Extract a binding `var 0 = t` (or `t = var 0`) from a top-level conjunction in `QF (d + 1)`. -/
def QF.extractVar0Eq {d : Nat} : QF (d + 1) → Option (Term d × QF (d + 1))
  | .and (.eq a b) q =>
    let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
    if a == v0 then match b.lower0? with | some t => some (t, q) | none => none
    else if b == v0 then match a.lower0? with | some t => some (t, q) | none => none
    else none
  | .and q (.eq a b) =>
    let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
    if a == v0 then match b.lower0? with | some t => some (t, q) | none => none
    else if b == v0 then match a.lower0? with | some t => some (t, q) | none => none
    else none
  | _ => none

private theorem QF.eval_extractVar0Eq {d : Nat} (q : QF (d + 1)) (t : Term d) (rest : QF (d + 1))
    (h : q.extractVar0Eq = some (t, rest)) (env : Fin (d + 1) → Nat) :
    (∃ v : Nat, q.eval (extendEnv v env)) ↔ (QF.substAt 0 t rest).eval env := by
  have heq_case : ∀ (a b : Term (d + 1)) (r : QF (d + 1)),
      ((if a == .var ⟨0, Nat.zero_lt_succ _⟩ then match b.lower0? with | some t' => some (t', r) | none => none
        else if b == .var ⟨0, Nat.zero_lt_succ _⟩ then match a.lower0? with | some t' => some (t', r) | none => none
        else none) = some (t, rest)) →
      ((∃ v : Nat, a.eval (extendEnv v env) = b.eval (extendEnv v env) ∧ r.eval (extendEnv v env)) ↔
        (QF.substAt 0 t rest).eval env) := by
    intro a b r hc
    split at hc
    · rename_i ha; simp only [beq_iff_eq] at ha; subst ha
      cases hb : b.lower0? with
      | none => simp [hb] at hc
      | some t' =>
        simp [hb] at hc; rcases hc with ⟨rfl, rfl⟩
        rw [QF.eval_substAt, pnfInsertEnv_zero]
        constructor
        · rintro ⟨v, hv, hr⟩
          have hvt : v = t'.eval env := by
            have := Term.eval_lower0? b t' hb v env
            simp only [Term.eval, extendEnv] at hv; omega
          subst hvt; exact hr
        · intro hr
          exact ⟨t'.eval env, by simp only [Term.eval, extendEnv]; exact (Term.eval_lower0? b t' hb _ env).symm, hr⟩
    · split at hc
      · rename_i hb; simp only [beq_iff_eq] at hb; subst hb
        cases ha : a.lower0? with
        | none => simp [ha] at hc
        | some t' =>
          simp [ha] at hc; rcases hc with ⟨rfl, rfl⟩
          rw [QF.eval_substAt, pnfInsertEnv_zero]
          constructor
          · rintro ⟨v, hv, hr⟩
            have hvt : v = t'.eval env := by
              have := Term.eval_lower0? a t' ha v env
              simp only [Term.eval, extendEnv] at hv; omega
            subst hvt; exact hr
          · intro hr
            exact ⟨t'.eval env, by simp only [Term.eval, extendEnv]; exact Term.eval_lower0? a t' ha _ env, hr⟩
      · simp at hc
  match q with
  | .and (.eq a b) r => exact heq_case a b r h
  | .and (.neq a b) (.eq c e) | .and (.and a b) (.eq c e) | .and (.or a b) (.eq c e) =>
    have h' := heq_case c e _ h
    rw [← h']
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
  | .eq _ _ | .neq _ _ | .or _ _
  | .and (.neq _ _) (.neq _ _) | .and (.neq _ _) (.and _ _) | .and (.neq _ _) (.or _ _)
  | .and (.and _ _) (.neq _ _) | .and (.and _ _) (.and _ _) | .and (.and _ _) (.or _ _)
  | .and (.or _ _) (.neq _ _) | .and (.or _ _) (.and _ _) | .and (.or _ _) (.or _ _) =>
    simp [QF.extractVar0Eq] at h

/-- Eliminate binding existentials `∃y. (y = t ∧ Q)` → `Q[y := t]` inside a `PNF`. -/
def PNF.elimEq : {d : Nat} → PNF d → PNF d
  | _, .qf q => .qf q
  | _, .all p => .all p.elimEq
  | _, .ex p =>
    match p.elimEq with
    | .qf q =>
      match q.extractVar0Eq with
      | some (t, rest) => .qf (QF.substAt 0 t rest)
      | none => .ex (.qf q)
    | p' => .ex p'

theorem PNF.eval_elimEq : {d : Nat} → (p : PNF d) → (env : Fin (d + 1) → Nat) →
    p.elimEq.eval env ↔ p.eval env
  | _, .qf q, _ => Iff.rfl
  | _, .all p, env => by
    simp only [PNF.elimEq, PNF.eval]
    exact ⟨fun h v => (p.eval_elimEq (extendEnv v env)).mp (h v),
           fun h v => (p.eval_elimEq (extendEnv v env)).mpr (h v)⟩
  | _, .ex p, env => by
    simp only [PNF.elimEq]
    cases hp : p.elimEq with
    | qf q =>
      cases hq : q.extractVar0Eq with
      | none =>
        simp only [hq, PNF.eval]
        exact exists_congr fun v => by
          have := p.eval_elimEq (extendEnv v env)
          rw [hp] at this; exact this
      | some pair =>
        rcases pair with ⟨t, rest⟩
        simp only [hq, PNF.eval]
        rw [← QF.eval_extractVar0Eq q t rest hq env]
        exact exists_congr fun v => by
          have := p.eval_elimEq (extendEnv v env)
          rw [hp] at this; exact this
    | all p' =>
      simp only [PNF.eval]
      exact exists_congr fun v => by
        have := p.eval_elimEq (extendEnv v env)
        rw [hp] at this; exact this
    | ex p' =>
      simp only [PNF.eval]
      exact exists_congr fun v => by
        have := p.eval_elimEq (extendEnv v env)
        rw [hp] at this; exact this

/-- Verdict decider on `PNF 0`: structural `isAlwaysFalse`, `isAlwaysTrue`, and small-`x` witnesses. -/
def verdictPNF (φ : Formula 0) : Verdict :=
  let p := φ.toPNF
  if p.isAlwaysFalse then .unsat
  else if p.isAlwaysTrue then .constSat
  else if (p.substX 0).isAlwaysTrue then .witness 0
  else if (p.substX 1).isAlwaysTrue then .witness 1
  else if (p.substX 2).isAlwaysTrue then .witness 2
  else if (p.substX 3).isAlwaysTrue then .witness 3
  else if (p.substX 4).isAlwaysTrue then .witness 4
  else if (p.substX 5).isAlwaysTrue then .witness 5
  else .unknown

theorem verdictPNF_sound (φ : Formula 0) : (verdictPNF φ).Holds φ := by
  have satAt : ∀ w : Nat, (φ.toPNF.substX w).isAlwaysTrue = true → Sat φ w := fun w ht =>
    (φ.eval_toPNF (fun _ => w)).mp
      ((PNF.eval_substX w φ.toPNF (fun _ => w) rfl).mp (PNF.eval_of_isAlwaysTrue _ ht (fun _ => w)))
  unfold verdictPNF
  dsimp only
  split
  · rename_i hf
    intro m hm
    exact PNF.not_eval_of_isAlwaysFalse φ.toPNF hf (fun _ => m) ((φ.eval_toPNF (fun _ => m)).mpr hm)
  split
  · rename_i ht
    intro m
    have hm : Sat φ m := (φ.eval_toPNF (fun _ => m)).mp (PNF.eval_of_isAlwaysTrue _ ht (fun _ => m))
    have h0 : Sat φ 0 := (φ.eval_toPNF (fun _ => 0)).mp (PNF.eval_of_isAlwaysTrue _ ht (fun _ => 0))
    exact ⟨fun _ => h0, fun _ => hm⟩
  split
  · rename_i h; exact satAt 0 h
  split
  · rename_i h; exact satAt 1 h
  split
  · rename_i h; exact satAt 2 h
  split
  · rename_i h; exact satAt 3 h
  split
  · rename_i h; exact satAt 4 h
  split
  · rename_i h; exact satAt 5 h
  trivial

def pnfDecider : Decider := ⟨verdictPNF, verdictPNF_sound⟩

end RayoFOA
