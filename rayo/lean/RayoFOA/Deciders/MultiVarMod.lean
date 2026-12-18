import RayoFOA.Defs
import RayoFOA.Deciders.Verdict
import RayoFOA.Deciders.PNF

/-!
# Multi-Variable Modular Obstruction Decider (Rust Stage 5.5a)

General `d`-variable modular obstruction check for `∃y1..yd. a = b` (and its
dual `∀y1..yd. a ≠ b`): if `a ≡ b (mod m)` has no solution over `(Z / mZ)^{d+1}`
for some modulus `m > 0`, then `∃y1..yd. a = b` is unsatisfiable over `Nat`.
-/

namespace RayoFOA

/-- Evaluate a term modulo `m`. -/
def Term.evalMod {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) : Term d → Nat
  | .zero    => 0
  | .var i   => env i % m
  | .succ t  => (t.evalMod m env + 1) % m
  | .add a b => (a.evalMod m env + b.evalMod m env) % m
  | .mul a b => (a.evalMod m env * b.evalMod m env) % m

theorem Term.evalMod_eq {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (t : Term d) :
    t.evalMod m env = t.eval env % m := by
  induction t with
  | zero => simp [Term.evalMod, Term.eval]
  | var i => rfl
  | succ t ih => simp [Term.evalMod, Term.eval, ih, Nat.add_mod]
  | add a b iha ihb => simp [Term.evalMod, Term.eval, iha, ihb, Nat.add_mod]
  | mul a b iha ihb => simp [Term.evalMod, Term.eval, iha, ihb, Nat.mul_mod]

theorem Term.evalMod_congr {d : Nat} (m : Nat) (env1 env2 : Fin (d + 1) → Nat)
    (h : ∀ i, env1 i % m = env2 i % m) (t : Term d) :
    t.evalMod m env1 = t.evalMod m env2 := by
  induction t with
  | zero => rfl
  | var i => exact h i
  | succ t ih => simp [Term.evalMod, ih]
  | add a b iha ihb => simp [Term.evalMod, iha, ihb]
  | mul a b iha ihb => simp [Term.evalMod, iha, ihb]

/-- Check `f v = true` for all `v < n`. -/
private def allLt (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0     => true
  | n + 1 => f n && allLt n f

private theorem allLt_sound (n : Nat) (f : Nat → Bool) (h : allLt n f = true) :
    ∀ v < n, f v = true := by
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro v hv
    by_cases hvn : v = n
    · subst hvn; exact h.1
    · exact ih h.2 v (by omega)

/-- Recursively enumerate all `(v_0, ..., v_d) ∈ {0..m-1}^{d+1}` and check `a ≠ b (mod m)`. -/
def allModNeqRec (m : Nat) : (k : Nat) → {d : Nat} → (Fin (d + 1) → Nat) → Term d → Term d → Bool
  | 0, _, env, a, b => a.evalMod m env != b.evalMod m env
  | k + 1, _, env, a, b =>
    allLt m fun v =>
      allModNeqRec m k (fun i => if i.val == k then v else env i) a b

private theorem allModNeqRec_sound (m : Nat) (hm : 0 < m) :
    ∀ (k : Nat) {d : Nat} (env0 env : Fin (d + 1) → Nat) (a b : Term d),
      allModNeqRec m k env0 a b = true →
      (∀ i : Fin (d + 1), k ≤ i.val → env0 i % m = env i % m) →
      a.evalMod m env ≠ b.evalMod m env
  | 0, d, env0, env, a, b, h, hagree => by
    simp only [allModNeqRec, bne_iff_ne] at h
    have ha := Term.evalMod_congr m env0 env (fun i => hagree i (Nat.zero_le _)) a
    have hb := Term.evalMod_congr m env0 env (fun i => hagree i (Nat.zero_le _)) b
    rw [← ha, ← hb]; exact h
  | k + 1, d, env0, env, a, b, h, hagree => by
    simp only [allModNeqRec] at h
    by_cases hkd : k < d + 1
    · let vk := env ⟨k, hkd⟩ % m
      have hvk : vk < m := Nat.mod_lt _ hm
      have h' := allLt_sound m _ h vk hvk
      apply allModNeqRec_sound m hm k _ env a b h'
      intro i hi
      by_cases hik : i.val = k
      · have hbeq : (i.val == k) = true := beq_iff_eq.mpr hik
        have hfin : (⟨k, hkd⟩ : Fin (d + 1)) = i := Fin.ext hik.symm
        simp only [hbeq, ↓reduceIte, vk, Nat.mod_mod, hfin]
      · have hbeq : (i.val == k) = false := beq_false_of_ne hik
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact hagree i (by omega)
    · have h' := allLt_sound m _ h 0 hm
      apply allModNeqRec_sound m hm k _ env a b h'
      intro i hi
      have hik : i.val ≠ k := by omega
      have hbeq : (i.val == k) = false := beq_false_of_ne hik
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact hagree i (by omega)

/-- Check if `∃... a = b` has a modular obstruction mod `m` (for `d ≤ 3`). -/
def checkEqModUnsat {d : Nat} (a b : Term d) : Bool :=
  if d ≤ 3 then
    allModNeqRec 2 (d + 1) (fun _ => 0) a b ||
    allModNeqRec 3 (d + 1) (fun _ => 0) a b ||
    (d ≤ 2 && allModNeqRec 4 (d + 1) (fun _ => 0) a b)
  else false

theorem checkEqModUnsat_sound {d : Nat} (a b : Term d) (h : checkEqModUnsat a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  unfold checkEqModUnsat at h
  split at h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro heq
    have go : ∀ m, 0 < m → allModNeqRec m (d + 1) (fun _ => 0) a b = true → False := by
      intro m hm hall
      have hne := allModNeqRec_sound m hm (d + 1) (fun _ => 0) env a b hall (fun i hi => by omega)
      rw [Term.evalMod_eq, Term.evalMod_eq, heq] at hne
      exact hne rfl
    rcases h with (h2 | h3) | ⟨_, h4⟩
    · exact go 2 (by omega) h2
    · exact go 3 (by omega) h3
    · exact go 4 (by omega) h4
  · simp at h

/-- Check if an existential chain `∃y1..yd. a = b` is unsat via multi-variable mod obstruction. -/
def pnfMultiVarModUnsat : {d : Nat} → PNF d → Bool
  | _, .ex body      => pnfMultiVarModUnsat body
  | _, .qf (.eq a b) => checkEqModUnsat a b
  | _, _             => false

theorem pnfMultiVarModUnsat_sound : {d : Nat} → (p : PNF d) → pnfMultiVarModUnsat p = true →
    ∀ env : Fin (d + 1) → Nat, ¬ p.eval env
  | _, .ex body, h, env => fun ⟨v, hv⟩ =>
    pnfMultiVarModUnsat_sound body h (extendEnv v env) hv
  | _, .qf (.eq a b), h, env => checkEqModUnsat_sound a b h env
  | _, .all _, h, _ => by simp [pnfMultiVarModUnsat] at h
  | _, .qf (.neq _ _), h, _ => by simp [pnfMultiVarModUnsat] at h
  | _, .qf (.and _ _), h, _ => by simp [pnfMultiVarModUnsat] at h
  | _, .qf (.or _ _), h, _ => by simp [pnfMultiVarModUnsat] at h

/-- Verdict decider for multi-variable modular obstruction on `PNF 0`. -/
def verdictMultiVarMod (φ : Formula 0) : Verdict :=
  match φ.toPNF with
  | .ex p  => if pnfMultiVarModUnsat p.elimEq then .unsat else .unknown
  | .all p => if pnfMultiVarModUnsat p.neg.elimEq then .constSat else .unknown
  | .qf _  => .unknown

theorem verdictMultiVarMod_sound (φ : Formula 0) : (verdictMultiVarMod φ).Holds φ := by
  unfold verdictMultiVarMod
  cases hpnf : φ.toPNF with
  | qf _ => trivial
  | ex p =>
    simp only []
    split
    · rename_i hu
      intro m hm
      have h := (φ.eval_toPNF (fun _ => m)).mpr hm
      rw [hpnf] at h
      rcases h with ⟨v, hv⟩
      exact pnfMultiVarModUnsat_sound p.elimEq hu (extendEnv v (fun _ => m))
        ((p.eval_elimEq _).mpr hv)
    · trivial
  | all p =>
    simp only []
    split
    · rename_i hu
      intro m
      have hall : ∀ n, Sat φ n := fun n => by
        apply (φ.eval_toPNF (fun _ => n)).mp
        rw [hpnf]; intro v
        match Classical.em (p.eval (extendEnv v (fun _ => n))) with
        | Or.inl hv => exact hv
        | Or.inr hnv =>
          exact False.elim (pnfMultiVarModUnsat_sound p.neg.elimEq hu (extendEnv v (fun _ => n))
            ((p.neg.eval_elimEq _).mpr ((p.eval_neg _).mpr hnv)))
      exact ⟨fun _ => hall 0, fun _ => hall m⟩
    · trivial

def multiVarModDecider : Decider := ⟨verdictMultiVarMod, verdictMultiVarMod_sound⟩

end RayoFOA
