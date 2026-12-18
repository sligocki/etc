import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Diophantine

/-!
# Higher-Quantifier (Σ₂/Π₂/Σ₃) Refutation Deciders (`Higher`)

Compact, kernel-verified deciders for Σ₂/Π₂/Σ₃ EPNF holdouts:
1. Two-point `∀` refutation: for `∃y1. ∀y2. a = b` (or `∃y1. ∀y2. ∀y3. a = b`),
   if `a` does not depend on `y2` and `b[y2 := 0] < b[y2 := 1]` (for `x ≥ 1`),
   then `∀y2. a = b` is false for all `y1` and all `x ≥ 1`.
2. `y2 = S y1` counterexample for `∃y1. ∀y2. ∃y3. a = b` (Σ₃):
   instantiating `y2 := S y1` yields `a' < b'` or `b' < a'` by `eqDiophUnsat`.
3. `∃y1. ∀y2. ∀y3. a ≠ b` refutation:
   if some pair `(t2, t3)` of terms in `(x, y1)` makes `a[y2:=t2, y3:=t3] = b[y2:=t2, y3:=t3]`
   identically (by `BivPoly` equality), then `∀y2 ∀y3. a ≠ b` is false for all `x, y1`.
-/

namespace RayoFOA

/-! ## Helper: substitute `x := S x` (top variable `var d` → `S (var d)`) -/

def Term.shiftX1 {d : Nat} : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then .succ (.var i) else .var i
  | .succ t => .succ t.shiftX1
  | .add a b => .add a.shiftX1 b.shiftX1
  | .mul a b => .mul a.shiftX1 b.shiftX1

def envShiftX1 {d : Nat} (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i => if i.val == d then env i + 1 else env i

theorem Term.eval_shiftX1 {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    t.shiftX1.eval env = t.eval (envShiftX1 env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.shiftX1]
    by_cases h : (i.val == d) = true
    · simp [h, Term.eval, envShiftX1]
    · simp [h, Term.eval, envShiftX1]
  | succ t ih => simp [Term.shiftX1, Term.eval, ih]
  | add a b iha ihb => simp [Term.shiftX1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.shiftX1, Term.eval, iha, ihb]

/-! ## 1. Two-Point `∀` Refutation (`∃∀(=)` / `¬∃∀(=)` / `∃∀∀(=)`) -/

/-- Check if `a = b` (`Term (d+1)`) cannot hold for both `var 0 = 0` and `var 0 = 1`
    when `x ≥ 1` (i.e. after `shiftX1`). -/
def twoPointRefutesEq {d : Nat} (a b : Term (d + 1)) : Bool :=
  let a' := a.shiftX1
  let b' := b.shiftX1
  let a0 := (Term.substAt 0 .zero a').simp
  let a1 := (Term.substAt 0 (.succ .zero) a').simp
  let b0 := (Term.substAt 0 .zero b').simp
  let b1 := (Term.substAt 0 (.succ .zero) b').simp
  ((!a.usesVarAt 0) && (b0.ltTerm b1 || b1.ltTerm b0)) ||
  ((!b.usesVarAt 0) && (a0.ltTerm a1 || a1.ltTerm a0))

private theorem Term.eval_not_usesVarAt0 {d : Nat} (t : Term (d + 1))
    (h : t.usesVarAt 0 = false) (v1 v2 : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v1 env) = t.eval (extendEnv v2 env) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.usesVarAt] at h
    | succ j => rfl
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]

private theorem envShiftX1_extendEnv {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    envShiftX1 (extendEnv v env) = extendEnv v (envShiftX1 env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [envShiftX1, extendEnv]
  | succ j =>
    simp only [envShiftX1, extendEnv]
    by_cases h : j = d
    · subst h; simp
    · simp [h]

theorem twoPointRefutesEq_sound {d : Nat} (a b : Term (d + 1))
    (h : twoPointRefutesEq a b = true) (env : Fin (d + 1) → Nat) :
    ¬ ∀ v : Nat, a.eval (extendEnv v (envShiftX1 env)) = b.eval (extendEnv v (envShiftX1 env)) := by
  intro hall
  have h0 := hall 0
  have h1 := hall 1
  have ha0 : (Term.substAt 0 .zero a.shiftX1).simp.eval env = a.eval (extendEnv 0 (envShiftX1 env)) := by
    rw [Term.eval_simp, Term.eval_substAt, pnfInsertEnv_zero, Term.eval_shiftX1, envShiftX1_extendEnv]; rfl
  have ha1 : (Term.substAt 0 (.succ .zero) a.shiftX1).simp.eval env = a.eval (extendEnv 1 (envShiftX1 env)) := by
    rw [Term.eval_simp, Term.eval_substAt, pnfInsertEnv_zero, Term.eval_shiftX1, envShiftX1_extendEnv]; rfl
  have hb0 : (Term.substAt 0 .zero b.shiftX1).simp.eval env = b.eval (extendEnv 0 (envShiftX1 env)) := by
    rw [Term.eval_simp, Term.eval_substAt, pnfInsertEnv_zero, Term.eval_shiftX1, envShiftX1_extendEnv]; rfl
  have hb1 : (Term.substAt 0 (.succ .zero) b.shiftX1).simp.eval env = b.eval (extendEnv 1 (envShiftX1 env)) := by
    rw [Term.eval_simp, Term.eval_substAt, pnfInsertEnv_zero, Term.eval_shiftX1, envShiftX1_extendEnv]; rfl
  unfold twoPointRefutesEq at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hna, hlt | hgt⟩ | ⟨hnb, hlt | hgt⟩
  · have heq := Term.eval_not_usesVarAt0 a hna 0 1 (envShiftX1 env)
    have hlt' := Term.ltTerm_sound _ _ hlt env
    rw [hb0, hb1] at hlt'; omega
  · have heq := Term.eval_not_usesVarAt0 a hna 0 1 (envShiftX1 env)
    have hgt' := Term.ltTerm_sound _ _ hgt env
    rw [hb0, hb1] at hgt'; omega
  · have heq := Term.eval_not_usesVarAt0 b hnb 0 1 (envShiftX1 env)
    have hlt' := Term.ltTerm_sound _ _ hlt env
    rw [ha0, ha1] at hlt'; omega
  · have heq := Term.eval_not_usesVarAt0 b hnb 0 1 (envShiftX1 env)
    have hgt' := Term.ltTerm_sound _ _ hgt env
    rw [ha0, ha1] at hgt'; omega

/-! ## 2. Σ₃ `y2 = S y1` Counterexample (`∃y1. ∀y2. ∃y3. a = b`) -/

def exAllExRefute (a b : Term 3) : Bool :=
  -- In `Term 3`: var 0 = y3, var 1 = y2, var 2 = y1, var 3 = x.
  -- Substitute `y2` (index 1) := `S y1` (which in `Term 2` is `.succ (.var ⟨1, _⟩)`).
  let a' := Term.substAt 1 (.succ (.var ⟨1, by omega⟩)) a
  let b' := Term.substAt 1 (.succ (.var ⟨1, by omega⟩)) b
  eqDiophUnsat a' b'

theorem exAllExRefute_sound (a b : Term 3) (h : exAllExRefute a b = true) (x y1 : Nat) :
    ¬ ∀ y2 : Nat, ∃ y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  intro hall
  rcases hall (y1 + 1) with ⟨y3, hy3⟩
  have hne := eqDiophUnsat_sound _ _ h (extendEnv y3 (extendEnv y1 (fun _ => x)))
  rw [Term.eval_substAt, Term.eval_substAt] at hne
  have henv : pnfInsertEnv 1 (Term.eval (extendEnv y3 (extendEnv y1 (fun (_ : Fin 1) => x))) (.succ (.var ⟨1, by omega⟩)))
      (extendEnv y3 (extendEnv y1 (fun (_ : Fin 1) => x))) =
      extendEnv y3 (extendEnv (y1 + 1) (extendEnv y1 (fun (_ : Fin 1) => x))) := by
    funext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  rw [henv] at hne
  exact hne hy3

/-! ## 3. `∃∀∀(≠)` Refutation by Pair-Witness Identity -/

def pairWitnessTerms : List (Term 1) :=
  [ .zero
  , .succ .zero
  , .var ⟨0, by omega⟩                               -- y1
  , .var ⟨1, by omega⟩                               -- x
  , .succ (.var ⟨0, by omega⟩)                       -- S y1
  , .succ (.var ⟨1, by omega⟩)                       -- S x
  , .add (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)   -- y1 + x
  , .mul (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)   -- y1 * x
  , .mul (.var ⟨0, by omega⟩) (.succ (.var ⟨1, by omega⟩)) -- y1 * Sx
  , .mul (.var ⟨1, by omega⟩) (.succ (.var ⟨0, by omega⟩)) -- x * Sy1
  ]

/-- Check if `a ≠ b` (`Term 3`, vars `y3, y2, y1, x`) is refuted for all `x, y1` by some
    pair `(t2, t3)` from `pairWitnessTerms` making `a[y3:=t3, y2:=t2] = b[y3:=t3, y2:=t2]` identically. -/
def exAllAllNeqRefute (a b : Term 3) : Bool :=
  pairWitnessTerms.any fun t2 =>
    pairWitnessTerms.any fun t3 =>
      let t3_2 : Term 2 := t3.liftAt 0
      let a1 : Term 2 := Term.substAt 0 t3_2 a
      let b1 : Term 2 := Term.substAt 0 t3_2 b
      let a2 : Term 1 := Term.substAt 0 t2 a1
      let b2 : Term 1 := Term.substAt 0 t2 b1
      (BivPoly.sub a2.toBivPoly b2.toBivPoly).all (fun p => p.all (· == 0))

private theorem Term.eval_liftAt0 {d : Nat} (t : Term d) (v : Nat) (env : Fin (d + 1) → Nat) :
    (t.liftAt 0).eval (extendEnv v env) = t.eval env := by
  induction t with
  | zero => rfl
  | var i => simp [Term.liftAt, Term.eval, extendEnv]
  | succ t ih => simp [Term.liftAt, Term.eval, ih]
  | add a b iha ihb => simp [Term.liftAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.liftAt, Term.eval, iha, ihb]

theorem exAllAllNeqRefute_sound (a b : Term 3) (h : exAllAllNeqRefute a b = true) (x y1 : Nat) :
    ¬ ∀ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) ≠
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold exAllAllNeqRefute at h
  simp only [List.any_eq_true] at h
  rcases h with ⟨t2, _, t3, _, hz⟩
  intro hall
  let env1 : Fin 2 → Nat := extendEnv y1 (fun _ => x)
  let v2 := t2.eval env1
  let v3 := t3.eval env1
  have hne := hall v2 v3
  have hzero := biv_eval_all_zero _ hz (x : Int) (y1 : Int)
  rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hzero
  have heq : (Term.substAt 0 t2 (Term.substAt 0 (t3.liftAt 0) a)).eval (extendEnv y1 (fun _ => x)) =
             (Term.substAt 0 t2 (Term.substAt 0 (t3.liftAt 0) b)).eval (extendEnv y1 (fun _ => x)) := by omega
  rw [Term.eval_substAt, pnfInsertEnv_zero, Term.eval_substAt, pnfInsertEnv_zero,
      Term.eval_substAt, pnfInsertEnv_zero, Term.eval_substAt, pnfInsertEnv_zero,
      Term.eval_liftAt0] at heq
  exact hne heq

/-- Verdict decider for higher-quantifier formulas operating directly on `PNF 0`. -/
def verdictHigher (φ : Formula 0) : Verdict :=
  match φ.toPNF with
  | .qf _ => .unknown
  | .ex p =>
    match p.elimEq with
    | .all (.qf (.eq a b)) =>
      if twoPointRefutesEq a b then .allLe 0 else .unknown
    | .all (.all (.qf (.eq a b))) =>
      if twoPointRefutesEq a b then .allLe 0 else .unknown
    | .all (.ex (.qf (.eq a b))) =>
      if exAllExRefute a b then .unsat else .unknown
    | .all (.all (.qf (.neq a b))) =>
      if exAllAllNeqRefute a b then .unsat else .unknown
    | _ => .unknown
  | .all p =>
    match p.neg.elimEq with
    | .all (.qf (.eq a b)) =>
      if twoPointRefutesEq a b then .notUnique (some 1) else .unknown
    | .all (.all (.qf (.eq a b))) =>
      if twoPointRefutesEq a b then .notUnique (some 1) else .unknown
    | .all (.ex (.qf (.eq a b))) =>
      if exAllExRefute a b then .constSat else .unknown
    | .all (.all (.qf (.neq a b))) =>
      if exAllAllNeqRefute a b then .constSat else .unknown
    | _ => .unknown

theorem verdictHigher_sound (φ : Formula 0) : (verdictHigher φ).Holds φ := by
  unfold verdictHigher
  cases hpnf : φ.toPNF with
  | qf _ => simp [Verdict.Holds, Verdict.HoldsP]
  | ex p =>
    simp only []
    have heq : ∀ m, Sat φ m ↔ ∃ v, p.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      exact ⟨fun hm => let ⟨v, hv⟩ := h.mpr hm; ⟨v, (p.eval_elimEq _).mpr hv⟩,
             fun ⟨v, hv⟩ => h.mp ⟨v, (p.eval_elimEq _).mp hv⟩⟩
    split
    · rename_i a b hbody
      split
      · rename_i h2p
        intro m hm
        cases m with
        | zero => exact Nat.le_refl 0
        | succ n =>
          exfalso
          rcases (heq (n + 1)).mp hm with ⟨y1, hall⟩
          rw [hbody] at hall
          exact twoPointRefutesEq_sound a b h2p (extendEnv y1 (fun _ => n)) (fun y2 => by
            have hy := hall y2
            have hsh : extendEnv y2 (envShiftX1 (extendEnv y1 (fun _ : Fin 1 => n))) =
                extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => n + 1)) := by
              funext ⟨i, hi⟩
              match i with
              | 0 => rfl
              | 1 => rfl
              | 2 => rfl
            rw [hsh]; exact hy)
      · trivial
    · rename_i a b hbody
      split
      · rename_i h2p
        intro m hm
        cases m with
        | zero => exact Nat.le_refl 0
        | succ n =>
          exfalso
          rcases (heq (n + 1)).mp hm with ⟨y1, hall⟩
          rw [hbody] at hall
          exact twoPointRefutesEq_sound a b h2p (extendEnv 0 (extendEnv y1 (fun _ => n))) (fun y3 => by
            have hy := hall 0 y3
            have hsh : extendEnv y3 (envShiftX1 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => n)))) =
                extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => n + 1))) := by
              funext ⟨i, hi⟩
              match i with
              | 0 => rfl
              | 1 => rfl
              | 2 => rfl
              | 3 => rfl
            rw [hsh]; exact hy)
      · trivial
    · rename_i a b hbody
      split
      · rename_i href
        intro m hm
        rcases (heq m).mp hm with ⟨y1, hall⟩
        rw [hbody] at hall
        exact exAllExRefute_sound a b href m y1 hall
      · trivial
    · rename_i a b hbody
      split
      · rename_i href
        intro m hm
        rcases (heq m).mp hm with ⟨y1, hall⟩
        rw [hbody] at hall
        exact exAllAllNeqRefute_sound a b href m y1 hall
      · trivial
    · trivial
  | all p =>
    simp only []
    have heq : ∀ m, Sat φ m ↔ ¬ ∃ v, p.neg.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      constructor
      · intro hm ⟨v, hv⟩
        exact (p.eval_neg _).mp ((p.neg.eval_elimEq _).mp hv) (h.mpr hm v)
      · intro hnot
        apply h.mp; intro v
        match Classical.em (p.eval (extendEnv v (fun _ => m))) with
        | Or.inl hv => exact hv
        | Or.inr hnv => exact absurd ⟨v, (p.neg.eval_elimEq _).mpr ((p.eval_neg _).mpr hnv)⟩ hnot
    split
    · rename_i a b hbody
      split
      · rename_i h2p
        have hgt : ∀ m : Nat, 0 < m → Sat φ m := fun m hm => by
          cases m with
          | zero => omega
          | succ n =>
            apply (heq (n + 1)).mpr
            rintro ⟨y1, hall⟩
            rw [hbody] at hall
            exact twoPointRefutesEq_sound a b h2p (extendEnv y1 (fun _ => n)) (fun y2 => by
              have hy := hall y2
              have hsh : extendEnv y2 (envShiftX1 (extendEnv y1 (fun _ : Fin 1 => n))) =
                  extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => n + 1)) := by
                funext ⟨i, hi⟩
                match i with
                | 0 => rfl
                | 1 => rfl
                | 2 => rfl
              rw [hsh]; exact hy)
        exact Verdict.holdsP_notUnique_of_satAbove hgt
      · trivial
    · rename_i a b hbody
      split
      · rename_i h2p
        have hgt : ∀ m : Nat, 0 < m → Sat φ m := fun m hm => by
          cases m with
          | zero => omega
          | succ n =>
            apply (heq (n + 1)).mpr
            rintro ⟨y1, hall⟩
            rw [hbody] at hall
            exact twoPointRefutesEq_sound a b h2p (extendEnv 0 (extendEnv y1 (fun _ => n))) (fun y3 => by
              have hy := hall 0 y3
              have hsh : extendEnv y3 (envShiftX1 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => n)))) =
                  extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => n + 1))) := by
                funext ⟨i, hi⟩
                match i with
                | 0 => rfl
                | 1 => rfl
                | 2 => rfl
                | 3 => rfl
              rw [hsh]; exact hy)
        exact Verdict.holdsP_notUnique_of_satAbove hgt
      · trivial
    · rename_i a b hbody
      split
      · rename_i href
        intro m
        have hall : ∀ n, Sat φ n := fun n => (heq n).mpr (by
          rw [hbody]; rintro ⟨y1, hall⟩; exact exAllExRefute_sound a b href n y1 hall)
        exact ⟨fun _ => hall 0, fun _ => hall m⟩
      · trivial
    · rename_i a b hbody
      split
      · rename_i href
        intro m
        have hall : ∀ n, Sat φ n := fun n => (heq n).mpr (by
          rw [hbody]; rintro ⟨y1, hall⟩; exact exAllAllNeqRefute_sound a b href n y1 hall)
        exact ⟨fun _ => hall 0, fun _ => hall m⟩
      · trivial
    · trivial

def higherDecider : Decider := ⟨verdictHigher, verdictHigher_sound⟩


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

/-- Extended higher-quantifier verdict decider (`∃∀∀(≠)` and `∃∀∃(=)` pairs) on `PNF 0`. -/
def verdictHigherExt (φ : Formula 0) : Verdict :=
  match φ.toPNF with
  | .qf _ => .unknown
  | .ex p =>
    match p.elimEq with
    | .all (.all (.qf (.neq a b))) =>
      if exAllAllNeqPair13 a b || exAllAllNeqPair13 b a then .unsat else .unknown
    | .all (.ex (.qf (.eq a b))) =>
      if exAllExUnsatPair a b || exAllExUnsatPair b a then .unsat else .unknown
    | _ => .unknown
  | .all p =>
    match p.neg.elimEq with
    | .all (.all (.qf (.neq a b))) =>
      if exAllAllNeqPair13 a b || exAllAllNeqPair13 b a then .constSat else .unknown
    | .all (.ex (.qf (.eq a b))) =>
      if exAllExUnsatPair a b || exAllExUnsatPair b a then .constSat else .unknown
    | _ => .unknown

theorem verdictHigherExt_sound (φ : Formula 0) : (verdictHigherExt φ).Holds φ := by
  unfold verdictHigherExt
  cases hpnf : φ.toPNF with
  | qf _ => simp [Verdict.Holds, Verdict.HoldsP]
  | ex p =>
    simp only []
    have heq : ∀ m, Sat φ m ↔ ∃ v, p.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      exact ⟨fun hm => let ⟨v, hv⟩ := h.mpr hm; ⟨v, (p.eval_elimEq _).mpr hv⟩,
             fun ⟨v, hv⟩ => h.mp ⟨v, (p.eval_elimEq _).mp hv⟩⟩
    split
    · rename_i a b hbody
      split
      · rename_i h
        simp only [Bool.or_eq_true] at h
        intro m hm
        rcases (heq m).mp hm with ⟨y1, hall⟩
        rw [hbody] at hall
        rcases h with h1 | h2
        · rcases exAllAllNeqPair13_sound a b h1 m y1 with ⟨y2, y3, heqv⟩
          exact hall y2 y3 heqv
        · rcases exAllAllNeqPair13_sound b a h2 m y1 with ⟨y2, y3, heqv⟩
          exact hall y2 y3 heqv.symm
      · trivial
    · rename_i a b hbody
      split
      · rename_i h
        simp only [Bool.or_eq_true] at h
        intro m hm
        rcases (heq m).mp hm with ⟨y1, hall⟩
        rw [hbody] at hall
        rcases h with h1 | h2
        · rcases exAllExUnsatPair_sound a b h1 m y1 with ⟨y2, hne⟩
          rcases hall y2 with ⟨y3, heqv⟩
          exact hne y3 heqv
        · rcases exAllExUnsatPair_sound b a h2 m y1 with ⟨y2, hne⟩
          rcases hall y2 with ⟨y3, heqv⟩
          exact hne y3 heqv.symm
      · trivial
    · trivial
  | all p =>
    simp only []
    have heq : ∀ m, Sat φ m ↔ ¬ ∃ v, p.neg.elimEq.eval (extendEnv v (fun _ => m)) := fun m => by
      have h := φ.eval_toPNF (fun _ => m)
      rw [hpnf] at h; simp only [PNF.eval] at h
      constructor
      · intro hm ⟨v, hv⟩
        exact (p.eval_neg _).mp ((p.neg.eval_elimEq _).mp hv) (h.mpr hm v)
      · intro hnot
        apply h.mp; intro v
        match Classical.em (p.eval (extendEnv v (fun _ => m))) with
        | Or.inl hv => exact hv
        | Or.inr hnv => exact absurd ⟨v, (p.neg.eval_elimEq _).mpr ((p.eval_neg _).mpr hnv)⟩ hnot
    split
    · rename_i a b hbody
      split
      · rename_i h
        simp only [Bool.or_eq_true] at h
        intro m
        have hall : ∀ n, Sat φ n := fun n => (heq n).mpr (fun ⟨y1, h'⟩ => by
          rw [hbody] at h'
          rcases h with h1 | h2
          · rcases exAllAllNeqPair13_sound a b h1 n y1 with ⟨y2, y3, heqv⟩
            exact h' y2 y3 heqv
          · rcases exAllAllNeqPair13_sound b a h2 n y1 with ⟨y2, y3, heqv⟩
            exact h' y2 y3 heqv.symm)
        exact ⟨fun _ => hall 0, fun _ => hall m⟩
      · trivial
    · rename_i a b hbody
      split
      · rename_i h
        simp only [Bool.or_eq_true] at h
        intro m
        have hall : ∀ n, Sat φ n := fun n => (heq n).mpr (fun ⟨y1, h'⟩ => by
          rw [hbody] at h'
          rcases h with h1 | h2
          · rcases exAllExUnsatPair_sound a b h1 n y1 with ⟨y2, hne⟩
            rcases h' y2 with ⟨y3, heqv⟩
            exact hne y3 heqv
          · rcases exAllExUnsatPair_sound b a h2 n y1 with ⟨y2, hne⟩
            rcases h' y2 with ⟨y3, heqv⟩
            exact hne y3 heqv.symm)
        exact ⟨fun _ => hall 0, fun _ => hall m⟩
      · trivial
    · trivial

def higherExtDecider : Decider := ⟨verdictHigherExt, verdictHigherExt_sound⟩

/-! ## 2. `decideForallExBound k`: bounded instantiation for `¬∃¬` and `¬∃¬∃` -/

/-- True if `a(x) ≠ b(x)` for all `x ≥ k + 1` (via shifted univariate positivity). -/
def polyUnsatAbove (k : Nat) (a b : Term 0) : Bool :=
  match polyOfTerm a, polyOfTerm b with
  | some pa, some pb =>
    let c : Int := ((k + 1 : Nat) : Int)
    ((Poly.sub pa pb).shiftBy c).isStrictlyPosNat ||
    ((Poly.sub pb pa).shiftBy c).isStrictlyPosNat
  | _, _ => false

theorem polyUnsatAbove_sound (k : Nat) (a b : Term 0) (h : polyUnsatAbove k a b = true)
    (m : Nat) (hm : k < m) : a.eval (fun _ => m) ≠ b.eval (fun _ => m) := by
  simp only [polyUnsatAbove] at h
  cases ha : polyOfTerm a with
  | none => simp [ha] at h
  | some pa =>
    cases hb : polyOfTerm b with
    | none => simp [ha, hb] at h
    | some pb =>
      simp only [ha, hb, Bool.or_eq_true] at h
      let x' : Nat := m - (k + 1)
      have hmx : (x' : Int) + ((k + 1 : Nat) : Int) = (m : Int) := by omega
      have hea := polyOfTerm_eval a pa m (fun _ => m) rfl ha
      have heb := polyOfTerm_eval b pb m (fun _ => m) rfl hb
      intro heq
      rcases h with h1 | h2
      · have hpos := Poly.eval_pos_of_isStrictlyPosNat _ h1 x'
        rw [Poly.eval_shiftBy, hmx, Poly.eval_sub, hea, heb, heq] at hpos; omega
      · have hpos := Poly.eval_pos_of_isStrictlyPosNat _ h2 x'
        rw [Poly.eval_shiftBy, hmx, Poly.eval_sub, hea, heb, heq] at hpos; omega

def decideForallExBound (k : Nat) : Formula 0 → Bool
  | .not (.ex (.not (.eq a b))) =>
    polyUnsatAbove k (a.substY1To0 0) (b.substY1To0 0) ||
    polyUnsatAbove k (a.substY1To0 1) (b.substY1To0 1) ||
    polyUnsatAbove k (a.substY1To0 2) (b.substY1To0 2) ||
    polyUnsatAbove k (a.substY1To0 3) (b.substY1To0 3)
  | .not (.ex (.not (.ex (.eq a b)))) =>
    eqBivUnsatAbove k (a.substY1 0) (b.substY1 0) ||
    eqBivUnsatAbove k (a.substY1 1) (b.substY1 1) ||
    eqBivUnsatAbove k (a.substY1 2) (b.substY1 2)
  | _ => false

theorem decideForallExBound_allLe (k : Nat) (φ : Formula 0) (h : decideForallExBound k φ = true) :
    ∀ m : Nat, Sat φ m → m ≤ k := by
  intro m hsat
  by_cases hle : m ≤ k
  · exact hle
  · exfalso
    have hgt : k < m := by omega
    match φ with
    | .not (.ex (.not (.eq a b))) =>
      simp only [decideForallExBound, Bool.or_eq_true] at h
      have go : ∀ c : Nat, polyUnsatAbove k (a.substY1To0 c) (b.substY1To0 c) = true → False := by
        intro c hc
        apply hsat; refine ⟨c, ?_⟩
        have hne := polyUnsatAbove_sound k (a.substY1To0 c) (b.substY1To0 c) hc m hgt
        rw [Term.eval_substY1To0, Term.eval_substY1To0] at hne
        exact hne
      rcases h with ((h0 | h1) | h2) | h3
      · exact go 0 h0
      · exact go 1 h1
      · exact go 2 h2
      · exact go 3 h3
    | .not (.ex (.not (.ex (.eq a b)))) =>
      simp only [decideForallExBound, Bool.or_eq_true] at h
      have go : ∀ c : Nat, eqBivUnsatAbove k (a.substY1 c) (b.substY1 c) = true → False := by
        intro c hc
        apply hsat; refine ⟨c, ?_⟩
        rintro ⟨y2, hy2⟩
        have hne := eqBivUnsatAbove_sound k (a.substY1 c) (b.substY1 c) hc m y2 hgt
        rw [Term.eval_substY1, Term.eval_substY1] at hne
        exact hne hy2
      rcases h with (h0 | h1) | h2
      · exact go 0 h0
      · exact go 1 h1
      · exact go 2 h2
    | .eq _ _ | .and _ _ | .ex _
    | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
    | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
    | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
    | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
    | .not (.ex (.not (.ex (.ex _)))) =>
      simp [decideForallExBound] at h


/-! ## 3. `decideExNotEx2`: extended `exAlwaysSat` for `∃y1. ¬(∃y2. a = b)` -/

private def termNoVar0' {d : Nat} : Term (d + 1) → Bool
  | .zero => true
  | .var i => i.val != 0
  | .succ t => termNoVar0' t
  | .add a b => termNoVar0' a && termNoVar0' b
  | .mul a b => termNoVar0' a && termNoVar0' b

private theorem term_eval_indep_var0' {d : Nat} (t : Term (d + 1)) (h : termNoVar0' t = true)
    (v1 v2 : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v1 env) = t.eval (extendEnv v2 env) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [termNoVar0'] at h
    | succ n => rfl
  | succ s ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termNoVar0', Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termNoVar0', Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

/-- True if `∃y. lhs = rhs` has a guaranteed witness via additive / double / peel-succ patterns. -/
private def exAddSatHalf {d : Nat} (lhs rhs : Term (d + 1)) : Bool :=
  let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
  match lhs with
  | .add u v =>
    -- y + y = t (even, no y) or y + y = y + t or y + y = t1 + (y + t2)
    (u == v0 && v == v0 &&
      ((termNoVar0' rhs && rhs.isAlwaysEven) ||
       (match rhs with
        | .add a b =>
          (a == v0 && termNoVar0' b) || (b == v0 && termNoVar0' a) ||
          (termNoVar0' a && match b with
            | .add c e => (c == v0 && termNoVar0' e) || (e == v0 && termNoVar0' c)
            | _ => false) ||
          (termNoVar0' b && match a with
            | .add c e => (c == v0 && termNoVar0' e) || (e == v0 && termNoVar0' c)
            | _ => false)
        | _ => false))) ||
    -- y + t1 = rhs with t1, rhs indep of y and rhs ≥ t1
    (u == v0 && termNoVar0' v && termNoVar0' rhs && rhs.geTerm2 v) ||
    (v == v0 && termNoVar0' u && termNoVar0' rhs && rhs.geTerm2 u)
  | _ => false

private theorem exAddSatHalf_sound {d : Nat} (lhs rhs : Term (d + 1))
    (h : exAddSatHalf lhs rhs = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, lhs.eval (extendEnv v env) = rhs.eval (extendEnv v env) := by
  let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
  cases lhs with
  | add u v =>
    simp only [exAddSatHalf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨⟨rfl, rfl⟩, hd⟩ | ⟨⟨⟨rfl, hv⟩, hr⟩, hge⟩) | ⟨⟨⟨rfl, hu⟩, hr⟩, hge⟩
    · rcases hd with ⟨hr, hev⟩ | hadd
      · let y := rhs.eval (extendEnv 0 env) / 2
        have h2 := Term.eval_even rhs hev (extendEnv 0 env)
        have hrhs := term_eval_indep_var0' rhs hr y 0 env
        refine ⟨y, ?_⟩
        simp only [Term.eval, extendEnv, hrhs]; omega
      · cases rhs with
        | add a b =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadd
          rcases hadd with ((⟨rfl, hb⟩ | ⟨rfl, ha⟩) | ⟨ha, hb⟩) | ⟨hb, ha⟩
          · let y := b.eval (extendEnv 0 env)
            refine ⟨y, ?_⟩
            simp only [Term.eval, extendEnv, term_eval_indep_var0' b hb y 0 env]; omega
          · let y := a.eval (extendEnv 0 env)
            refine ⟨y, ?_⟩
            simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env]; omega
          · cases b with
            | add c e =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
              rcases hb with ⟨rfl, he⟩ | ⟨rfl, hc⟩
              · let y := a.eval (extendEnv 0 env) + e.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env,
                  term_eval_indep_var0' e he y 0 env]; omega
              · let y := a.eval (extendEnv 0 env) + c.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env,
                  term_eval_indep_var0' c hc y 0 env]; omega
            | zero | var _ | succ _ | mul _ _ => simp at hb
          · cases a with
            | add c e =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
              rcases ha with ⟨rfl, he⟩ | ⟨rfl, hc⟩
              · let y := e.eval (extendEnv 0 env) + b.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' e he y 0 env,
                  term_eval_indep_var0' b hb y 0 env]; omega
              · let y := c.eval (extendEnv 0 env) + b.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' c hc y 0 env,
                  term_eval_indep_var0' b hb y 0 env]; omega
            | zero | var _ | succ _ | mul _ _ => simp at ha
        | zero | var _ | succ _ | mul _ _ => simp at hadd
    · let y := rhs.eval (extendEnv 0 env) - v.eval (extendEnv 0 env)
      have hle := Term.eval_geTerm2 rhs v hge (extendEnv 0 env)
      refine ⟨y, ?_⟩
      simp only [Term.eval, extendEnv, term_eval_indep_var0' v hv y 0 env,
        term_eval_indep_var0' rhs hr y 0 env]; omega
    · let y := rhs.eval (extendEnv 0 env) - u.eval (extendEnv 0 env)
      have hle := Term.eval_geTerm2 rhs u hge (extendEnv 0 env)
      refine ⟨y, ?_⟩
      simp only [Term.eval, extendEnv, term_eval_indep_var0' u hu y 0 env,
        term_eval_indep_var0' rhs hr y 0 env]; omega
  | zero | var _ | succ _ | mul _ _ => simp [exAddSatHalf] at h

/-- Structural on `a`: peel matching `.succ` on both sides, then check `exAlwaysSat` or `exAddSatHalf`. -/
private def exEqSatPeel {d : Nat} : Term (d + 1) → Term (d + 1) → Bool
  | .succ a, .succ b => exEqSatPeel a b
  | a, b => exAlwaysSat (.eq a b) || exAddSatHalf a b || exAddSatHalf b a

private theorem exEqSatPeel_sound {d : Nat} (a b : Term (d + 1))
    (h : exEqSatPeel a b = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, a.eval (extendEnv v env) = b.eval (extendEnv v env) := by
  induction a generalizing b with
  | succ a' ih =>
    cases b with
    | succ b' =>
      obtain ⟨v, hv⟩ := ih b' h
      exact ⟨v, by simp [Term.eval, hv]⟩
    | zero | var _ | add _ _ | mul _ _ =>
      simp only [exEqSatPeel, Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · exact exAlwaysSat_sound (.eq _ _) h1 env
      · exact exAddSatHalf_sound _ _ h2 env
      · obtain ⟨v, hv⟩ := exAddSatHalf_sound _ _ h3 env; exact ⟨v, hv.symm⟩
  | zero | var _ | add _ _ | mul _ _ =>
    simp only [exEqSatPeel, Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · exact exAlwaysSat_sound (.eq _ _) h1 env
    · exact exAddSatHalf_sound _ _ h2 env
    · obtain ⟨v, hv⟩ := exAddSatHalf_sound _ _ h3 env; exact ⟨v, hv.symm⟩

def decideExNotEx2 : Formula 0 → Bool
  | .ex (.not (.ex (.eq a b))) => exEqSatPeel a b
  | .ex (.not (.ex (.not (.eq a b)))) =>
    a.gtTerm2 b || b.gtTerm2 a ||
    (a == .var 0 && b.isAlwaysPos) || (b == .var 0 && a.isAlwaysPos)
  | .ex (.ex (.not (.ex (.eq a b)))) => exEqSatPeel a b
  | .not (.ex (.eq a b)) => exEqSatPeel a b
  | _ => false

theorem decideExNotEx2_sound (φ : Formula 0) (h : decideExNotEx2 φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    intro m ⟨v1, hv1⟩
    exact hv1 (exEqSatPeel_sound a b h (extendEnv v1 (fun _ => m)))
  | .ex (.not (.ex (.not (.eq a b)))) =>
    simp only [decideExNotEx2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    intro m ⟨v1, hv1⟩
    refine hv1 ⟨0, ?_⟩
    simp only [Formula.eval]
    rcases h with ((h1 | h2) | ⟨rfl, hb⟩) | ⟨rfl, ha⟩
    · have := Term.eval_gtTerm2 a b h1 (extendEnv 0 (extendEnv v1 (fun _ => m))); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv 0 (extendEnv v1 (fun _ => m))); omega
    · have := Term.eval_pos_of_isAlwaysPos b hb (extendEnv 0 (extendEnv v1 (fun _ => m)))
      simp only [Term.eval, extendEnv]; omega
    · have := Term.eval_pos_of_isAlwaysPos a ha (extendEnv 0 (extendEnv v1 (fun _ => m)))
      simp only [Term.eval, extendEnv]; omega
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    intro m ⟨v1, v2, hv2⟩
    exact hv2 (exEqSatPeel_sound a b h (extendEnv v2 (extendEnv v1 (fun _ => m))))
  | .not (.ex (.eq a b)) =>
    intro m hm
    exact hm (exEqSatPeel_sound a b h (fun _ => m))
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _)))) | .ex (.not (.ex (.not (.ex _))))
  | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.not _)))) | .ex (.ex (.not (.ex (.and _ _)))) | .ex (.ex (.not (.ex (.ex _)))) =>
    simp [decideExNotEx2] at h


/-! ## 7. `decideExNotExDiv`: `∃y1. ¬(∃y2. y2 * u = v)` when `u ∣ v` syntactically -/

private def termDivBy {d : Nat} (u : Term d) : Term d → Option (Term d)
  | .zero => some .zero
  | .var i => if u == .var i then some (.succ .zero) else none
  | .succ s => if u == .succ s then some (.succ .zero) else none
  | .add a b =>
    if u == .add a b then some (.succ .zero)
    else match termDivBy u a, termDivBy u b with
    | some qa, some qb => some (.add qa qb)
    | _, _ => none
  | .mul a b =>
    if u == .mul a b then some (.succ .zero)
    else if a == u then some b
    else if b == u then some a
    else match termDivBy u a with
    | some qa => some (.mul qa b)
    | none =>
      match termDivBy u b with
      | some qb => some (.mul a qb)
      | none => none

private theorem termDivBy_sound {d : Nat} (u v q : Term d)
    (h : termDivBy u v = some q) (env : Fin (d + 1) → Nat) :
    v.eval env = q.eval env * u.eval env := by
  induction v generalizing q with
  | zero => simp [termDivBy] at h; subst h; simp [Term.eval]
  | var i =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · simp at h
  | succ s _ =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · simp at h
  | add a b iha ihb =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · cases ha : termDivBy u a with
      | none => simp [ha] at h
      | some qa =>
        cases hb : termDivBy u b with
        | none => simp [ha, hb] at h
        | some qb =>
          simp [ha, hb] at h; subst h
          simp only [Term.eval, iha qa ha, ihb qb hb, Nat.add_mul]
  | mul a b iha ihb =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h
        simp [Term.eval, Nat.mul_comm]
      · split at h
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h
          simp [Term.eval]
        · cases ha : termDivBy u a with
          | some qa =>
            simp [ha] at h; subst h
            simp only [Term.eval, iha qa ha]
            rw [Nat.mul_assoc, Nat.mul_comm (u.eval env) (b.eval env), ← Nat.mul_assoc]
          | none =>
            cases hb : termDivBy u b with
            | none => simp [ha, hb] at h
            | some qb =>
              simp [ha, hb] at h; subst h
              simp only [Term.eval, ihb qb hb, Nat.mul_assoc]

private def exMulDivSatHalf {d : Nat} (lhs rhs : Term (d + 1)) : Bool :=
  let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
  match lhs with
  | .mul a b =>
    (a == v0 && termNoVar0' b && termNoVar0' rhs && (termDivBy b rhs).isSome) ||
    (b == v0 && termNoVar0' a && termNoVar0' rhs && (termDivBy a rhs).isSome)
  | _ => false

private theorem exMulDivSatHalf_sound {d : Nat} (lhs rhs : Term (d + 1))
    (h : exMulDivSatHalf lhs rhs = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, lhs.eval (extendEnv v env) = rhs.eval (extendEnv v env) := by
  cases lhs with
  | mul a b =>
    simp only [exMulDivSatHalf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, hb⟩, hr⟩, hdiv⟩ | ⟨⟨⟨rfl, ha⟩, hr⟩, hdiv⟩
    · cases hq : termDivBy b rhs with
      | none => simp [hq] at hdiv
      | some q =>
        let y := q.eval (extendEnv 0 env)
        have hmul := termDivBy_sound b rhs q hq (extendEnv 0 env)
        refine ⟨y, ?_⟩
        simp only [Term.eval, extendEnv, term_eval_indep_var0' b hb y 0 env,
          term_eval_indep_var0' rhs hr y 0 env]
        exact hmul.symm
    · cases hq : termDivBy a rhs with
      | none => simp [hq] at hdiv
      | some q =>
        let y := q.eval (extendEnv 0 env)
        have hmul := termDivBy_sound a rhs q hq (extendEnv 0 env)
        refine ⟨y, ?_⟩
        simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env,
          term_eval_indep_var0' rhs hr y 0 env]
        rw [Nat.mul_comm]; exact hmul.symm
  | zero | var _ | succ _ | add _ _ => simp [exMulDivSatHalf] at h

def decideExNotExDiv : Formula 0 → Bool
  | .ex (.not (.ex (.eq a b))) => exMulDivSatHalf a b || exMulDivSatHalf b a
  | .not (.ex (.eq a b)) => exMulDivSatHalf a b || exMulDivSatHalf b a
  | _ => false

theorem decideExNotExDiv_sound (φ : Formula 0) (h : decideExNotExDiv φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    simp only [decideExNotExDiv, Bool.or_eq_true] at h
    intro m ⟨v1, hv1⟩
    rcases h with h1 | h2
    · exact hv1 (exMulDivSatHalf_sound a b h1 (extendEnv v1 (fun _ => m)))
    · obtain ⟨v2, hv2⟩ := exMulDivSatHalf_sound b a h2 (extendEnv v1 (fun _ => m))
      exact hv1 ⟨v2, hv2.symm⟩
  | .not (.ex (.eq a b)) =>
    simp only [decideExNotExDiv, Bool.or_eq_true] at h
    intro m hm
    rcases h with h1 | h2
    · exact hm (exMulDivSatHalf_sound a b h1 (fun _ => m))
    · obtain ⟨v1, hv1⟩ := exMulDivSatHalf_sound b a h2 (fun _ => m)
      exact hm ⟨v1, hv1.symm⟩
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _))) =>
    simp [decideExNotExDiv] at h

/-- `decideForallExUnsat` as a `Verdict` decider (`.unsat`). -/
def verdictForallExUnsat (φ : Formula 0) : Verdict :=
  if decideForallExUnsat φ then .unsat else .unknown

theorem verdictForallExUnsat_sound (φ : Formula 0) : (verdictForallExUnsat φ).Holds φ := by
  unfold verdictForallExUnsat
  split
  · rename_i h; exact decideForallExUnsat_sound φ h
  · trivial

def forallExUnsatDecider : Decider := ⟨verdictForallExUnsat, verdictForallExUnsat_sound⟩

/-- `decideForallExBound k` as a `Verdict` decider (`.allLe k`). -/
def verdictForallExBound (k : Nat) (φ : Formula 0) : Verdict :=
  if decideForallExBound k φ then .allLe k else .unknown

theorem verdictForallExBound_sound (k : Nat) (φ : Formula 0) :
    (verdictForallExBound k φ).Holds φ := by
  unfold verdictForallExBound
  split
  · rename_i h; exact decideForallExBound_allLe k φ h
  · trivial

def forallExBoundDecider (k : Nat) : Decider :=
  ⟨verdictForallExBound k, verdictForallExBound_sound k⟩

/-- `decideExNotEx2` and `decideExNotExDiv` as a `Verdict` decider (`.unsat`). -/
def verdictExNotEx (φ : Formula 0) : Verdict :=
  if decideExNotEx2 φ || decideExNotExDiv φ then .unsat else .unknown

theorem verdictExNotEx_sound (φ : Formula 0) : (verdictExNotEx φ).Holds φ := by
  unfold verdictExNotEx
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact decideExNotEx2_sound φ h1
    · exact decideExNotExDiv_sound φ h2
  · trivial

def exNotExDecider : Decider := ⟨verdictExNotEx, verdictExNotEx_sound⟩

end RayoFOA
