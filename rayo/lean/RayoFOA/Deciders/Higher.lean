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

/-! ## 4. Combined Higher-Quantifier Decider -/

def decideHigher (_k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex _ (.all (.qf (.eq a b))) =>
    twoPointRefutesEq a b
  | .ex _ (.all (.all (.qf (.eq a b)))) =>
    twoPointRefutesEq a b
  | .ex _ (.all (.ex (.qf (.eq a b)))) =>
    exAllExRefute a b
  | .ex _ (.all (.all (.qf (.neq a b)))) =>
    exAllAllNeqRefute a b
  | _ => false

theorem decideHigher_sound (k : Nat) (φ : Formula 0) (h : decideHigher k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hm, huniq⟩
  have hm' : φ.toEPNF.eval m := (φ.eval_toEPNF m).mpr hm
  unfold decideHigher at h
  cases he : φ.toEPNF with
  | qf _ => simp [he] at h
  | ex neg body =>
    simp only [he] at h
    rw [he] at hm'
    match body with
    | .all (.qf (.eq a b)) =>
      have hunsat : ∀ n : Nat, ¬ (∃ y1 : Nat, ∀ y2 : Nat,
          a.eval (extendEnv y2 (extendEnv y1 (fun _ => n + 1))) =
          b.eval (extendEnv y2 (extendEnv y1 (fun _ => n + 1)))) := by
        intro n ⟨y1, hall⟩
        have h' := twoPointRefutesEq_sound a b h (extendEnv y1 (fun _ => n))
        apply h'
        intro y2
        have henv : envShiftX1 (extendEnv y1 (fun (_ : Fin 1) => n)) =
            extendEnv y1 (fun (_ : Fin 1) => n + 1) := by
          funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl
        rw [henv]; exact hall y2
      cases neg with
      | false =>
        by_cases h0 : m = 0
        · omega
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          exact absurd hm' (hunsat n)
      | true =>
        have s1 : Sat φ 1 := (φ.eval_toEPNF 1).mp (by rw [he]; exact hunsat 0)
        have s2 : Sat φ 2 := (φ.eval_toEPNF 2).mp (by rw [he]; exact hunsat 1)
        have e1 := huniq 1 s1; have e2 := huniq 2 s2; omega
    | .all (.all (.qf (.eq a b))) =>
      have hunsat : ∀ n : Nat, ¬ (∃ y1 : Nat, ∀ y2 y3 : Nat,
          a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => n + 1)))) =
          b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => n + 1))))) := by
        intro n ⟨y1, hall⟩
        have h' := twoPointRefutesEq_sound a b h (extendEnv 0 (extendEnv y1 (fun _ => n)))
        apply h'
        intro y3
        have henv : envShiftX1 (extendEnv 0 (extendEnv y1 (fun (_ : Fin 1) => n))) =
            extendEnv 0 (extendEnv y1 (fun (_ : Fin 1) => n + 1)) := by
          funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [henv]; exact hall 0 y3
      cases neg with
      | false =>
        by_cases h0 : m = 0
        · omega
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          exact absurd hm' (hunsat n)
      | true =>
        have s1 : Sat φ 1 := (φ.eval_toEPNF 1).mp (by rw [he]; exact hunsat 0)
        have s2 : Sat φ 2 := (φ.eval_toEPNF 2).mp (by rw [he]; exact hunsat 1)
        have e1 := huniq 1 s1; have e2 := huniq 2 s2; omega
    | .all (.ex (.qf (.eq a b))) =>
      cases neg with
      | false =>
        rcases hm' with ⟨y1, hall⟩
        exact absurd hall (exAllExRefute_sound a b h m y1)
      | true =>
        have s1 : Sat φ 0 := (φ.eval_toEPNF 0).mp (by rw [he]; rintro ⟨y1, hall⟩; exact exAllExRefute_sound a b h 0 y1 hall)
        have s2 : Sat φ 1 := (φ.eval_toEPNF 1).mp (by rw [he]; rintro ⟨y1, hall⟩; exact exAllExRefute_sound a b h 1 y1 hall)
        have e1 := huniq 0 s1; have e2 := huniq 1 s2; omega
    | .all (.all (.qf (.neq a b))) =>
      cases neg with
      | false =>
        rcases hm' with ⟨y1, hall⟩
        exact absurd hall (exAllAllNeqRefute_sound a b h m y1)
      | true =>
        have s1 : Sat φ 0 := (φ.eval_toEPNF 0).mp (by rw [he]; rintro ⟨y1, hall⟩; exact exAllAllNeqRefute_sound a b h 0 y1 hall)
        have s2 : Sat φ 1 := (φ.eval_toEPNF 1).mp (by rw [he]; rintro ⟨y1, hall⟩; exact exAllAllNeqRefute_sound a b h 1 y1 hall)
        have e1 := huniq 0 s1; have e2 := huniq 1 s2; omega
    | .qf _ | .ex _ | .all (.qf (.neq _ _)) | .all (.qf (.and _ _)) | .all (.qf (.or _ _))
    | .all (.ex (.qf (.neq _ _))) | .all (.ex (.qf (.and _ _))) | .all (.ex (.qf (.or _ _)))
    | .all (.ex (.ex _)) | .all (.ex (.all _))
    | .all (.all (.qf (.and _ _))) | .all (.all (.qf (.or _ _)))
    | .all (.all (.ex _)) | .all (.all (.all _)) => simp at h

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

end RayoFOA
