import RayoFOA.Deciders.Size13Extra
import RayoFOA.Deciders.Poly4

/-!
# Size 14 Extra Deciders

High-leverage, kernel-fast general deciders targeting Size 14 holdout families.
All deciders are pure Lean 4 (no Mathlib, no `WellFounded.fix`) and 100% sound (0 `sorry`).
-/

namespace RayoFOA

/-! ## Helpers: Substitution of constants and terms -/

/-- Encode a natural number as a `Term d`. -/
def natToTerm {d : Nat} : Nat → Term d
  | 0 => .zero
  | n + 1 => .succ (natToTerm n)

theorem eval_natToTerm {d : Nat} (env : Fin (d + 1) → Nat) (n : Nat) :
    (natToTerm n : Term d).eval env = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToTerm, Term.eval, ih]

/-- Substitute constants `c2, c3` for bound variables `y2` (`var 1`) and `y3` (`var 0`)
    in a `Term 3`, yielding a `Term 1` (variables `y1 = var 0`, `x = var 1`). -/
def substY2Y3 (c2 c3 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => natToTerm c3
  | .var ⟨1, _⟩ => natToTerm c2
  | .var ⟨2, _⟩ => .var 0
  | .var ⟨3, _⟩ => .var 1
  | .succ t => .succ (substY2Y3 c2 c3 t)
  | .add a b => .add (substY2Y3 c2 c3 a) (substY2Y3 c2 c3 b)
  | .mul a b => .mul (substY2Y3 c2 c3 a) (substY2Y3 c2 c3 b)

theorem eval_substY2Y3 (c2 c3 x y1 : Nat) (t : Term 3) :
    (substY2Y3 c2 c3 t).eval (extendEnv y1 (fun _ => x)) =
    t.eval (extendEnv c3 (extendEnv c2 (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => simp [substY2Y3, Term.eval, extendEnv, eval_natToTerm]
    | 1 => simp [substY2Y3, Term.eval, extendEnv, eval_natToTerm]
    | 2 => rfl
    | 3 => rfl
  | succ t ih => simp [substY2Y3, Term.eval, ih]
  | add a b iha ihb => simp [substY2Y3, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY2Y3, Term.eval, iha, ihb]

/-- Substitute constants `c1, c2` for `y1` (`var 2`) and `y2` (`var 1`) in a `Term 3`,
    yielding a `Term 1` (variables `y3 = var 0`, `x = var 1`). -/
def substY1Y2 (c1 c2 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => natToTerm c2
  | .var ⟨2, _⟩ => natToTerm c1
  | .var ⟨3, _⟩ => .var 1
  | .succ t => .succ (substY1Y2 c1 c2 t)
  | .add a b => .add (substY1Y2 c1 c2 a) (substY1Y2 c1 c2 b)
  | .mul a b => .mul (substY1Y2 c1 c2 a) (substY1Y2 c1 c2 b)

theorem eval_substY1Y2 (c1 c2 x y3 : Nat) (t : Term 3) :
    (substY1Y2 c1 c2 t).eval (extendEnv y3 (fun _ => x)) =
    t.eval (extendEnv y3 (extendEnv c2 (extendEnv c1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => simp [substY1Y2, Term.eval, extendEnv, eval_natToTerm]
    | 2 => simp [substY1Y2, Term.eval, extendEnv, eval_natToTerm]
    | 3 => rfl
  | succ t ih => simp [substY1Y2, Term.eval, ih]
  | add a b iha ihb => simp [substY1Y2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY1Y2, Term.eval, iha, ihb]

/-- Substitute a constant `cx` for the free variable `x` (`var d`) in a `Term d`. -/
def substFreeConst {d : Nat} (cx : Nat) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then natToTerm cx else .var i
  | .succ t => .succ (substFreeConst cx t)
  | .add a b => .add (substFreeConst cx a) (substFreeConst cx b)
  | .mul a b => .mul (substFreeConst cx a) (substFreeConst cx b)

theorem eval_substFreeConst {d : Nat} (cx : Nat) (env : Fin (d + 1) → Nat)
    (hx : env ⟨d, Nat.lt_succ_self d⟩ = cx) (t : Term d) :
    (substFreeConst cx t).eval env = t.eval env := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substFreeConst]
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext h
      rw [hi, eval_natToTerm, Term.eval, hx]
    · rfl
  | succ t ih => simp [substFreeConst, Term.eval, ih]
  | add a b iha ihb => simp [substFreeConst, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substFreeConst, Term.eval, iha, ihb]

/-- Substitute a `Term d` for variable `idx` in a `Term d` (single-pass, structurally recursive). -/
def substVar {d : Nat} (idx : Fin (d + 1)) (rep : Term d) : Term d → Term d
  | .zero => .zero
  | .var i => if i == idx then rep else .var i
  | .succ t => .succ (substVar idx rep t)
  | .add a b => .add (substVar idx rep a) (substVar idx rep b)
  | .mul a b => .mul (substVar idx rep a) (substVar idx rep b)

theorem eval_substVar {d : Nat} (idx : Fin (d + 1)) (rep : Term d)
    (env : Fin (d + 1) → Nat) (heq : env idx = rep.eval env) (t : Term d) :
    (substVar idx rep t).eval env = t.eval env := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substVar]
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      subst h
      exact heq.symm
    · rfl
  | succ t ih => simp [substVar, Term.eval, ih]
  | add a b iha ihb => simp [substVar, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substVar, Term.eval, iha, ihb]

private def existsNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | m + 1 => p m || existsNat m p

private theorem existsNat_sound (n : Nat) (p : Nat → Bool) (h : existsNat n p = true) :
    ∃ y, p y = true := by
  induction n with
  | zero => simp [existsNat] at h
  | succ m ih =>
    simp only [existsNat, Bool.or_eq_true] at h
    rcases h with hm | hrest
    · exact ⟨m, hm⟩
    · exact ih hrest

private def findNat (n : Nat) (p : Nat → Bool) : Option Nat :=
  match n with
  | 0 => none
  | m + 1 =>
    match findNat m p with
    | some c => some c
    | none => if p m then some m else none

private theorem findNat_sound (n : Nat) (p : Nat → Bool) (c : Nat) (h : findNat n p = some c) :
    p c = true := by
  induction n with
  | zero => simp [findNat] at h
  | succ m ih =>
    simp only [findNat] at h
    cases hf : findNat m p with
    | some c' =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ih hf
    | none =>
      simp only [hf] at h
      split at h
      · rename_i hp
        simp only [Option.some.injEq] at h
        subst h
        exact hp
      · simp at h

private def verdictOfFindNat (n : Nat) (p : Nat → Bool) : Verdict :=
  match findNat n p with
  | some c => .witness c
  | none => .unknown

private theorem verdictOfFindNat_sound (n : Nat) (p : Nat → Bool) (φ : Formula 0)
    (h : ∀ c, p c = true → Sat φ c) : (verdictOfFindNat n p).Holds φ := by
  simp only [verdictOfFindNat]
  cases hf : findNat n p with
  | none => trivial
  | some c => exact h c (findNat_sound n p c hf)

/-! ## Decider 1: `exForall2EqDecider` (`∃y1. ∀y2. ∀y3. a = b`) -/

private def subRefuters14 (k : Nat) : List Decider :=
  [ polyPosDecider, conjDecider k, conjSubstDecider, conjCancelSubstDecider
  , bivModDecider, diophDecider k, exBivBoundDecider k, unitSuccDecider ]

private def verdictExForall2Eq (k : Nat) : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.not (.eq a b))))) =>
    let pairs : List ((Nat × Nat) × (Nat × Nat)) :=
      [ ((0, 0), (1, 0)), ((0, 0), (0, 1)), ((0, 0), (1, 1))
      , ((1, 0), (0, 1)), ((1, 0), (1, 1)), ((0, 1), (1, 1))
      , ((0, 0), (2, 0)), ((0, 0), (0, 2)), ((1, 0), (2, 0)), ((0, 1), (0, 2)) ]
    let rec go : List ((Nat × Nat) × (Nat × Nat)) → Verdict
      | [] => .unknown
      | ((c2, c3), (d2, d3)) :: rest =>
        let f := Formula.ex (.and (.eq (substY2Y3 c2 c3 a) (substY2Y3 c2 c3 b))
                                  (.eq (substY2Y3 d2 d3 a) (substY2Y3 d2 d3 b)))
        let v := runPipeline (subRefuters14 k) .both k f
        match v with
        | .unsat => .unsat
        | .allLe bnd => .allLe bnd
        | _ => go rest
    go pairs
  | _ => .unknown

theorem verdictExForall2Eq_sound (k : Nat) (φ : Formula 0) :
    (verdictExForall2Eq k φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.not (.eq a b))))) =>
    simp only [verdictExForall2Eq]
    suffices ∀ ps : List ((Nat × Nat) × (Nat × Nat)),
        (verdictExForall2Eq.go k a b ps).Holds (.ex (.not (.ex (.ex (.not (.eq a b)))))) from this _
    intro ps
    induction ps with
    | nil => trivial
    | cons p rest ih =>
      rcases p with ⟨⟨c2, c3⟩, ⟨d2, d3⟩⟩
      simp only [verdictExForall2Eq.go]
      let f := Formula.ex (.and (.eq (substY2Y3 c2 c3 a) (substY2Y3 c2 c3 b))
                                (.eq (substY2Y3 d2 d3 a) (substY2Y3 d2 d3 b)))
      have hv := runPipeline_sound (subRefuters14 k) .both k f
      have himp : ∀ x, Sat (.ex (.not (.ex (.ex (.not (.eq a b)))))) x → Sat f x := by
        intro x ⟨y1, hno⟩
        refine ⟨y1, ?_, ?_⟩
        · simp only [Formula.eval]
          rw [eval_substY2Y3, eval_substY2Y3]
          exact Classical.byContradiction fun hne => hno ⟨c2, c3, hne⟩
        · simp only [Formula.eval]
          rw [eval_substY2Y3, eval_substY2Y3]
          exact Classical.byContradiction fun hne => hno ⟨d2, d3, hne⟩
      cases hrun : runPipeline (subRefuters14 k) .both k f with
      | unsat => rw [hrun] at hv; exact fun x hx => hv x (himp x hx)
      | allLe bnd => rw [hrun] at hv; exact fun x hx => hv x (himp x hx)
      | unknown => exact ih
      | constSat => exact ih
      | witness _ => exact ih
      | notUnique _ => exact ih
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.not (.not _))))) | .ex (.not (.ex (.ex (.not (.and _ _))))) | .ex (.not (.ex (.ex (.not (.ex _))))) =>
    trivial

def exForall2EqDecider (k : Nat) : Decider :=
  ⟨verdictExForall2Eq k, verdictExForall2Eq_sound k⟩

/-! ## Decider 2: `forall2ExInstDecider` (`∀y1. ∀y2. ∃y3. a = b`) -/

private def subRefuters2Var14 (k : Nat) : List Decider :=
  [ polyPosDecider, bivModDecider, diophDecider k, exBivBoundDecider k, unitSuccDecider, bivDivRefuteDecider ]

private def verdictForall2ExInst (k : Nat) : Formula 0 → Verdict
  | .not (.ex (.ex (.not (.ex (.eq a b))))) =>
    let pts : List (Nat × Nat) :=
      [ (0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 1), (1, 2), (2, 2), (3, 0), (0, 3) ]
    let rec go : List (Nat × Nat) → Verdict
      | [] => .unknown
      | (c1, c2) :: rest =>
        let f := Formula.ex (.eq (substY1Y2 c1 c2 a) (substY1Y2 c1 c2 b))
        let v := runPipeline (subRefuters2Var14 k) .both k f
        match v with
        | .unsat => .unsat
        | .allLe bnd => .allLe bnd
        | _ => go rest
    go pts
  | _ => .unknown

theorem verdictForall2ExInst_sound (k : Nat) (φ : Formula 0) :
    (verdictForall2ExInst k φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictForall2ExInst]
    suffices ∀ ps : List (Nat × Nat),
        (verdictForall2ExInst.go k a b ps).Holds (.not (.ex (.ex (.not (.ex (.eq a b)))))) from this _
    intro ps
    induction ps with
    | nil => trivial
    | cons p rest ih =>
      rcases p with ⟨c1, c2⟩
      simp only [verdictForall2ExInst.go]
      let f := Formula.ex (.eq (substY1Y2 c1 c2 a) (substY1Y2 c1 c2 b))
      have hv := runPipeline_sound (subRefuters2Var14 k) .both k f
      have himp : ∀ x, Sat (.not (.ex (.ex (.not (.ex (.eq a b)))))) x → Sat f x := by
        intro x hno
        have hex : ∃ y3, Formula.eval (extendEnv y3 (extendEnv c2 (extendEnv c1 (fun _ => x)))) (.eq a b) :=
          Classical.byContradiction fun hne => hno ⟨c1, c2, hne⟩
        obtain ⟨y3, hy3⟩ := hex
        refine ⟨y3, ?_⟩
        simp only [Formula.eval] at hy3 ⊢
        rw [eval_substY1Y2, eval_substY1Y2]
        exact hy3
      cases hrun : runPipeline (subRefuters2Var14 k) .both k f with
      | unsat => rw [hrun] at hv; exact fun x hx => hv x (himp x hx)
      | allLe bnd => rw [hrun] at hv; exact fun x hx => hv x (himp x hx)
      | unknown => exact ih
      | constSat => exact ih
      | witness _ => exact ih
      | notUnique _ => exact ih
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.not _))))) | .not (.ex (.ex (.not (.ex (.and _ _))))) | .not (.ex (.ex (.not (.ex (.ex _))))) =>
    trivial

def forall2ExInstDecider (k : Nat) : Decider :=
  ⟨verdictForall2ExInst k, verdictForall2ExInst_sound k⟩

/-! ## Decider 3: `notExExWitnessDecider` (`¬∃y1.∃y2. a=b` and `¬∃y1.∃y2.∃y3. a=b`) -/

private def isAlwaysNeq2 (t1 t2 : Term 2) : Bool :=
  if polyStrictNeq (by omega) t1 t2 then true
  else
    match verdictMultiVarMod (.ex (.ex (.eq t1 t2))) with
    | .unsat => true
    | _ => false

private theorem isAlwaysNeq2_sound (t1 t2 : Term 2) (h : isAlwaysNeq2 t1 t2 = true)
    (env : Fin 3 → Nat) : t1.eval env ≠ t2.eval env := by
  simp only [isAlwaysNeq2] at h
  split at h
  · rename_i hp; exact polyStrictNeq_sound (by omega) t1 t2 hp env
  · intro heq
    have hsat : Sat (.ex (.ex (.eq t1 t2))) (env 2) := by
      refine ⟨env 1, env 0, ?_⟩
      have henv : extendEnv (env 0) (extendEnv (env 1) (fun _ => env 2)) = env := by
        funext ⟨i, hi⟩
        match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [henv]; exact heq
    cases hm : verdictMultiVarMod (.ex (.ex (.eq t1 t2))) with
    | unsat =>
      have hs := verdictMultiVarMod_sound (.ex (.ex (.eq t1 t2)))
      rw [hm] at hs; exact hs (env 2) hsat
    | _ => rw [hm] at h; simp at h

private def checkEqAlwaysFalse2 (a b : Term 2) : Bool :=
  if isAlwaysNeq2 a b then true
  else
    let ok0 := isAlwaysNeq2 (substVar 0 .zero a) (substVar 0 .zero b) &&
               isAlwaysNeq2 (substVar 0 (.succ (.var 0)) a) (substVar 0 (.succ (.var 0)) b)
    let ok1 := isAlwaysNeq2 (substVar 1 .zero a) (substVar 1 .zero b) &&
               isAlwaysNeq2 (substVar 1 (.succ (.var 1)) a) (substVar 1 (.succ (.var 1)) b)
    ok0 || ok1

private theorem checkEqAlwaysFalse2_sound (a b : Term 2) (h : checkEqAlwaysFalse2 a b = true)
    (env : Fin 3 → Nat) : a.eval env ≠ b.eval env := by
  simp only [checkEqAlwaysFalse2] at h
  split at h
  · rename_i h0; exact isAlwaysNeq2_sound a b h0 env
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hz, hs⟩ | ⟨hz, hs⟩
    · cases h0 : env 0 with
      | zero =>
        have h1 := isAlwaysNeq2_sound _ _ hz env
        rw [eval_substVar 0 .zero env h0, eval_substVar 0 .zero env h0] at h1
        exact h1
      | succ n =>
        let env' : Fin 3 → Nat := extendEnv n (extendEnv (env 1) (fun _ => env 2))
        have h1 := isAlwaysNeq2_sound _ _ hs env'
        have hsub : ∀ t : Term 2, (substVar 0 (.succ (.var 0)) t).eval env' = t.eval env := by
          intro t; induction t with
          | zero => rfl
          | var i => rcases i with ⟨i, hi⟩; match i with | 0 => simp [substVar, Term.eval, env', extendEnv, h0] | 1 => rfl | 2 => rfl
          | succ _ ih => simp [substVar, Term.eval, ih]
          | add _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
        rw [hsub a, hsub b] at h1; exact h1
    · cases h1v : env 1 with
      | zero =>
        have h1 := isAlwaysNeq2_sound _ _ hz env
        rw [eval_substVar 1 .zero env h1v, eval_substVar 1 .zero env h1v] at h1
        exact h1
      | succ n =>
        let env' : Fin 3 → Nat := extendEnv (env 0) (extendEnv n (fun _ => env 2))
        have h1 := isAlwaysNeq2_sound _ _ hs env'
        have hsub : ∀ t : Term 2, (substVar 1 (.succ (.var 1)) t).eval env' = t.eval env := by
          intro t; induction t with
          | zero => rfl
          | var i => rcases i with ⟨i, hi⟩; match i with | 0 => rfl | 1 => simp [substVar, Term.eval, env', extendEnv, h1v] | 2 => rfl
          | succ _ ih => simp [substVar, Term.eval, ih]
          | add _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
        rw [hsub a, hsub b] at h1; exact h1

private def isAlwaysNeq3 (t1 t2 : Term 3) : Bool :=
  if polyStrictNeq (by omega) t1 t2 then true
  else
    match verdictMultiVarMod (.ex (.ex (.ex (.eq t1 t2)))) with
    | .unsat => true
    | _ => false

private theorem isAlwaysNeq3_sound (t1 t2 : Term 3) (h : isAlwaysNeq3 t1 t2 = true)
    (env : Fin 4 → Nat) : t1.eval env ≠ t2.eval env := by
  simp only [isAlwaysNeq3] at h
  split at h
  · rename_i hp; exact polyStrictNeq_sound (by omega) t1 t2 hp env
  · intro heq
    have hsat : Sat (.ex (.ex (.ex (.eq t1 t2)))) (env 3) := by
      refine ⟨env 2, env 1, env 0, ?_⟩
      have henv : extendEnv (env 0) (extendEnv (env 1) (extendEnv (env 2) (fun _ => env 3))) = env := by
        funext ⟨i, hi⟩
        match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      rw [henv]; exact heq
    cases hm : verdictMultiVarMod (.ex (.ex (.ex (.eq t1 t2)))) with
    | unsat =>
      have hs := verdictMultiVarMod_sound (.ex (.ex (.ex (.eq t1 t2))))
      rw [hm] at hs; exact hs (env 3) hsat
    | _ => rw [hm] at h; simp at h

private def checkEqAlwaysFalse3 (a b : Term 3) : Bool :=
  if isAlwaysNeq3 a b then true
  else
    let ok0 := isAlwaysNeq3 (substVar 0 .zero a) (substVar 0 .zero b) &&
               isAlwaysNeq3 (substVar 0 (.succ (.var 0)) a) (substVar 0 (.succ (.var 0)) b)
    let ok1 := isAlwaysNeq3 (substVar 1 .zero a) (substVar 1 .zero b) &&
               isAlwaysNeq3 (substVar 1 (.succ (.var 1)) a) (substVar 1 (.succ (.var 1)) b)
    let ok2 := isAlwaysNeq3 (substVar 2 .zero a) (substVar 2 .zero b) &&
               isAlwaysNeq3 (substVar 2 (.succ (.var 2)) a) (substVar 2 (.succ (.var 2)) b)
    ok0 || ok1 || ok2

private theorem checkEqAlwaysFalse3_sound (a b : Term 3) (h : checkEqAlwaysFalse3 a b = true)
    (env : Fin 4 → Nat) : a.eval env ≠ b.eval env := by
  simp only [checkEqAlwaysFalse3] at h
  split at h
  · rename_i h0; exact isAlwaysNeq3_sound a b h0 env
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨hz, hs⟩ | ⟨hz, hs⟩) | ⟨hz, hs⟩
    · cases h0 : env 0 with
      | zero =>
        have h1 := isAlwaysNeq3_sound _ _ hz env
        rw [eval_substVar 0 .zero env h0, eval_substVar 0 .zero env h0] at h1
        exact h1
      | succ n =>
        let env' : Fin 4 → Nat := extendEnv n (extendEnv (env 1) (extendEnv (env 2) (fun _ => env 3)))
        have h1 := isAlwaysNeq3_sound _ _ hs env'
        have hsub : ∀ t : Term 3, (substVar 0 (.succ (.var 0)) t).eval env' = t.eval env := by
          intro t; induction t with
          | zero => rfl
          | var i => rcases i with ⟨i, hi⟩; match i with | 0 => simp [substVar, Term.eval, env', extendEnv, h0] | 1 => rfl | 2 => rfl | 3 => rfl
          | succ _ ih => simp [substVar, Term.eval, ih]
          | add _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
        rw [hsub a, hsub b] at h1; exact h1
    · cases h1v : env 1 with
      | zero =>
        have h1 := isAlwaysNeq3_sound _ _ hz env
        rw [eval_substVar 1 .zero env h1v, eval_substVar 1 .zero env h1v] at h1
        exact h1
      | succ n =>
        let env' : Fin 4 → Nat := extendEnv (env 0) (extendEnv n (extendEnv (env 2) (fun _ => env 3)))
        have h1 := isAlwaysNeq3_sound _ _ hs env'
        have hsub : ∀ t : Term 3, (substVar 1 (.succ (.var 1)) t).eval env' = t.eval env := by
          intro t; induction t with
          | zero => rfl
          | var i => rcases i with ⟨i, hi⟩; match i with | 0 => rfl | 1 => simp [substVar, Term.eval, env', extendEnv, h1v] | 2 => rfl | 3 => rfl
          | succ _ ih => simp [substVar, Term.eval, ih]
          | add _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
        rw [hsub a, hsub b] at h1; exact h1
    · cases h2v : env 2 with
      | zero =>
        have h1 := isAlwaysNeq3_sound _ _ hz env
        rw [eval_substVar 2 .zero env h2v, eval_substVar 2 .zero env h2v] at h1
        exact h1
      | succ n =>
        let env' : Fin 4 → Nat := extendEnv (env 0) (extendEnv (env 1) (extendEnv n (fun _ => env 3)))
        have h1 := isAlwaysNeq3_sound _ _ hs env'
        have hsub : ∀ t : Term 3, (substVar 2 (.succ (.var 2)) t).eval env' = t.eval env := by
          intro t; induction t with
          | zero => rfl
          | var i => rcases i with ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => simp [substVar, Term.eval, env', extendEnv, h2v] | 3 => rfl
          | succ _ ih => simp [substVar, Term.eval, ih]
          | add _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [substVar, Term.eval, ih1, ih2]
        rw [hsub a, hsub b] at h1; exact h1

private def verdictNotExExWitness : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    let rec go : List Nat → Verdict
      | [] => .unknown
      | c :: rest =>
        if checkEqAlwaysFalse2 (substFreeConst c a) (substFreeConst c b) then .witness c
        else go rest
    go [0, 1, 2, 3, 4, 5, 6]
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    let rec go3 : List Nat → Verdict
      | [] => .unknown
      | c :: rest =>
        if checkEqAlwaysFalse3 (substFreeConst c a) (substFreeConst c b) then .witness c
        else go3 rest
    go3 [0, 1, 2, 3, 4, 5]
  | _ => .unknown

theorem verdictNotExExWitness_sound (φ : Formula 0) :
    (verdictNotExExWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExExWitness]
    suffices ∀ cs : List Nat, (verdictNotExExWitness.go a b cs).Holds (.not (.ex (.ex (.eq a b)))) from this _
    intro cs
    induction cs with
    | nil => trivial
    | cons c rest ih =>
      simp only [verdictNotExExWitness.go]
      split
      · rename_i hok
        intro ⟨y1, y2, heq⟩
        let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
        have hne := checkEqAlwaysFalse2_sound _ _ hok env
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
        exact hne heq
      · exact ih
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    simp only [verdictNotExExWitness]
    suffices ∀ cs : List Nat, (verdictNotExExWitness.go3 a b cs).Holds (.not (.ex (.ex (.ex (.eq a b))))) from this _
    intro cs
    induction cs with
    | nil => trivial
    | cons c rest ih =>
      simp only [verdictNotExExWitness.go3]
      split
      · rename_i hok
        intro ⟨y1, y2, y3, heq⟩
        let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => c)))
        have hne := checkEqAlwaysFalse3_sound _ _ hok env
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
        exact hne heq
      · exact ih
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.and _ _)))) | .not (.ex (.ex (.ex (.ex _)))) =>
    trivial

def notExExWitnessDecider : Decider :=
  ⟨verdictNotExExWitness, verdictNotExExWitness_sound⟩

/-! ## Decider 4: `exExAndSubstDecider` (`∃y1.∃y2. (a1 = b1 ∧ a2 = b2)`) -/

private def trySubstPair2 (a1 b1 a2 b2 : Term 2) : Bool :=
  let checkSub (idx : Fin 3) (t : Term 2) : Bool :=
    checkEqAlwaysFalse2 (substVar idx t a2) (substVar idx t b2)
  match a1, b1 with
  | .var i, t => checkSub i t
  | t, .var i => checkSub i t
  | .zero, .add (.var i) (.var j) =>
    checkEqAlwaysFalse2 (substVar j .zero (substVar i .zero a2)) (substVar j .zero (substVar i .zero b2))
  | .add (.var i) (.var j), .zero =>
    checkEqAlwaysFalse2 (substVar j .zero (substVar i .zero a2)) (substVar j .zero (substVar i .zero b2))
  | _, _ => false

private theorem trySubstPair2_sound (a1 b1 a2 b2 : Term 2) (h : trySubstPair2 a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  simp only [trySubstPair2] at h
  cases a1 with
  | var i =>
    have hne := checkEqAlwaysFalse2_sound _ _ h env
    rw [eval_substVar i b1 env h1, eval_substVar i b1 env h1] at hne
    exact hne h2
  | zero =>
    cases b1 with
    | var i =>
      have hne := checkEqAlwaysFalse2_sound _ _ h env
      rw [eval_substVar i .zero env h1.symm, eval_substVar i .zero env h1.symm] at hne
      exact hne h2
    | add t1 t2 =>
      cases t1 with
      | var i =>
        cases t2 with
        | var j =>
          simp only [Term.eval] at h1
          have hi : env i = 0 := by omega
          have hj : env j = 0 := by omega
          have hne := checkEqAlwaysFalse2_sound _ _ h env
          rw [eval_substVar j .zero env hj, eval_substVar j .zero env hj,
              eval_substVar i .zero env hi, eval_substVar i .zero env hi] at hne
          exact hne h2
        | zero | succ _ | add _ _ | mul _ _ => simp at h
      | zero | succ _ | add _ _ | mul _ _ => simp at h
    | zero | succ _ | mul _ _ => simp at h
  | add t1 t2 =>
    cases b1 with
    | var i =>
      have hne := checkEqAlwaysFalse2_sound _ _ h env
      rw [eval_substVar i (.add t1 t2) env h1.symm, eval_substVar i (.add t1 t2) env h1.symm] at hne
      exact hne h2
    | zero =>
      cases t1 with
      | var i =>
        cases t2 with
        | var j =>
          simp only [Term.eval] at h1
          have hi : env i = 0 := by omega
          have hj : env j = 0 := by omega
          have hne := checkEqAlwaysFalse2_sound _ _ h env
          rw [eval_substVar j .zero env hj, eval_substVar j .zero env hj,
              eval_substVar i .zero env hi, eval_substVar i .zero env hi] at hne
          exact hne h2
        | zero | succ _ | add _ _ | mul _ _ => simp at h
      | zero | succ _ | add _ _ | mul _ _ => simp at h
    | succ _ | add _ _ | mul _ _ => simp at h
  | succ _ =>
    cases b1 with
    | var i =>
      have hne := checkEqAlwaysFalse2_sound _ _ h env
      rw [eval_substVar i _ env h1.symm, eval_substVar i _ env h1.symm] at hne
      exact hne h2
    | zero | succ _ | add _ _ | mul _ _ => simp at h
  | mul _ _ =>
    cases b1 with
    | var i =>
      have hne := checkEqAlwaysFalse2_sound _ _ h env
      rw [eval_substVar i _ env h1.symm, eval_substVar i _ env h1.symm] at hne
      exact hne h2
    | zero | succ _ | add _ _ | mul _ _ => simp at h

private def tryCancelAddZero2 (a1 b1 a2 b2 : Term 2) : Bool :=
  let check0 (i : Fin 3) : Bool := checkEqAlwaysFalse2 (substVar i .zero a2) (substVar i .zero b2)
  let oneDir (u v : Term 2) : Bool :=
    match v with
    | .add t1 t2 =>
      (match t2 with | .var i => (u == t1) && check0 i | _ => false) ||
      (match t1 with | .var i => (u == t2) && check0 i | _ => false)
    | _ => false
  oneDir a1 b1 || oneDir b1 a1

private theorem tryCancelAddZero2_sound (a1 b1 a2 b2 : Term 2) (h : tryCancelAddZero2 a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have helper : ∀ u v : Term 2,
      (match v with
       | .add t1 t2 =>
         (match t2 with | .var i => (u == t1) && checkEqAlwaysFalse2 (substVar i .zero a2) (substVar i .zero b2) | _ => false) ||
         (match t1 with | .var i => (u == t2) && checkEqAlwaysFalse2 (substVar i .zero a2) (substVar i .zero b2) | _ => false)
       | _ => false) = true → u.eval env = v.eval env → False := by
    intro u v hm huv
    cases v with
    | add t1 t2 =>
      simp only [Bool.or_eq_true] at hm
      rcases hm with hr | hl
      · cases t2 with
        | var i =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          rcases hr with ⟨rfl, hne⟩
          simp only [Term.eval] at huv
          have hi : env i = (.zero : Term 2).eval env := by simp only [Term.eval]; omega
          have hf := checkEqAlwaysFalse2_sound _ _ hne env
          rw [eval_substVar i .zero env hi, eval_substVar i .zero env hi] at hf
          exact hf h2
        | zero | succ _ | add _ _ | mul _ _ => simp at hr
      · cases t1 with
        | var i =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hl
          rcases hl with ⟨rfl, hne⟩
          simp only [Term.eval] at huv
          have hi : env i = (.zero : Term 2).eval env := by simp only [Term.eval]; omega
          have hf := checkEqAlwaysFalse2_sound _ _ hne env
          rw [eval_substVar i .zero env hi, eval_substVar i .zero env hi] at hf
          exact hf h2
        | zero | succ _ | add _ _ | mul _ _ => simp at hl
    | zero | var _ | succ _ | mul _ _ => simp at hm
  simp only [tryCancelAddZero2, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact helper a1 b1 hl h1
  · exact helper b1 a1 hr h1.symm

private def verdictExExAndSubst : Formula 0 → Verdict
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    if trySubstPair2 a1 b1 a2 b2 || trySubstPair2 a2 b2 a1 b1 ||
       tryCancelAddZero2 a1 b1 a2 b2 || tryCancelAddZero2 a2 b2 a1 b1 then .unsat else .unknown
  | _ => .unknown

theorem verdictExExAndSubst_sound (φ : Formula 0) :
    (verdictExExAndSubst φ).Holds φ := by
  match φ with
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    simp only [verdictExExAndSubst]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, h1, h2⟩
      rcases h with ((h1' | h2') | h3') | h4'
      · exact trySubstPair2_sound a1 b1 a2 b2 h1' _ h1 h2
      · exact trySubstPair2_sound a2 b2 a1 b1 h2' _ h2 h1
      · exact tryCancelAddZero2_sound a1 b1 a2 b2 h3' _ h1 h2
      · exact tryCancelAddZero2_sound a2 b2 a1 b1 h4' _ h2 h1
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _))) =>
    trivial

def exExAndSubstDecider : Decider :=
  ⟨verdictExExAndSubst, verdictExExAndSubst_sound⟩

/-! ## Decider 5: `fastExWitnessDecider` (targeted witness search on pure `ex` formulas) -/

private def verdictFastExWitness : Formula 0 → Verdict
  | .ex (.eq a b) =>
    verdictOfFindNat 21 fun x => existsNat 21 fun y =>
      a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x))
  | .ex (.ex (.eq a b)) =>
    verdictOfFindNat 11 fun x => existsNat 11 fun y1 => existsNat 11 fun y2 =>
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ==
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    verdictOfFindNat 9 fun x => existsNat 9 fun y1 => existsNat 9 fun y2 =>
      let env := extendEnv y2 (extendEnv y1 (fun _ => x))
      a1.eval env == b1.eval env && a2.eval env == b2.eval env
  | _ => .unknown

theorem verdictFastExWitness_sound (φ : Formula 0) :
    (verdictFastExWitness φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    exact verdictOfFindNat_sound _ _ _ fun c h1 => by
      obtain ⟨y, hy⟩ := existsNat_sound _ _ h1
      exact ⟨y, beq_iff_eq.mp hy⟩
  | .ex (.ex (.eq a b)) =>
    exact verdictOfFindNat_sound _ _ _ fun c h1 => by
      obtain ⟨y1, hy1⟩ := existsNat_sound _ _ h1
      obtain ⟨y2, hy2⟩ := existsNat_sound _ _ hy1
      exact ⟨y1, y2, beq_iff_eq.mp hy2⟩
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    exact verdictOfFindNat_sound _ _ _ fun c h1 => by
      obtain ⟨y1, hy1⟩ := existsNat_sound _ _ h1
      obtain ⟨y2, hy2⟩ := existsNat_sound _ _ hy1
      simp only [Bool.and_eq_true, beq_iff_eq] at hy2
      exact ⟨y1, y2, hy2.1, hy2.2⟩
  | .eq _ _ | .not _ | .and _ _
  | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _))) =>
    trivial

def fastExWitnessDecider : Decider :=
  ⟨verdictFastExWitness, verdictFastExWitness_sound⟩

/-! ## Decider 6: `exForallExInstDecider` (`∃y1. ∀y2. ∃y3. a = b`) -/

private def hasAddVar {d : Nat} (idx : Fin (d + 1)) : Term d → Bool
  | .var i => i == idx
  | .add a b => hasAddVar idx a || hasAddVar idx b
  | _ => false

private theorem hasAddVar_le {d : Nat} (idx : Fin (d + 1)) (t : Term d) (h : hasAddVar idx t = true)
    (env : Fin (d + 1) → Nat) : env idx ≤ t.eval env := by
  induction t with
  | zero => simp [hasAddVar] at h
  | var i =>
    simp only [hasAddVar, beq_iff_eq] at h; subst h; exact Nat.le_refl _
  | succ _ => simp [hasAddVar] at h
  | mul _ _ => simp [hasAddVar] at h
  | add a b iha ihb =>
    simp only [hasAddVar, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · exact Nat.le_trans (iha ha) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ihb hb) (Nat.le_add_left _ _)

private def hasMulVar {d : Nat} (idx : Fin (d + 1)) : Term d → Bool
  | .var i => i == idx
  | .mul a b => hasMulVar idx a || hasMulVar idx b
  | _ => false

private theorem hasMulVar_dvd {d : Nat} (idx : Fin (d + 1)) (t : Term d) (h : hasMulVar idx t = true)
    (env : Fin (d + 1) → Nat) : env idx ∣ t.eval env := by
  induction t with
  | zero => simp [hasMulVar] at h
  | var i =>
    simp only [hasMulVar, beq_iff_eq] at h; subst h; exact Nat.dvd_refl _
  | succ _ => simp [hasMulVar] at h
  | add _ _ => simp [hasMulVar] at h
  | mul a b iha ihb =>
    simp only [hasMulVar, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · exact Nat.dvd_trans (iha ha) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ihb hb) (Nat.dvd_mul_left _ _)

private def leOneOfEqOne {d : Nat} (idx : Fin (d + 1)) : Term d → Bool
  | .var i => i == idx
  | .succ t => hasAddVar idx t
  | .add a b => hasAddVar idx a || hasAddVar idx b
  | .mul a b => leOneOfEqOne idx a || leOneOfEqOne idx b
  | .zero => false

private theorem leOneOfEqOne_sound {d : Nat} (idx : Fin (d + 1)) (t : Term d)
    (h : leOneOfEqOne idx t = true) (env : Fin (d + 1) → Nat) (ht : t.eval env = 1) :
    env idx ≤ 1 := by
  induction t with
  | zero => simp [leOneOfEqOne] at h
  | var i =>
    simp only [leOneOfEqOne, beq_iff_eq] at h; subst h; simp only [Term.eval] at ht; omega
  | succ t _ =>
    simp only [leOneOfEqOne] at h
    have hle := hasAddVar_le idx t h env
    simp only [Term.eval] at ht; omega
  | add a b _ _ =>
    simp only [leOneOfEqOne, Bool.or_eq_true] at h
    simp only [Term.eval] at ht
    rcases h with ha | hb
    · have := hasAddVar_le idx a ha env; omega
    · have := hasAddVar_le idx b hb env; omega
  | mul a b iha ihb =>
    simp only [leOneOfEqOne, Bool.or_eq_true] at h
    simp only [Term.eval] at ht
    have h1 := Nat.eq_one_of_mul_eq_one_right ht
    have h2 := Nat.eq_one_of_mul_eq_one_left ht
    rcases h with ha | hb
    · exact iha ha h1
    · exact ihb hb h2

private def verdictExForallExInst : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    -- In Term 3: var 0 = y3, var 1 = y2, var 2 = y1, var 3 = x.
    let cands : List (Term 3) :=
      [ .zero, .succ .zero, .succ (.succ .zero)
      , .succ (.var 2), .succ (.succ (.var 2)), .succ (.succ (.succ (.var 2)))
      , .succ (.var 3), .succ (.succ (.var 3)), .succ (.add (.var 2) (.var 3)) ]
    let unsatCheck := cands.any fun rep =>
      checkEqAlwaysFalse3 (substVar 1 rep a) (substVar 1 rep b)
    if unsatCheck then .unsat
    else
      -- Check if y2 = 0 forces x = 0 (0 = ... + x + ...)
      let a0 := substVar 1 .zero a
      let b0 := substVar 1 .zero b
      if (a0 == .zero && hasAddVar 3 b0) || (b0 == .zero && hasAddVar 3 a0) then .allLe 0
      else
        -- Check if y2 = 1 forces x ≤ 1 (1 = ... * (... + x + ...) ...)
        let a1 := substVar 1 (.succ .zero) a
        let b1 := substVar 1 (.succ .zero) b
        if (a1 == .succ .zero && leOneOfEqOne 3 b1) || (b1 == .succ .zero && leOneOfEqOne 3 a1) then .allLe 1
        else .unknown
  | _ => .unknown

theorem verdictExForallExInst_sound (φ : Formula 0) :
    (verdictExForallExInst φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictExForallExInst]
    split
    · rename_i hunsat
      simp only [List.any_eq_true] at hunsat
      obtain ⟨rep, hmem, hrep⟩ := hunsat
      intro x ⟨y1, hno⟩
      let y2v := rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
      have hrep_indep : ∀ y3' y2', rep.eval (extendEnv y3' (extendEnv y2' (extendEnv y1 (fun _ => x)))) = y2v := by
        intro y3' y2'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hex : ∃ y3, Formula.eval (extendEnv y3 (extendEnv y2v (extendEnv y1 (fun _ => x)))) (.eq a b) :=
        Classical.byContradiction fun hne => hno ⟨y2v, hne⟩
      obtain ⟨y3, hy3⟩ := hex
      let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2v (extendEnv y1 (fun _ => x)))
      have hne := checkEqAlwaysFalse3_sound _ _ hrep env
      have h1 : env 1 = rep.eval env := (hrep_indep y3 y2v).symm
      rw [eval_substVar 1 rep env h1, eval_substVar 1 rep env h1] at hne
      exact hne hy3
    · split
      · rename_i h0
        intro x ⟨y1, hno⟩
        have hex : ∃ y3, Formula.eval (extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ => x)))) (.eq a b) :=
          Classical.byContradiction fun hne => hno ⟨0, hne⟩
        obtain ⟨y3, hy3⟩ := hex
        let env : Fin 4 → Nat := extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ => x)))
        have hsub : (substVar 1 .zero a).eval env = (substVar 1 .zero b).eval env := by
          rw [eval_substVar 1 .zero env rfl, eval_substVar 1 .zero env rfl]; exact hy3
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
        · have hle := hasAddVar_le 3 _ hb0 env
          rw [ha0] at hsub; simp only [Term.eval, env, extendEnv] at hsub hle; omega
        · have hle := hasAddVar_le 3 _ ha0 env
          rw [hb0] at hsub; simp only [Term.eval, env, extendEnv] at hsub hle; omega
      · split
        · rename_i h1
          intro x ⟨y1, hno⟩
          have hex : ∃ y3, Formula.eval (extendEnv y3 (extendEnv 1 (extendEnv y1 (fun _ => x)))) (.eq a b) :=
            Classical.byContradiction fun hne => hno ⟨1, hne⟩
          obtain ⟨y3, hy3⟩ := hex
          let env : Fin 4 → Nat := extendEnv y3 (extendEnv 1 (extendEnv y1 (fun _ => x)))
          have hsub : (substVar 1 (.succ .zero) a).eval env = (substVar 1 (.succ .zero) b).eval env := by
            rw [eval_substVar 1 (.succ .zero) env rfl, eval_substVar 1 (.succ .zero) env rfl]; exact hy3
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
          · rw [ha1] at hsub; simp only [Term.eval] at hsub
            exact leOneOfEqOne_sound 3 _ hb1 env hsub.symm
          · rw [hb1] at hsub; simp only [Term.eval] at hsub
            exact leOneOfEqOne_sound 3 _ ha1 env hsub
        · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _))))) =>
    trivial

def exForallExInstDecider : Decider :=
  ⟨verdictExForallExInst, verdictExForallExInst_sound⟩

/-! ## Decider 7: `mulFactorDivDecider` (`f ∣ a ∧ f ∣ b` with `a = S(b)` or `S(f) = b` on `ex(ex(eq))`) -/

private def mulFactors {d : Nat} : Term d → List (Term d)
  | .mul a b => mulFactors a ++ mulFactors b
  | t => [t]

private theorem mulFactors_dvd {d : Nat} (t f : Term d) (hf : f ∈ mulFactors t)
    (env : Fin (d + 1) → Nat) : f.eval env ∣ t.eval env := by
  induction t with
  | mul a b iha ihb =>
    simp only [mulFactors, List.mem_append] at hf
    simp only [Term.eval]
    rcases hf with ha | hb
    · exact Nat.dvd_trans (iha ha) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ihb hb) (Nat.dvd_mul_left _ _)
  | zero | var _ | succ _ | add _ _ =>
    simp only [mulFactors, List.mem_singleton] at hf
    subst hf; exact Nat.dvd_refl _

private theorem dvd_succ_eq_one {a b : Nat} (ha : a ∣ b) (hb : a ∣ b + 1) : a = 1 := by
  have h1 : a ∣ (b + 1) - b := Nat.dvd_sub hb ha
  rw [Nat.add_sub_cancel_left] at h1
  exact Nat.eq_one_of_dvd_one h1

private def checkFactorForcesOne2 (a b : Term 2) (f : Term 2) : Verdict :=
  match f with
  | .var ⟨2, _⟩ => .allLe 1
  | .succ (.var ⟨2, _⟩) => .allLe 0
  | .var i =>
    if checkEqAlwaysFalse2 (substVar i (.succ .zero) a) (substVar i (.succ .zero) b) then .unsat
    else .unknown
  | .succ (.var i) =>
    if checkEqAlwaysFalse2 (substVar i .zero a) (substVar i .zero b) then .unsat
    else .unknown
  | _ => .unknown

private theorem checkFactorForcesOne2_sound (a b f : Term 2)
    (hf : ∀ x y1 y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
                     b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) →
                     f.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) = 1) :
    (checkFactorForcesOne2 a b f).Holds (.ex (.ex (.eq a b))) := by
  match f with
  | .var ⟨2, _⟩ =>
    intro x ⟨y1, y2, h⟩
    have := hf x y1 y2 h
    simp only [Term.eval, extendEnv] at this; omega
  | .succ (.var ⟨2, _⟩) =>
    intro x ⟨y1, y2, h⟩
    have := hf x y1 y2 h
    simp only [Term.eval, extendEnv] at this; omega
  | .var ⟨0, hi⟩ =>
    simp only [checkFactorForcesOne2]
    split
    · rename_i hne
      intro x ⟨y1, y2, h⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
      have h1 : env ⟨0, hi⟩ = (.succ .zero : Term 2).eval env := hf x y1 y2 h
      have hfalse := checkEqAlwaysFalse2_sound _ _ hne env
      rw [eval_substVar ⟨0, hi⟩ (.succ .zero) env h1, eval_substVar ⟨0, hi⟩ (.succ .zero) env h1] at hfalse
      exact hfalse h
    · trivial
  | .var ⟨1, hi⟩ =>
    simp only [checkFactorForcesOne2]
    split
    · rename_i hne
      intro x ⟨y1, y2, h⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
      have h1 : env ⟨1, hi⟩ = (.succ .zero : Term 2).eval env := hf x y1 y2 h
      have hfalse := checkEqAlwaysFalse2_sound _ _ hne env
      rw [eval_substVar ⟨1, hi⟩ (.succ .zero) env h1, eval_substVar ⟨1, hi⟩ (.succ .zero) env h1] at hfalse
      exact hfalse h
    · trivial
  | .succ (.var ⟨0, hi⟩) =>
    simp only [checkFactorForcesOne2]
    split
    · rename_i hne
      intro x ⟨y1, y2, h⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
      have h1 : env ⟨0, hi⟩ = (.zero : Term 2).eval env := by
        have := hf x y1 y2 h; simp only [Term.eval, env, extendEnv] at this ⊢; omega
      have hfalse := checkEqAlwaysFalse2_sound _ _ hne env
      rw [eval_substVar ⟨0, hi⟩ .zero env h1, eval_substVar ⟨0, hi⟩ .zero env h1] at hfalse
      exact hfalse h
    · trivial
  | .succ (.var ⟨1, hi⟩) =>
    simp only [checkFactorForcesOne2]
    split
    · rename_i hne
      intro x ⟨y1, y2, h⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
      have h1 : env ⟨1, hi⟩ = (.zero : Term 2).eval env := by
        have := hf x y1 y2 h; simp only [Term.eval, env, extendEnv] at this ⊢; omega
      have hfalse := checkEqAlwaysFalse2_sound _ _ hne env
      rw [eval_substVar ⟨1, hi⟩ .zero env h1, eval_substVar ⟨1, hi⟩ .zero env h1] at hfalse
      exact hfalse h
    · trivial
  | .zero | .succ .zero | .succ (.succ _) | .succ (.add _ _) | .succ (.mul _ _)
  | .add _ _ | .mul _ _ => trivial

private def tryMulDivDir2 (a b aOrig bOrig : Term 2) : Verdict :=
  -- If `a = S(a')`, any common factor `f` of `a'` and `b` must equal 1!
  match a with
  | .succ a' =>
    let fs := mulFactors a'
    let gs := mulFactors b
    let rec go : List (Term 2) → Verdict
      | [] => .unknown
      | f :: rest =>
        if gs.contains f then
          match checkFactorForcesOne2 aOrig bOrig f with
          | .unknown => go rest
          | v => v
        else go rest
    go fs
  | _ => .unknown

private theorem tryMulDivDir2_sound (a b aOrig bOrig : Term 2)
    (heq_orig : ∀ env : Fin 3 → Nat, aOrig.eval env = bOrig.eval env → a.eval env = b.eval env) :
    (tryMulDivDir2 a b aOrig bOrig).Holds (.ex (.ex (.eq aOrig bOrig))) := by
  cases a with
  | succ a' =>
    simp only [tryMulDivDir2]
    suffices ∀ fs : List (Term 2), (∀ f ∈ fs, f ∈ mulFactors a') →
        (tryMulDivDir2.go aOrig bOrig (mulFactors b) fs).Holds (.ex (.ex (.eq aOrig bOrig))) from
      this (mulFactors a') (fun _ h => h)
    intro fs hsub
    induction fs with
    | nil => trivial
    | cons f rest ih =>
      simp only [tryMulDivDir2.go]
      split
      · rename_i hmem
        have hf_a' : f ∈ mulFactors a' := hsub f (List.mem_cons_self ..)
        have hf_b : f ∈ mulFactors b := by
          simp only [List.contains_eq_mem, decide_eq_true_eq] at hmem; exact hmem
        have hf1 : ∀ x y1 y2, aOrig.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
            bOrig.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) →
            f.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) = 1 := by
          intro x y1 y2 h
          let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
          have hab : a'.eval env + 1 = b.eval env := heq_orig env h
          have hd1 := mulFactors_dvd a' f hf_a' env
          have hd2 := mulFactors_dvd b f hf_b env
          rw [← hab] at hd2
          exact dvd_succ_eq_one hd1 hd2
        have hv := checkFactorForcesOne2_sound aOrig bOrig f hf1
        cases hc : checkFactorForcesOne2 aOrig bOrig f with
        | unknown => exact ih (fun g hg => hsub g (List.mem_cons_of_mem f hg))
        | unsat => rw [hc] at hv; exact hv
        | constSat => rw [hc] at hv; exact hv
        | witness _ => rw [hc] at hv; exact hv
        | allLe _ => rw [hc] at hv; exact hv
        | notUnique _ => rw [hc] at hv; exact hv
      · exact ih (fun g hg => hsub g (List.mem_cons_of_mem f hg))
  | zero | var _ | add _ _ | mul _ _ => trivial

private def verdictMulFactorDiv : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) =>
    match tryMulDivDir2 a b a b with
    | .unknown => tryMulDivDir2 b a a b
    | v => v
  | _ => .unknown

theorem verdictMulFactorDiv_sound (φ : Formula 0) :
    (verdictMulFactorDiv φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [verdictMulFactorDiv]
    have h1 := tryMulDivDir2_sound a b a b (fun _ h => h)
    have h2 := tryMulDivDir2_sound b a a b (fun _ h => h.symm)
    cases hv : tryMulDivDir2 a b a b with
    | unknown => exact h2
    | unsat => rw [hv] at h1; exact h1
    | constSat => rw [hv] at h1; exact h1
    | witness _ => rw [hv] at h1; exact h1
    | allLe _ => rw [hv] at h1; exact h1
    | notUnique _ => rw [hv] at h1; exact h1
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) => trivial

def mulFactorDivDecider : Decider :=
  ⟨verdictMulFactorDiv, verdictMulFactorDiv_sound⟩

/-! ## Decider 8: `exNotExWitnessDecider` (`∃y1. ¬∃y2. a=b` and `∃y1. ¬∃y2.∃y3. a=b`) -/

private def verdictExNotExWitness : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) =>
    verdictOfFindNat 5 fun x => existsNat 5 fun y1 =>
      let a' := substVar 1 (natToTerm y1) (substFreeConst x a)
      let b' := substVar 1 (natToTerm y1) (substFreeConst x b)
      checkEqAlwaysFalse2 a' b'
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    verdictOfFindNat 4 fun x => existsNat 4 fun y1 =>
      let a' := substVar 2 (natToTerm y1) (substFreeConst x a)
      let b' := substVar 2 (natToTerm y1) (substFreeConst x b)
      checkEqAlwaysFalse3 a' b'
  | _ => .unknown

theorem verdictExNotExWitness_sound (φ : Formula 0) :
    (verdictExNotExWitness φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    exact verdictOfFindNat_sound _ _ _ fun x hx => by
      obtain ⟨y1, hy1⟩ := existsNat_sound _ _ hx
      refine ⟨y1, fun ⟨y2, heq⟩ => ?_⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
      have hne := checkEqAlwaysFalse2_sound _ _ hy1 env
      have h1 : env 1 = (natToTerm y1 : Term 2).eval env := by rw [eval_natToTerm]; rfl
      rw [eval_substVar 1 _ env h1, eval_substVar 1 _ env h1,
          eval_substFreeConst x env rfl, eval_substFreeConst x env rfl] at hne
      exact hne heq
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    exact verdictOfFindNat_sound _ _ _ fun x hx => by
      obtain ⟨y1, hy1⟩ := existsNat_sound _ _ hx
      refine ⟨y1, fun ⟨y2, y3, heq⟩ => ?_⟩
      let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))
      have hne := checkEqAlwaysFalse3_sound _ _ hy1 env
      have h2 : env 2 = (natToTerm y1 : Term 3).eval env := by rw [eval_natToTerm]; rfl
      rw [eval_substVar 2 _ env h2, eval_substVar 2 _ env h2,
          eval_substFreeConst x env rfl, eval_substFreeConst x env rfl] at hne
      exact hne heq
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _)))) =>
    trivial

def exNotExWitnessDecider : Decider :=
  ⟨verdictExNotExWitness, verdictExNotExWitness_sound⟩

/-! ## Decider 9: `notExAndFirstUnsatDecider` (`¬∃y1. (a = b ∧ f2)` where `a[x:=c] ≠ b[x:=c]`) -/

private def isAlwaysNeq1 (t1 t2 : Term 1) : Bool :=
  if polyStrictNeq (by omega) t1 t2 then true
  else
    match verdictBivMod (.ex (.eq t1 t2)) with
    | .unsat => true
    | _ =>
      match verdictPolyPos (.ex (.eq t1 t2)) with
      | .unsat => true
      | _ => false

private theorem isAlwaysNeq1_sound (t1 t2 : Term 1) (h : isAlwaysNeq1 t1 t2 = true)
    (env : Fin 2 → Nat) : t1.eval env ≠ t2.eval env := by
  simp only [isAlwaysNeq1] at h
  split at h
  · rename_i hp; exact polyStrictNeq_sound (by omega) t1 t2 hp env
  · intro heq
    have hsat : Sat (.ex (.eq t1 t2)) (env 1) := by
      refine ⟨env 0, ?_⟩
      have henv : extendEnv (env 0) (fun _ => env 1) = env := by
        funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl
      rw [henv]; exact heq
    cases hm : verdictBivMod (.ex (.eq t1 t2)) with
    | unsat =>
      have hs := verdictBivMod_sound (.ex (.eq t1 t2)); rw [hm] at hs; exact hs (env 1) hsat
    | _ =>
      rw [hm] at h
      cases hp : verdictPolyPos (.ex (.eq t1 t2)) with
      | unsat =>
        have hs := verdictPolyPos_sound (.ex (.eq t1 t2)); rw [hp] at hs; exact hs (env 1) hsat
      | _ => rw [hp] at h; simp at h

private def verdictNotExAndFirstUnsat : Formula 0 → Verdict
  | .not (.ex (.and (.eq a b) _)) =>
    verdictOfFindNat 6 fun c => isAlwaysNeq1 (substFreeConst c a) (substFreeConst c b)
  | .not (.ex (.and _ (.eq a b))) =>
    verdictOfFindNat 6 fun c => isAlwaysNeq1 (substFreeConst c a) (substFreeConst c b)
  | _ => .unknown

theorem verdictNotExAndFirstUnsat_sound (φ : Formula 0) :
    (verdictNotExAndFirstUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.and (.eq a b) f2)) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      intro ⟨y1, h1, _⟩
      let env : Fin 2 → Nat := extendEnv y1 (fun _ => c)
      have hne := isAlwaysNeq1_sound _ _ hc env
      rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
      exact hne h1
  | .not (.ex (.and (.not f1) (.eq a b))) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      intro ⟨y1, _, h2⟩
      let env : Fin 2 → Nat := extendEnv y1 (fun _ => c)
      have hne := isAlwaysNeq1_sound _ _ hc env
      rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
      exact hne h2
  | .not (.ex (.and (.and f1 f1') (.eq a b))) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      intro ⟨y1, _, h2⟩
      let env : Fin 2 → Nat := extendEnv y1 (fun _ => c)
      have hne := isAlwaysNeq1_sound _ _ hc env
      rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
      exact hne h2
  | .not (.ex (.and (.ex f1) (.eq a b))) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      intro ⟨y1, _, h2⟩
      let env : Fin 2 → Nat := extendEnv y1 (fun _ => c)
      have hne := isAlwaysNeq1_sound _ _ hc env
      rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
      exact hne h2
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.ex _))
  | .not (.ex (.and (.not _) (.not _))) | .not (.ex (.and (.not _) (.and _ _))) | .not (.ex (.and (.not _) (.ex _)))
  | .not (.ex (.and (.and _ _) (.not _))) | .not (.ex (.and (.and _ _) (.and _ _))) | .not (.ex (.and (.and _ _) (.ex _)))
  | .not (.ex (.and (.ex _) (.not _))) | .not (.ex (.and (.ex _) (.and _ _))) | .not (.ex (.and (.ex _) (.ex _))) =>
    trivial

def notExAndFirstUnsatDecider : Decider :=
  ⟨verdictNotExAndFirstUnsat, verdictNotExAndFirstUnsat_sound⟩

/-! ## Decider 10: `forall1Ex2InstDecider` (`∀y1. ∃y2. ∃y3. a = b`) -/

private def verdictForall1Ex2Inst : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    -- In Term 3: var 0 = y3, var 1 = y2, var 2 = y1, var 3 = x.
    let cands : List (Term 3) :=
      [ .zero, .succ .zero, .succ (.succ .zero)
      , .succ (.var 3), .succ (.succ (.var 3)), .succ (.succ (.succ (.var 3))) ]
    let unsatCheck := cands.any fun rep =>
      checkEqAlwaysFalse3 (substVar 2 rep a) (substVar 2 rep b)
    if unsatCheck then .unsat
    else
      let a0 := substVar 2 .zero a
      let b0 := substVar 2 .zero b
      if (a0 == .zero && hasAddVar 3 b0) || (b0 == .zero && hasAddVar 3 a0) then .allLe 0
      else
        let a1 := substVar 2 (.succ .zero) a
        let b1 := substVar 2 (.succ .zero) b
        if (a1 == .succ .zero && leOneOfEqOne 3 b1) || (b1 == .succ .zero && leOneOfEqOne 3 a1) then .allLe 1
        else .unknown
  | _ => .unknown

theorem verdictForall1Ex2Inst_sound (φ : Formula 0) :
    (verdictForall1Ex2Inst φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    simp only [verdictForall1Ex2Inst]
    split
    · rename_i hunsat
      simp only [List.any_eq_true] at hunsat
      obtain ⟨rep, hmem, hrep⟩ := hunsat
      intro x hno
      let y1v := rep.eval (extendEnv 0 (extendEnv 0 (extendEnv 0 (fun _ => x))))
      have hrep_indep : ∀ y3' y2' y1', rep.eval (extendEnv y3' (extendEnv y2' (extendEnv y1' (fun _ => x)))) = y1v := by
        intro y3' y2' y1'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hex : ∃ y2 y3, Formula.eval (extendEnv y3 (extendEnv y2 (extendEnv y1v (fun _ => x)))) (.eq a b) :=
        Classical.byContradiction fun hne => hno ⟨y1v, hne⟩
      obtain ⟨y2, y3, hy⟩ := hex
      let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1v (fun _ => x)))
      have hne := checkEqAlwaysFalse3_sound _ _ hrep env
      have h2 : env 2 = rep.eval env := (hrep_indep y3 y2 y1v).symm
      rw [eval_substVar 2 rep env h2, eval_substVar 2 rep env h2] at hne
      exact hne hy
    · split
      · rename_i h0
        intro x hno
        have hex : ∃ y2 y3, Formula.eval (extendEnv y3 (extendEnv y2 (extendEnv 0 (fun _ => x)))) (.eq a b) :=
          Classical.byContradiction fun hne => hno ⟨0, hne⟩
        obtain ⟨y2, y3, hy⟩ := hex
        let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv 0 (fun _ => x)))
        have hsub : (substVar 2 .zero a).eval env = (substVar 2 .zero b).eval env := by
          rw [eval_substVar 2 .zero env rfl, eval_substVar 2 .zero env rfl]; exact hy
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
        · have hle := hasAddVar_le 3 _ hb0 env
          rw [ha0] at hsub; simp only [Term.eval, env, extendEnv] at hsub hle; omega
        · have hle := hasAddVar_le 3 _ ha0 env
          rw [hb0] at hsub; simp only [Term.eval, env, extendEnv] at hsub hle; omega
      · split
        · rename_i h1
          intro x hno
          have hex : ∃ y2 y3, Formula.eval (extendEnv y3 (extendEnv y2 (extendEnv 1 (fun _ => x)))) (.eq a b) :=
            Classical.byContradiction fun hne => hno ⟨1, hne⟩
          obtain ⟨y2, y3, hy⟩ := hex
          let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv 1 (fun _ => x)))
          have hsub : (substVar 2 (.succ .zero) a).eval env = (substVar 2 (.succ .zero) b).eval env := by
            rw [eval_substVar 2 (.succ .zero) env rfl, eval_substVar 2 (.succ .zero) env rfl]; exact hy
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
          · rw [ha1] at hsub; simp only [Term.eval] at hsub
            exact leOneOfEqOne_sound 3 _ hb1 env hsub.symm
          · rw [hb1] at hsub; simp only [Term.eval] at hsub
            exact leOneOfEqOne_sound 3 _ ha1 env hsub
        · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex (.not _))))) | .not (.ex (.not (.ex (.ex (.and _ _))))) | .not (.ex (.not (.ex (.ex (.ex _))))) =>
    trivial

def forall1Ex2InstDecider : Decider :=
  ⟨verdictForall1Ex2Inst, verdictForall1Ex2Inst_sound⟩

/-! ## Decider 11: `notExPolyIdentUnsatDecider` (polynomial identity / even RHS / linear summand UNSAT) -/

private def mentionsVar {d : Nat} (idx : Fin (d + 1)) : Term d → Bool
  | .zero => false
  | .var i => i == idx
  | .succ t => mentionsVar idx t
  | .add a b => mentionsVar idx a || mentionsVar idx b
  | .mul a b => mentionsVar idx a || mentionsVar idx b

private theorem eval_indep_of_not_mentions {d : Nat} (idx : Fin (d + 1)) (t : Term d)
    (h : mentionsVar idx t = false) (env1 env2 : Fin (d + 1) → Nat)
    (heq : ∀ i, i ≠ idx → env1 i = env2 i) :
    t.eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [mentionsVar, beq_eq_false_iff_ne] at h
    exact heq i h
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [mentionsVar, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [mentionsVar, Bool.or_eq_false_iff] at h
    simp [Term.eval, iha h.1, ihb h.2]

private theorem eval_mod2_eq {d : Nat} (t : Term d) (env1 env2 : Fin (d + 1) → Nat)
    (hmod : ∀ i, env1 i % 2 = env2 i % 2) : t.eval env1 % 2 = t.eval env2 % 2 := by
  induction t with
  | zero => rfl
  | var i => exact hmod i
  | succ t ih => simp only [Term.eval]; omega
  | add a b iha ihb => simp only [Term.eval]; omega
  | mul a b iha ihb =>
    simp only [Term.eval]
    rw [Nat.mul_mod, iha, ihb, ← Nat.mul_mod]

private def isAlwaysEven2 (t : Term 2) : Bool :=
  !mentionsVar 0 t &&
  let pts : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  pts.all fun (x, y1) => t.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) % 2 == 0

private theorem isAlwaysEven2_sound (t : Term 2) (h : isAlwaysEven2 t = true) (x y1 : Nat) :
    t.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) % 2 = 0 := by
  simp only [isAlwaysEven2, Bool.and_eq_true, Bool.not_eq_true', List.all_cons, List.all_nil,
             Bool.and_true, beq_iff_eq] at h
  have hmod : ∀ a b : Nat,
      t.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) % 2 =
      t.eval (extendEnv 0 (extendEnv b (fun _ => a))) % 2 →
      t.eval (extendEnv 0 (extendEnv b (fun _ => a))) % 2 = 0 →
      t.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) % 2 = 0 := fun _ _ h1 h2 => h1.trans h2
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy2 : y1 % 2 = 0 ∨ y1 % 2 = 1 := by omega
  rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
  · exact hmod 0 0 (eval_mod2_eq t _ _ fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => exact hy0 | 2 => exact hx0) h.2.1
  · exact hmod 0 1 (eval_mod2_eq t _ _ fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => exact hy1 | 2 => exact hx0) h.2.2.1
  · exact hmod 1 0 (eval_mod2_eq t _ _ fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => exact hy0 | 2 => exact hx1) h.2.2.2.1
  · exact hmod 1 1 (eval_mod2_eq t _ _ fun ⟨i, hi⟩ => by match i with | 0 => rfl | 1 => exact hy1 | 2 => exact hx1) h.2.2.2.2

/-- Extract an isolated additive occurrence of `var idx` from `t`: returns `some rest` such that
    `t.eval env = env idx + rest.eval env` and `mentionsVar idx rest = false`. -/
private def extractAddVar {d : Nat} (idx : Fin (d + 1)) : Term d → Option (Term d)
  | .var i => if i == idx then some .zero else none
  | .succ t => (extractAddVar idx t).map .succ
  | .add a b =>
    if !mentionsVar idx b then
      match extractAddVar idx a with
      | some ra => some (.add ra b)
      | none => none
    else if !mentionsVar idx a then
      match extractAddVar idx b with
      | some rb => some (.add a rb)
      | none => none
    else none
  | _ => none

private theorem extractAddVar_sound {d : Nat} (idx : Fin (d + 1)) (t rest : Term d)
    (h : extractAddVar idx t = some rest) (env : Fin (d + 1) → Nat) :
    t.eval env = env idx + rest.eval env ∧ mentionsVar idx rest = false := by
  induction t generalizing rest with
  | zero => simp [extractAddVar] at h
  | var i =>
    simp only [extractAddVar] at h
    split at h
    · rename_i hi; simp only [beq_iff_eq] at hi; subst hi
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp [Term.eval], rfl⟩
    · simp at h
  | succ t ih =>
    simp only [extractAddVar, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    have ⟨he, hm⟩ := ih r hr
    exact ⟨by simp only [Term.eval, he]; omega, hm⟩
  | add a b iha ihb =>
    simp only [extractAddVar] at h
    split at h
    · rename_i hnb
      simp only [Bool.not_eq_true'] at hnb
      cases ha : extractAddVar idx a with
      | none => rw [ha] at h; simp at h
      | some ra =>
        rw [ha] at h; simp only [Option.some.injEq] at h; subst h
        have ⟨he, hm⟩ := iha ra ha
        exact ⟨by simp only [Term.eval, he]; omega, by simp [mentionsVar, hm, hnb]⟩
    · split at h
      · rename_i hna
        simp only [Bool.not_eq_true'] at hna
        cases hb : extractAddVar idx b with
        | none => rw [hb] at h; simp at h
        | some rb =>
          rw [hb] at h; simp only [Option.some.injEq] at h; subst h
          have ⟨he, hm⟩ := ihb rb hb
          exact ⟨by simp only [Term.eval, he]; omega, by simp [mentionsVar, hm, hna]⟩
      · simp at h
  | mul _ _ => simp [extractAddVar] at h

private def tryPolyIdent1 (a b : Term 1) : Bool :=
  let cands : List (Term 1) :=
    [ .zero, .succ .zero, .succ (.succ .zero), .succ (.succ (.succ .zero))
    , .var 1, .succ (.var 1), .succ (.succ (.var 1))
    , .add (.var 1) (.var 1), .mul (.var 1) (.var 1), .mul (.var 1) (.succ (.var 1))
    , .add (.mul (.var 1) (.var 1)) (.add (.var 1) (.var 1)) ]
  cands.any fun rep => !mentionsVar 0 rep && polyIdentEq (by omega) (substVar 0 rep a) (substVar 0 rep b)

private theorem tryPolyIdent1_sound (a b : Term 1) (h : tryPolyIdent1 a b = true) (x : Nat) :
    ∃ y1, a.eval (extendEnv y1 (fun _ => x)) = b.eval (extendEnv y1 (fun _ => x)) := by
  simp only [tryPolyIdent1, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨rep, _, hnm, hid⟩ := h
  let y1 := rep.eval (extendEnv 0 (fun _ => x))
  refine ⟨y1, ?_⟩
  let env : Fin 2 → Nat := extendEnv y1 (fun _ => x)
  have hrep : env 0 = rep.eval env := by
    change rep.eval (extendEnv 0 (fun _ => x)) = rep.eval (extendEnv y1 (fun _ => x))
    exact eval_indep_of_not_mentions 0 rep hnm _ _ fun ⟨i, hi⟩ hne => by
      match i with | 0 => exact absurd rfl hne | 1 => rfl
  have heq := polyIdentEq_sound (by omega) _ _ hid env
  rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at heq
  exact heq

private def tryPolyIdent2 (a b : Term 2) : Bool :=
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero), .succ (.succ (.succ .zero))
    , .var 1, .var 2, .succ (.var 1), .succ (.var 2)
    , .succ (.succ (.var 1)), .succ (.succ (.var 2))
    , .add (.var 1) (.var 2), .mul (.var 1) (.var 1), .mul (.var 2) (.var 2), .mul (.var 1) (.var 2) ]
  cands.any fun rep => !mentionsVar 0 rep && polyIdentEq (by omega) (substVar 0 rep a) (substVar 0 rep b)

private theorem tryPolyIdent2_sound (a b : Term 2) (h : tryPolyIdent2 a b = true) (x y1 : Nat) :
    ∃ y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
          b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  simp only [tryPolyIdent2, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨rep, _, hnm, hid⟩ := h
  let y2 := rep.eval (extendEnv 0 (extendEnv y1 (fun _ => x)))
  refine ⟨y2, ?_⟩
  let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
  have hrep : env 0 = rep.eval env := by
    change rep.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) = rep.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))
    exact eval_indep_of_not_mentions 0 rep hnm _ _ fun ⟨i, hi⟩ hne => by
      match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
  have heq := polyIdentEq_sound (by omega) _ _ hid env
  rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at heq
  exact heq

private def tryLinearElim2 (a b : Term 2) : Bool :=
  -- For `∃y1. ∃y2. a = b` (in `not(ex(ex(eq)))`): pick `y2` from cands so `y1` is an isolated linear summand
  -- and `other ≥ rest`, OR vice versa (`y1` from cands, `y2` isolated linear summand)!
  let candsY2 : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero), .succ (.succ (.succ .zero))
    , .var 2, .succ (.var 2), .succ (.succ (.var 2)), .add (.var 2) (.var 2) ]
  let checkWith (idxFree idxLin : Fin 3) (cands : List (Term 2)) : Bool :=
    cands.any fun rep =>
      !mentionsVar idxFree rep && !mentionsVar idxLin rep &&
      let a' := substVar idxFree rep a
      let b' := substVar idxFree rep b
      let dir (u v : Term 2) : Bool :=
        if !mentionsVar idxLin v then
          match extractAddVar idxLin u with
          | some rest => polyGe (by omega) v rest
          | none => false
        else false
      dir a' b' || dir b' a'
  checkWith 0 1 candsY2 || checkWith 1 0 candsY2

private theorem tryLinearElim2_sound (a b : Term 2) (h : tryLinearElim2 a b = true) (x : Nat) :
    ∃ y1 y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
             b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  simp only [tryLinearElim2, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨rep, _, ⟨hnm0, hnm1⟩, hdir⟩ | ⟨rep, _, ⟨hnm1, hnm0⟩, hdir⟩
  · let y2v := rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x)))
    let a' := substVar 0 rep a
    let b' := substVar 0 rep b
    rcases hdir with h1 | h2
    · split at h1
      · rename_i hnb
        cases hex : extractAddVar 1 a' with
        | none => rw [hex] at h1; simp at h1
        | some rest =>
          rw [hex] at h1
          let env0 : Fin 3 → Nat := extendEnv y2v (extendEnv 0 (fun _ => x))
          let y1v := b'.eval env0 - rest.eval env0
          refine ⟨y1v, y2v, ?_⟩
          let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
          have hrep : env 0 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (fun _ => x))) (extendEnv 0 (extendEnv y1v (fun _ => x))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y1v (fun _ => x))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl)
            exact hstep1.trans hstep2
          have ⟨ha_eq, hmr⟩ := extractAddVar_sound 1 a' rest hex env
          have hge := polyGe_sound (by omega) b' rest h1 env0
          have hb_eq : b'.eval env = b'.eval env0 :=
            eval_indep_of_not_mentions 1 b' hnb env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 1 rest hmr env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [ha_eq, hb_eq, hr_eq]; change y1v + rest.eval env0 = b'.eval env0; omega
          rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at heq'
          exact heq'
      · simp at h1
    · split at h2
      · rename_i hna
        cases hex : extractAddVar 1 b' with
        | none => rw [hex] at h2; simp at h2
        | some rest =>
          rw [hex] at h2
          let env0 : Fin 3 → Nat := extendEnv y2v (extendEnv 0 (fun _ => x))
          let y1v := a'.eval env0 - rest.eval env0
          refine ⟨y1v, y2v, ?_⟩
          let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
          have hrep : env 0 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (fun _ => x))) (extendEnv 0 (extendEnv y1v (fun _ => x))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y1v (fun _ => x))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl)
            exact hstep1.trans hstep2
          have ⟨hb_eq, hmr⟩ := extractAddVar_sound 1 b' rest hex env
          have hge := polyGe_sound (by omega) a' rest h2 env0
          have ha_eq : a'.eval env = a'.eval env0 :=
            eval_indep_of_not_mentions 1 a' hna env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 1 rest hmr env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [hb_eq, ha_eq, hr_eq]; change a'.eval env0 = y1v + rest.eval env0; omega
          rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at heq'
          exact heq'
      · simp at h2
  · let y1v := rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x)))
    let a' := substVar 1 rep a
    let b' := substVar 1 rep b
    rcases hdir with h1 | h2
    · split at h1
      · rename_i hnb
        cases hex : extractAddVar 0 a' with
        | none => rw [hex] at h1; simp at h1
        | some rest =>
          rw [hex] at h1
          let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv y1v (fun _ => x))
          let y2v := b'.eval env0 - rest.eval env0
          refine ⟨y1v, y2v, ?_⟩
          let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
          have hrep : env 1 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (fun _ => x))) (extendEnv 0 (extendEnv y1v (fun _ => x))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y1v (fun _ => x))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl)
            exact hstep1.trans hstep2
          have ⟨ha_eq, hmr⟩ := extractAddVar_sound 0 a' rest hex env
          have hge := polyGe_sound (by omega) b' rest h1 env0
          have hb_eq : b'.eval env = b'.eval env0 :=
            eval_indep_of_not_mentions 0 b' hnb env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 0 rest hmr env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [ha_eq, hb_eq, hr_eq]; change y2v + rest.eval env0 = b'.eval env0; omega
          rw [eval_substVar 1 rep env hrep, eval_substVar 1 rep env hrep] at heq'
          exact heq'
      · simp at h1
    · split at h2
      · rename_i hna
        cases hex : extractAddVar 0 b' with
        | none => rw [hex] at h2; simp at h2
        | some rest =>
          rw [hex] at h2
          let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv y1v (fun _ => x))
          let y2v := a'.eval env0 - rest.eval env0
          refine ⟨y1v, y2v, ?_⟩
          let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
          have hrep : env 1 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (fun _ => x))) (extendEnv 0 (extendEnv y1v (fun _ => x))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y1v (fun _ => x))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl)
            exact hstep1.trans hstep2
          have ⟨hb_eq, hmr⟩ := extractAddVar_sound 0 b' rest hex env
          have hge := polyGe_sound (by omega) a' rest h2 env0
          have ha_eq : a'.eval env = a'.eval env0 :=
            eval_indep_of_not_mentions 0 a' hna env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 0 rest hmr env env0 fun ⟨i, hi⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [hb_eq, ha_eq, hr_eq]; change a'.eval env0 = y2v + rest.eval env0; omega
          rw [eval_substVar 1 rep env hrep, eval_substVar 1 rep env hrep] at heq'
          exact heq'
      · simp at h2

private def tryLinearElim3 (a b : Term 3) : Bool :=
  -- For `∃y1. ¬∃y2. ∃y3. a = b`: pick `y3` from cands (in x, y1) so `y2` is isolated linear summand & `other ≥ rest`,
  -- OR pick `y2` from cands so `y3` is isolated linear summand & `other ≥ rest`!
  let cands : List (Term 3) :=
    [ .zero, .succ .zero, .succ (.succ .zero), .succ (.succ (.succ .zero))
    , .var 2, .var 3, .succ (.var 2), .succ (.var 3)
    , .add (.var 2) (.var 3), .succ (.add (.var 2) (.var 3)) ]
  let checkWith (idxFree idxLin : Fin 4) : Bool :=
    cands.any fun rep =>
      !mentionsVar idxFree rep && !mentionsVar idxLin rep &&
      let a' := substVar idxFree rep a
      let b' := substVar idxFree rep b
      let dir (u v : Term 3) : Bool :=
        if !mentionsVar idxLin v then
          match extractAddVar idxLin u with
          | some rest => polyGe (by omega) v rest
          | none => false
        else false
      dir a' b' || dir b' a'
  checkWith 0 1 || checkWith 1 0

private theorem tryLinearElim3_sound (a b : Term 3) (h : tryLinearElim3 a b = true) (x y1 : Nat) :
    ∃ y2 y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
             b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  simp only [tryLinearElim3, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨rep, _, ⟨hnm0, hnm1⟩, hdir⟩ | ⟨rep, _, ⟨hnm1, hnm0⟩, hdir⟩
  · let y3v := rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
    let a' := substVar 0 rep a
    let b' := substVar 0 rep b
    rcases hdir with h1 | h2
    · split at h1
      · rename_i hnb
        cases hex : extractAddVar 1 a' with
        | none => rw [hex] at h1; simp at h1
        | some rest =>
          rw [hex] at h1
          let env0 : Fin 4 → Nat := extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x)))
          let y2v := b'.eval env0 - rest.eval env0
          refine ⟨y2v, y3v, ?_⟩
          let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
          have hrep : env 0 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl)
            exact hstep1.trans hstep2
          have ⟨ha_eq, hmr⟩ := extractAddVar_sound 1 a' rest hex env
          have hge := polyGe_sound (by omega) b' rest h1 env0
          have hb_eq : b'.eval env = b'.eval env0 :=
            eval_indep_of_not_mentions 1 b' hnb env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 1 rest hmr env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [ha_eq, hb_eq, hr_eq]; change y2v + rest.eval env0 = b'.eval env0; omega
          rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at heq'
          exact heq'
      · simp at h1
    · split at h2
      · rename_i hna
        cases hex : extractAddVar 1 b' with
        | none => rw [hex] at h2; simp at h2
        | some rest =>
          rw [hex] at h2
          let env0 : Fin 4 → Nat := extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x)))
          let y2v := a'.eval env0 - rest.eval env0
          refine ⟨y2v, y3v, ?_⟩
          let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
          have hrep : env 0 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl)
            exact hstep1.trans hstep2
          have ⟨hb_eq, hmr⟩ := extractAddVar_sound 1 b' rest hex env
          have hge := polyGe_sound (by omega) a' rest h2 env0
          have ha_eq : a'.eval env = a'.eval env0 :=
            eval_indep_of_not_mentions 1 a' hna env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 1 rest hmr env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [hb_eq, ha_eq, hr_eq]; change a'.eval env0 = y2v + rest.eval env0; omega
          rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at heq'
          exact heq'
      · simp at h2
  · let y2v := rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x))))
    let a' := substVar 1 rep a
    let b' := substVar 1 rep b
    rcases hdir with h1 | h2
    · split at h1
      · rename_i hnb
        cases hex : extractAddVar 0 a' with
        | none => rw [hex] at h1; simp at h1
        | some rest =>
          rw [hex] at h1
          let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))
          let y3v := b'.eval env0 - rest.eval env0
          refine ⟨y2v, y3v, ?_⟩
          let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
          have hrep : env 1 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl)
            exact hstep1.trans hstep2
          have ⟨ha_eq, hmr⟩ := extractAddVar_sound 0 a' rest hex env
          have hge := polyGe_sound (by omega) b' rest h1 env0
          have hb_eq : b'.eval env = b'.eval env0 :=
            eval_indep_of_not_mentions 0 b' hnb env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 0 rest hmr env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [ha_eq, hb_eq, hr_eq]; change y3v + rest.eval env0 = b'.eval env0; omega
          rw [eval_substVar 1 rep env hrep, eval_substVar 1 rep env hrep] at heq'
          exact heq'
      · simp at h1
    · split at h2
      · rename_i hna
        cases hex : extractAddVar 0 b' with
        | none => rw [hex] at h2; simp at h2
        | some rest =>
          rw [hex] at h2
          let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))
          let y3v := a'.eval env0 - rest.eval env0
          refine ⟨y2v, y3v, ?_⟩
          let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
          have hrep : env 1 = rep.eval env := by
            change rep.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) = rep.eval env
            have hstep1 := eval_indep_of_not_mentions 1 rep hnm1 (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl)
            have hstep2 := eval_indep_of_not_mentions 0 rep hnm0 (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) env (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl)
            exact hstep1.trans hstep2
          have ⟨hb_eq, hmr⟩ := extractAddVar_sound 0 b' rest hex env
          have hge := polyGe_sound (by omega) a' rest h2 env0
          have ha_eq : a'.eval env = a'.eval env0 :=
            eval_indep_of_not_mentions 0 a' hna env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl
          have hr_eq : rest.eval env = rest.eval env0 :=
            eval_indep_of_not_mentions 0 rest hmr env env0 fun ⟨i, _⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl
          have heq' : a'.eval env = b'.eval env := by
            rw [hb_eq, ha_eq, hr_eq]; change a'.eval env0 = y3v + rest.eval env0; omega
          rw [eval_substVar 1 rep env hrep, eval_substVar 1 rep env hrep] at heq'
          exact heq'
      · simp at h2

private def verdictNotExPolyIdentUnsat : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    if tryPolyIdent1 a b then .unsat else .unknown
  | .ex (.not (.ex (.eq a b))) =>
    if tryPolyIdent2 a b then .unsat
    else if (a == .add (.var 0) (.var 0) && isAlwaysEven2 b) ||
            (b == .add (.var 0) (.var 0) && isAlwaysEven2 a) then .unsat
    else .unknown
  | .not (.ex (.ex (.eq a b))) =>
    if tryLinearElim2 a b then .unsat else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if tryLinearElim3 a b then .unsat else .unknown
  | _ => .unknown

theorem verdictNotExPolyIdentUnsat_sound (φ : Formula 0) :
    (verdictNotExPolyIdentUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) =>
    simp only [verdictNotExPolyIdentUnsat]
    split
    · rename_i h; intro x hno; exact hno (tryPolyIdent1_sound a b h x)
    · trivial
  | .ex (.not (.ex (.eq a b))) =>
    simp only [verdictNotExPolyIdentUnsat]
    split
    · rename_i h; intro x ⟨y1, hno⟩; exact hno (tryPolyIdent2_sound a b h x y1)
    · split
      · rename_i h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        intro x ⟨y1, hno⟩
        rcases h with ⟨rfl, hev⟩ | ⟨rfl, hev⟩
        · have hnm : mentionsVar 0 b = false := by
            simp only [isAlwaysEven2, Bool.and_eq_true, Bool.not_eq_true'] at hev; exact hev.1
          have h2 := isAlwaysEven2_sound b hev x y1
          let y2v := b.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) / 2
          refine hno ⟨y2v, ?_⟩
          have hb_eq : b.eval (extendEnv y2v (extendEnv y1 (fun _ => x))) =
                       b.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) :=
            eval_indep_of_not_mentions 0 b hnm _ _ fun ⟨i, _⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
          simp only [Formula.eval, Term.eval, extendEnv]
          rw [hb_eq]; omega
        · have hnm : mentionsVar 0 a = false := by
            simp only [isAlwaysEven2, Bool.and_eq_true, Bool.not_eq_true'] at hev; exact hev.1
          have h2 := isAlwaysEven2_sound a hev x y1
          let y2v := a.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) / 2
          refine hno ⟨y2v, ?_⟩
          have ha_eq : a.eval (extendEnv y2v (extendEnv y1 (fun _ => x))) =
                       a.eval (extendEnv 0 (extendEnv y1 (fun _ => x))) :=
            eval_indep_of_not_mentions 0 a hnm _ _ fun ⟨i, _⟩ hne => by
              match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl
          simp only [Formula.eval, Term.eval, extendEnv]
          rw [ha_eq]; omega
      · trivial
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExPolyIdentUnsat]
    split
    · rename_i h; intro x hno; exact hno (tryLinearElim2_sound a b h x)
    · trivial
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    simp only [verdictNotExPolyIdentUnsat]
    split
    · rename_i h; intro x ⟨y1, hno⟩; exact hno (tryLinearElim3_sound a b h x y1)
    · trivial
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _)))) =>
    trivial

def notExPolyIdentUnsatDecider : Decider :=
  ⟨verdictNotExPolyIdentUnsat, verdictNotExPolyIdentUnsat_sound⟩

/-! ## Decider 12: `bivModExtDecider` (`mod 5, 7, 8, 9, 11, 13, 16` on `ex(eq)`) -/

private theorem eval_mod_eq {d : Nat} (m : Nat) (t : Term d) (env1 env2 : Fin (d + 1) → Nat)
    (hmod : ∀ i, env1 i % m = env2 i % m) : t.eval env1 % m = t.eval env2 % m := by
  induction t with
  | zero => rfl
  | var i => exact hmod i
  | succ t ih => simp only [Term.eval]; rw [Nat.add_mod, ih, ← Nat.add_mod]
  | add a b iha ihb => simp only [Term.eval]; rw [Nat.add_mod, iha, ihb, ← Nat.add_mod]
  | mul a b iha ihb => simp only [Term.eval]; rw [Nat.mul_mod, iha, ihb, ← Nat.mul_mod]

private def hasSolMod1 (m : Nat) (a b : Term 1) : Bool :=
  existsNat m fun x => existsNat m fun y =>
    a.eval (extendEnv y (fun _ => x)) % m == b.eval (extendEnv y (fun _ => x)) % m

private theorem existsNat_false_forall (n : Nat) (p : Nat → Bool) (h : existsNat n p = false)
    (k : Nat) (hk : k < n) : p k = false := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [existsNat, Bool.or_eq_false_iff] at h
    rcases (by omega : k = m ∨ k < m) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem hasSolMod1_false_sound (m : Nat) (hm : 0 < m) (a b : Term 1)
    (h : hasSolMod1 m a b = false) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  intro heq
  have hx := Nat.mod_lt x hm
  have hy := Nat.mod_lt y hm
  have h1 := existsNat_false_forall m _ h (x % m) hx
  have h2 := existsNat_false_forall m _ h1 (y % m) hy
  simp only [beq_eq_false_iff_ne] at h2
  have ha := eval_mod_eq m a (extendEnv y (fun _ => x)) (extendEnv (y % m) (fun _ => x % m))
    fun ⟨i, _⟩ => by match i with | 0 => simp [extendEnv] | 1 => simp [extendEnv]
  have hb := eval_mod_eq m b (extendEnv y (fun _ => x)) (extendEnv (y % m) (fun _ => x % m))
    fun ⟨i, _⟩ => by match i with | 0 => simp [extendEnv] | 1 => simp [extendEnv]
  have hmod : a.eval (extendEnv y (fun _ => x)) % m = b.eval (extendEnv y (fun _ => x)) % m :=
    congrArg (· % m) heq
  rw [ha, hb] at hmod
  exact h2 hmod

private def verdictBivModExt : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if !hasSolMod1 5 a b || !hasSolMod1 8 a b || !hasSolMod1 9 a b ||
       !hasSolMod1 7 a b || !hasSolMod1 11 a b || !hasSolMod1 13 a b || !hasSolMod1 16 a b then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictBivModExt_sound (φ : Formula 0) :
    (verdictBivModExt φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictBivModExt]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
      intro x ⟨y, heq⟩
      rcases h with (((((h5 | h8) | h9) | h7) | h11) | h13) | h16
      · exact hasSolMod1_false_sound 5 (by omega) a b h5 x y heq
      · exact hasSolMod1_false_sound 8 (by omega) a b h8 x y heq
      · exact hasSolMod1_false_sound 9 (by omega) a b h9 x y heq
      · exact hasSolMod1_false_sound 7 (by omega) a b h7 x y heq
      · exact hasSolMod1_false_sound 11 (by omega) a b h11 x y heq
      · exact hasSolMod1_false_sound 13 (by omega) a b h13 x y heq
      · exact hasSolMod1_false_sound 16 (by omega) a b h16 x y heq
    · trivial
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) => trivial

def bivModExtDecider : Decider :=
  ⟨verdictBivModExt, verdictBivModExt_sound⟩

/-! ## Decider 13: `forall1Ex1GenInstDecider` (`∀y1. ∃y2. f` for general `f : Formula 2`) -/

private def substY1Term2 (c1 : Nat) : Term 2 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => natToTerm c1
  | .var ⟨2, _⟩ => .var 1
  | .succ t => .succ (substY1Term2 c1 t)
  | .add a b => .add (substY1Term2 c1 a) (substY1Term2 c1 b)
  | .mul a b => .mul (substY1Term2 c1 a) (substY1Term2 c1 b)

private theorem eval_substY1Term2 (c1 x y2 : Nat) (t : Term 2) :
    (substY1Term2 c1 t).eval (extendEnv y2 (fun _ => x)) =
    t.eval (extendEnv y2 (extendEnv c1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => simp [substY1Term2, Term.eval, extendEnv, eval_natToTerm]
    | 2 => rfl
  | succ _ ih => simp [substY1Term2, Term.eval, ih]
  | add _ _ iha ihb => simp [substY1Term2, Term.eval, iha, ihb]
  | mul _ _ iha ihb => simp [substY1Term2, Term.eval, iha, ihb]

private def substY1Form2 (c1 : Nat) : Formula 2 → Option (Formula 1)
  | .eq a b => some (.eq (substY1Term2 c1 a) (substY1Term2 c1 b))
  | .not f => (substY1Form2 c1 f).map .not
  | .and f1 f2 =>
    match substY1Form2 c1 f1, substY1Form2 c1 f2 with
    | some g1, some g2 => some (.and g1 g2)
    | _, _ => none
  | .ex _ => none

private theorem eval_substY1Form2 (c1 x y2 : Nat) :
    ∀ (f : Formula 2) (g : Formula 1), substY1Form2 c1 f = some g →
    (g.eval (extendEnv y2 (fun _ => x)) ↔ f.eval (extendEnv y2 (extendEnv c1 (fun _ => x))))
  | .eq a b, g, h => by
    simp only [substY1Form2, Option.some.injEq] at h; subst h
    simp only [Formula.eval, eval_substY1Term2]
  | .not f, g, h => by
    simp only [substY1Form2, Option.map_eq_some_iff] at h
    obtain ⟨g', hg', rfl⟩ := h
    simp only [Formula.eval, eval_substY1Form2 c1 x y2 f g' hg']
  | .and f1 f2, g, h => by
    simp only [substY1Form2] at h
    cases h1 : substY1Form2 c1 f1 with
    | none => rw [h1] at h; simp at h
    | some g1 =>
      cases h2 : substY1Form2 c1 f2 with
      | none => rw [h1, h2] at h; simp at h
      | some g2 =>
        rw [h1, h2] at h; simp only [Option.some.injEq] at h; subst h
        simp only [Formula.eval, eval_substY1Form2 c1 x y2 f1 g1 h1, eval_substY1Form2 c1 x y2 f2 g2 h2]
  | .ex _, _, h => by simp [substY1Form2] at h

private def subRefuters14Ext (k : Nat) : List Decider :=
  [ polyPosDecider, conjDecider k, conjSubstDecider, conjCancelSubstDecider
  , bivModDecider, bivModExtDecider, diophDecider k, exBivBoundDecider k, unitSuccDecider, bivDivRefuteDecider ]

private def verdictForall1Ex1GenInst (k : Nat) : Formula 0 → Verdict
  | .not (.ex (.not (.ex f))) =>
    let rec go : List Nat → Verdict
      | [] => .unknown
      | c1 :: rest =>
        match substY1Form2 c1 f with
        | none => .unknown
        | some g =>
          match runPipeline (subRefuters14Ext k) .both k (.ex g) with
          | .unsat => .unsat
          | .allLe bnd => .allLe bnd
          | _ => go rest
    go [0, 1, 2, 3, 4]
  | _ => .unknown

theorem verdictForall1Ex1GenInst_sound (k : Nat) (φ : Formula 0) :
    (verdictForall1Ex1GenInst k φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex f))) =>
    simp only [verdictForall1Ex1GenInst]
    suffices ∀ cs : List Nat,
        (verdictForall1Ex1GenInst.go k f cs).Holds (.not (.ex (.not (.ex f)))) from this _
    intro cs
    induction cs with
    | nil => trivial
    | cons c1 rest ih =>
      simp only [verdictForall1Ex1GenInst.go]
      cases hsub : substY1Form2 c1 f with
      | none => trivial
      | some g =>
        simp only []
        have hv := runPipeline_sound (subRefuters14Ext k) .both k (.ex g)
        have himp : ∀ x, Sat (.not (.ex (.not (.ex f)))) x → Sat (.ex g) x := by
          intro x hno
          have hex : ∃ y2, f.eval (extendEnv y2 (extendEnv c1 (fun _ => x))) :=
            Classical.byContradiction fun hne => hno ⟨c1, hne⟩
          obtain ⟨y2, hy2⟩ := hex
          exact ⟨y2, (eval_substY1Form2 c1 x y2 f g hsub).mpr hy2⟩
        cases hrun : runPipeline (subRefuters14Ext k) .both k (.ex g) with
        | unsat => simp only; rw [hrun] at hv; exact fun x hx => hv x (himp x hx)
        | allLe bnd => simp only; rw [hrun] at hv; exact fun x hx => hv x (himp x hx)
        | unknown => simp only; exact ih
        | constSat => simp only; exact ih
        | witness _ => simp only; exact ih
        | notUnique _ => simp only; exact ih
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _))) =>
    trivial

def forall1Ex1GenInstDecider (k : Nat) : Decider :=
  ⟨verdictForall1Ex1GenInst k, verdictForall1Ex1GenInst_sound k⟩

/-! ## Decider 14: `topAndSubRefuteDecider` (`f1 ∧ f2` where `f1` or `f2` is UNSAT or bounded) -/

private def topAndRefuters (k : Nat) : List Decider :=
  [ polyPosDecider, bivModDecider, bivModExtDecider, diophDecider k, exBivBoundDecider k
  , unitSuccDecider, notExPolyIdentUnsatDecider, bivDivRefuteDecider, polyQFDecider ]

private def verdictTopAndSubRefute (k : Nat) : Formula 0 → Verdict
  | .and f1 f2 =>
    match runPipeline (topAndRefuters k) .both k f1 with
    | .unsat => .unsat
    | .allLe bnd => .allLe bnd
    | _ =>
      match runPipeline (topAndRefuters k) .both k f2 with
      | .unsat => .unsat
      | .allLe bnd => .allLe bnd
      | _ => .unknown
  | _ => .unknown

theorem verdictTopAndSubRefute_sound (k : Nat) (φ : Formula 0) :
    (verdictTopAndSubRefute k φ).Holds φ := by
  match φ with
  | .and f1 f2 =>
    simp only [verdictTopAndSubRefute]
    have hv1 := runPipeline_sound (topAndRefuters k) .both k f1
    have hv2 := runPipeline_sound (topAndRefuters k) .both k f2
    cases h1 : runPipeline (topAndRefuters k) .both k f1 with
    | unsat => rw [h1] at hv1; exact fun x ⟨hx1, _⟩ => hv1 x hx1
    | allLe bnd => rw [h1] at hv1; exact fun x ⟨hx1, _⟩ => hv1 x hx1
    | _ =>
      cases h2 : runPipeline (topAndRefuters k) .both k f2 with
      | unsat => rw [h2] at hv2; exact fun x ⟨_, hx2⟩ => hv2 x hx2
      | allLe bnd => rw [h2] at hv2; exact fun x ⟨_, hx2⟩ => hv2 x hx2
      | _ => trivial
  | .eq _ _ | .not _ | .ex _ => trivial

def topAndSubRefuteDecider (k : Nat) : Decider :=
  ⟨verdictTopAndSubRefute k, verdictTopAndSubRefute_sound k⟩

/-! ## Decider 15: `exAndFlattenDecider` (`∃y1. (a1 = b1 ∧ ∃y2. a2 = b2)` and symmetric) -/

private def liftTerm1to2 : Term 1 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 1
  | .var ⟨1, _⟩ => .var 2
  | .succ t => .succ (liftTerm1to2 t)
  | .add a b => .add (liftTerm1to2 a) (liftTerm1to2 b)
  | .mul a b => .mul (liftTerm1to2 a) (liftTerm1to2 b)

private theorem eval_liftTerm1to2 (x y1 y2 : Nat) (t : Term 1) :
    (liftTerm1to2 t).eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv y1 (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl
  | succ _ ih => simp [liftTerm1to2, Term.eval, ih]
  | add _ _ iha ihb => simp [liftTerm1to2, Term.eval, iha, ihb]
  | mul _ _ iha ihb => simp [liftTerm1to2, Term.eval, iha, ihb]

private def verdictExAndFlatten : Formula 0 → Verdict
  | .ex (.and (.eq a1 b1) (.ex (.eq a2 b2))) =>
    let f := Formula.ex (.ex (.and (.eq (liftTerm1to2 a1) (liftTerm1to2 b1)) (.eq a2 b2)))
    match verdictExExAndSubst f with
    | .unsat => .unsat
    | _ => verdictFastExWitness f
  | .ex (.and (.ex (.eq a2 b2)) (.eq a1 b1)) =>
    let f := Formula.ex (.ex (.and (.eq (liftTerm1to2 a1) (liftTerm1to2 b1)) (.eq a2 b2)))
    match verdictExExAndSubst f with
    | .unsat => .unsat
    | _ => verdictFastExWitness f
  | _ => .unknown

theorem verdictExAndFlatten_sound (φ : Formula 0) :
    (verdictExAndFlatten φ).Holds φ := by
  have helper : ∀ (a1 b1 : Term 1) (a2 b2 : Term 2) (φ' : Formula 0),
      (∀ x, Sat φ' x ↔ Sat (.ex (.ex (.and (.eq (liftTerm1to2 a1) (liftTerm1to2 b1)) (.eq a2 b2)))) x) →
      (match verdictExExAndSubst (.ex (.ex (.and (.eq (liftTerm1to2 a1) (liftTerm1to2 b1)) (.eq a2 b2)))) with
       | .unsat => Verdict.unsat
       | _ => verdictFastExWitness (.ex (.ex (.and (.eq (liftTerm1to2 a1) (liftTerm1to2 b1)) (.eq a2 b2))))).Holds φ' := by
    intro a1 b1 a2 b2 φ' hiff
    let f := Formula.ex (.ex (.and (.eq (liftTerm1to2 a1) (liftTerm1to2 b1)) (.eq a2 b2)))
    have h1 := verdictExExAndSubst_sound f
    have h2 := verdictFastExWitness_sound f
    cases hv1 : verdictExExAndSubst f with
    | unsat => rw [hv1] at h1; exact fun x hx => h1 x ((hiff x).mp hx)
    | _ =>
      cases hv2 : verdictFastExWitness f with
      | witness c => rw [hv2] at h2; exact (hiff c).mpr h2
      | unsat => rw [hv2] at h2; exact fun x hx => h2 x ((hiff x).mp hx)
      | allLe bnd => rw [hv2] at h2; exact fun x hx => h2 x ((hiff x).mp hx)
      | constSat => rw [hv2] at h2; exact fun x => (hiff x).trans ((h2 x).trans (hiff 0).symm)
      | notUnique opt =>
        rw [hv2] at h2
        refine ⟨fun ⟨m, hm⟩ => h2.1 ⟨m, (hiff m).mp hm.1, fun n hn => hm.2 n ((hiff n).mpr hn)⟩,
                fun w hw => (hiff w).mpr (h2.2 w hw)⟩
      | unknown => trivial
  match φ with
  | .ex (.and (.eq a1 b1) (.ex (.eq a2 b2))) =>
    exact helper a1 b1 a2 b2 (.ex (.and (.eq a1 b1) (.ex (.eq a2 b2)))) fun x => by
      constructor
      · rintro ⟨y1, h1, y2, h2⟩
        exact ⟨y1, y2, by simp only [Formula.eval, eval_liftTerm1to2]; exact h1, h2⟩
      · rintro ⟨y1, y2, h1, h2⟩
        simp only [Formula.eval, eval_liftTerm1to2] at h1
        exact ⟨y1, h1, y2, h2⟩
  | .ex (.and (.ex (.eq a2 b2)) (.eq a1 b1)) =>
    exact helper a1 b1 a2 b2 (.ex (.and (.ex (.eq a2 b2)) (.eq a1 b1))) fun x => by
      constructor
      · rintro ⟨y1, ⟨y2, h2⟩, h1⟩
        exact ⟨y1, y2, by simp only [Formula.eval, eval_liftTerm1to2]; exact h1, h2⟩
      · rintro ⟨y1, y2, h1, h2⟩
        simp only [Formula.eval, eval_liftTerm1to2] at h1
        exact ⟨y1, ⟨y2, h2⟩, h1⟩
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _)
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.not _)) | .ex (.and (.eq _ _) (.and _ _))
  | .ex (.and (.eq _ _) (.ex (.not _))) | .ex (.and (.eq _ _) (.ex (.and _ _))) | .ex (.and (.eq _ _) (.ex (.ex _)))
  | .ex (.and (.not _) _) | .ex (.and (.and _ _) _)
  | .ex (.and (.ex (.not _)) _) | .ex (.and (.ex (.and _ _)) _) | .ex (.and (.ex (.ex _)) _)
  | .ex (.and (.ex (.eq _ _)) (.not _)) | .ex (.and (.ex (.eq _ _)) (.and _ _)) | .ex (.and (.ex (.eq _ _)) (.ex _)) =>
    trivial

def exAndFlattenDecider : Decider :=
  ⟨verdictExAndFlatten, verdictExAndFlatten_sound⟩

/-! ## Decider 16: `notExExAndWitnessDecider` (`¬∃y1.∃y2. (e1 ∧ e2)` witness search) -/

private def verdictNotExExAndWitness : Formula 0 → Verdict
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) =>
    verdictOfFindNat 6 fun c =>
      let a1' := substFreeConst c a1; let b1' := substFreeConst c b1
      let a2' := substFreeConst c a2; let b2' := substFreeConst c b2
      checkEqAlwaysFalse2 a1' b1' || checkEqAlwaysFalse2 a2' b2' ||
      (verdictExExAndSubst (.ex (.ex (.and (.eq a1' b1') (.eq a2' b2')))) == .unsat)
  | .not (.ex (.ex (.and (.not _) (.eq a2 b2)))) =>
    verdictOfFindNat 6 fun c => checkEqAlwaysFalse2 (substFreeConst c a2) (substFreeConst c b2)
  | .not (.ex (.ex (.and (.eq a1 b1) (.not _)))) =>
    verdictOfFindNat 6 fun c => checkEqAlwaysFalse2 (substFreeConst c a1) (substFreeConst c b1)
  | _ => .unknown

theorem verdictNotExExAndWitness_sound (φ : Formula 0) :
    (verdictNotExExAndWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      intro ⟨y1, y2, h1, h2⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
      rcases hc with (hc1 | hc2) | hsub
      · have hne := checkEqAlwaysFalse2_sound _ _ hc1 env
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne; exact hne h1
      · have hne := checkEqAlwaysFalse2_sound _ _ hc2 env
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne; exact hne h2
      · have hs := verdictExExAndSubst_sound (.ex (.ex (.and (.eq (substFreeConst c a1) (substFreeConst c b1))
                                                             (.eq (substFreeConst c a2) (substFreeConst c b2)))))
        rw [hsub] at hs
        refine hs c ⟨y1, y2, ?_, ?_⟩
        · simp only [Formula.eval]; rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl]; exact h1
        · simp only [Formula.eval]; rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl]; exact h2
  | .not (.ex (.ex (.and (.not f1) (.eq a2 b2)))) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      intro ⟨y1, y2, _, h2⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
      have hne := checkEqAlwaysFalse2_sound _ _ hc env
      rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne; exact hne h2
  | .not (.ex (.ex (.and (.eq a1 b1) (.not f2)))) =>
    exact verdictOfFindNat_sound _ _ _ fun c hc => by
      intro ⟨y1, y2, h1, _⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
      have hne := checkEqAlwaysFalse2_sound _ _ hc env
      rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne; exact hne h1
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.and (.not _) (.not _)))) | .not (.ex (.ex (.and (.not _) (.and _ _)))) | .not (.ex (.ex (.and (.not _) (.ex _))))
  | .not (.ex (.ex (.and (.eq _ _) (.and _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.ex _))))
  | .not (.ex (.ex (.and (.and _ _) _))) | .not (.ex (.ex (.and (.ex _) _))) =>
    trivial

def notExExAndWitnessDecider : Decider :=
  ⟨verdictNotExExAndWitness, verdictNotExExAndWitness_sound⟩

/-! ## Decider 17: `notExAndNotNotOvershootDecider` (`∀y1. e1 ∨ e2` and `∃y1. ∀y2. e1 ∨ e2`) -/

private def verdictNotExAndNotNotOvershoot : Formula 0 → Verdict
  | .not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))) =>
    -- In Term 1: var 0 = y1, var 1 = x. Try rep = x^2 + 2x + 3 (doesn't mention var 0).
    let rep : Term 1 := .succ (.succ (.succ (.add (.mul (.var 1) (.var 1)) (.add (.var 1) (.var 1)))))
    if polyStrictNeq (by omega) (substVar 0 rep a1) (substVar 0 rep b1) &&
       polyStrictNeq (by omega) (substVar 0 rep a2) (substVar 0 rep b2) then .unsat
    else .unknown
  | .ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))))) =>
    -- In Term 2: var 0 = y2, var 1 = y1, var 2 = x. Try rep = y1*x + 2*y1 + 2*x + 3.
    let rep : Term 2 := .succ (.succ (.succ (.add (.mul (.var 1) (.var 2))
      (.add (.add (.var 1) (.var 1)) (.add (.var 2) (.var 2))))))
    if polyStrictNeq (by omega) (substVar 0 rep a1) (substVar 0 rep b1) &&
       polyStrictNeq (by omega) (substVar 0 rep a2) (substVar 0 rep b2) then .unsat
    else .unknown
  | _ => .unknown

theorem verdictNotExAndNotNotOvershoot_sound (φ : Formula 0) :
    (verdictNotExAndNotNotOvershoot φ).Holds φ := by
  match φ with
  | .not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))) =>
    simp only [verdictNotExAndNotNotOvershoot]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      intro x hno
      let rep : Term 1 := .succ (.succ (.succ (.add (.mul (.var 1) (.var 1)) (.add (.var 1) (.var 1)))))
      let y1v := rep.eval (extendEnv 0 (fun _ => x))
      let env : Fin 2 → Nat := extendEnv y1v (fun _ => x)
      have hrep : env 0 = rep.eval env := rfl
      refine hno ⟨y1v, ?_, ?_⟩
      · have hne := polyStrictNeq_sound (by omega) _ _ h.1 env
        rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne; exact hne
      · have hne := polyStrictNeq_sound (by omega) _ _ h.2 env
        rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne; exact hne
    · trivial
  | .ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))))) =>
    simp only [verdictNotExAndNotNotOvershoot]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      intro x ⟨y1, hno⟩
      let rep : Term 2 := .succ (.succ (.succ (.add (.mul (.var 1) (.var 2))
        (.add (.add (.var 1) (.var 1)) (.add (.var 2) (.var 2))))))
      let y2v := rep.eval (extendEnv 0 (extendEnv y1 (fun _ => x)))
      let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1 (fun _ => x))
      have hrep : env 0 = rep.eval env := rfl
      refine hno ⟨y2v, ?_, ?_⟩
      · have hne := polyStrictNeq_sound (by omega) _ _ h.1 env
        rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne; exact hne
      · have hne := polyStrictNeq_sound (by omega) _ _ h.2 env
        rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne; exact hne
    · trivial
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.ex _))
  | .not (.ex (.and (.eq _ _) _)) | .not (.ex (.and (.and _ _) _)) | .not (.ex (.and (.ex _) _))
  | .not (.ex (.and (.not (.not _)) _)) | .not (.ex (.and (.not (.and _ _)) _)) | .not (.ex (.and (.not (.ex _)) _))
  | .not (.ex (.and (.not (.eq _ _)) (.eq _ _))) | .not (.ex (.and (.not (.eq _ _)) (.and _ _))) | .not (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .not (.ex (.and (.not (.eq _ _)) (.not (.not _)))) | .not (.ex (.and (.not (.eq _ _)) (.not (.and _ _)))) | .not (.ex (.and (.not (.eq _ _)) (.not (.ex _))))
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.and (.eq _ _) _))) | .ex (.not (.ex (.and (.and _ _) _))) | .ex (.not (.ex (.and (.ex _) _)))
  | .ex (.not (.ex (.and (.not (.not _)) _))) | .ex (.not (.ex (.and (.not (.and _ _)) _))) | .ex (.not (.ex (.and (.not (.ex _)) _)))
  | .ex (.not (.ex (.and (.not (.eq _ _)) (.eq _ _)))) | .ex (.not (.ex (.and (.not (.eq _ _)) (.and _ _)))) | .ex (.not (.ex (.and (.not (.eq _ _)) (.ex _))))
  | .ex (.not (.ex (.and (.not (.eq _ _)) (.not (.not _))))) | .ex (.not (.ex (.and (.not (.eq _ _)) (.not (.and _ _))))) | .ex (.not (.ex (.and (.not (.eq _ _)) (.not (.ex _))))) =>
    trivial

def notExAndNotNotOvershootDecider : Decider :=
  ⟨verdictNotExAndNotNotOvershoot, verdictNotExAndNotNotOvershoot_sound⟩

/-! ## Decider 18: `forall2ExNeqDecider` (`∀y1. ∀y2. ∃y3. a ≠ b`) -/

private def verdictForall2ExNeq : Formula 0 → Verdict
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) =>
    -- In Term 3: var 0 = y3, var 1 = y2, var 2 = y1, var 3 = x.
    -- Choose y3 large enough to beat any term in (y2, y1, x).
    let rep : Term 3 := .succ (.succ (.add (.mul (.var 1) (.succ (.mul (.var 2) (.var 3))))
      (.add (.var 1) (.add (.var 2) (.var 3)))))
    if polyStrictNeq (by omega) (substVar 0 rep a) (substVar 0 rep b) then .constSat
    else
      -- Try x = 1 as witness!
      let a1 := substFreeConst 1 a
      let b1 := substFreeConst 1 b
      if polyStrictNeq (by omega) (substVar 0 rep a1) (substVar 0 rep b1) then .witness 1
      else .unknown
  | _ => .unknown

theorem verdictForall2ExNeq_sound (φ : Formula 0) :
    (verdictForall2ExNeq φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) =>
    simp only [verdictForall2ExNeq]
    let rep : Term 3 := .succ (.succ (.add (.mul (.var 1) (.succ (.mul (.var 2) (.var 3))))
      (.add (.var 1) (.add (.var 2) (.var 3)))))
    split
    · rename_i h
      have hsat_all : ∀ x, Sat (.not (.ex (.ex (.not (.ex (.not (.eq a b))))))) x := by
        intro x ⟨y1, y2, hno⟩
        let y3v := rep.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x))))
        let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2 (extendEnv y1 (fun _ => x)))
        have hrep : env 0 = rep.eval env := rfl
        refine hno ⟨y3v, ?_⟩
        have hne := polyStrictNeq_sound (by omega) _ _ h env
        rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne; exact hne
      intro x
      exact ⟨fun _ => hsat_all 0, fun _ => hsat_all x⟩
    · split
      · rename_i h1
        intro ⟨y1, y2, hno⟩
        let y3v := rep.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => 1))))
        let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2 (extendEnv y1 (fun _ => 1)))
        have hrep : env 0 = rep.eval env := rfl
        refine hno ⟨y3v, ?_⟩
        have hne := polyStrictNeq_sound (by omega) _ _ h1 env
        rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep,
            eval_substFreeConst 1 env rfl, eval_substFreeConst 1 env rfl] at hne
        exact hne
      · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.eq _ _))))) | .not (.ex (.ex (.not (.ex (.and _ _))))) | .not (.ex (.ex (.not (.ex (.ex _)))))
  | .not (.ex (.ex (.not (.ex (.not (.not _)))))) | .not (.ex (.ex (.not (.ex (.not (.and _ _)))))) | .not (.ex (.ex (.not (.ex (.not (.ex _)))))) =>
    trivial

def forall2ExNeqDecider : Decider :=
  ⟨verdictForall2ExNeq, verdictForall2ExNeq_sound⟩

/-! ## Decider 19: `exExNotExExTrivUnsatDecider` (`∃y1.∃y2. ¬∃y3.∃y4. a=b` trivial UNSAT) -/

private def extractVarAddY34 (idx : Fin 5) (t : Term 4) : Option (Term 4) :=
  match t with
  | .add (.var i) t1 =>
    if i == idx && !mentionsVar 0 t1 && !mentionsVar 1 t1 then some t1
    else match t1 with
      | .var j => if j == idx && !mentionsVar 0 (.var i) && !mentionsVar 1 (.var i) then some (.var i) else none
      | _ => none
  | .add t1 (.var i) =>
    if i == idx && !mentionsVar 0 t1 && !mentionsVar 1 t1 then some t1 else none
  | _ => none

private theorem extractVarAddY34_sound (idx : Fin 5) (t t1 : Term 4)
    (h : extractVarAddY34 idx t = some t1) (env : Fin 5 → Nat) :
    t.eval env = env idx + t1.eval env ∧ mentionsVar 0 t1 = false ∧ mentionsVar 1 t1 = false := by
  cases t with
  | add u v =>
    cases u with
    | var i =>
      simp only [extractVarAddY34] at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        exact ⟨by simp [Term.eval, hc.1.1], hc.1.2, hc.2⟩
      · cases v with
        | var j =>
          simp only at h
          split at h
          · rename_i hc2
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc2
            exact ⟨by simp [Term.eval, hc2.1.1, Nat.add_comm], hc2.1.2, hc2.2⟩
          · cases h
        | zero | succ _ | add _ _ | mul _ _ => cases h
    | zero | succ _ | add _ _ | mul _ _ =>
      cases v with
      | var j =>
        simp only [extractVarAddY34] at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          exact ⟨by simp [Term.eval, hc.1.1, Nat.add_comm], hc.1.2, hc.2⟩
        · cases h
      | zero | succ _ | add _ _ | mul _ _ => simp [extractVarAddY34] at h
  | zero | var _ | succ _ | mul _ _ => simp [extractVarAddY34] at h

private def isY34SumOrProd (u v : Term 4) : Bool :=
  match u with
  | .add (.var ⟨0, _⟩) (.var ⟨1, _⟩) => !mentionsVar 0 v && !mentionsVar 1 v
  | .add (.var ⟨1, _⟩) (.var ⟨0, _⟩) => !mentionsVar 0 v && !mentionsVar 1 v
  | .mul (.var ⟨0, _⟩) (.var ⟨1, _⟩) => !mentionsVar 0 v && !mentionsVar 1 v
  | .mul (.var ⟨1, _⟩) (.var ⟨0, _⟩) => !mentionsVar 0 v && !mentionsVar 1 v
  | _ => false

private def isTrivSatY3Y4Dir (u v : Term 4) : Bool :=
  isY34SumOrProd u v ||
  (match extractVarAddY34 0 u, extractVarAddY34 1 v with
   | some _, some _ => true
   | _, _ => false)

private def isTrivSatY3Y4 (a b : Term 4) : Bool :=
  isTrivSatY3Y4Dir a b || isTrivSatY3Y4Dir b a

private theorem isTrivSatY3Y4Dir_sound (u v : Term 4) (h : isTrivSatY3Y4Dir u v = true) (x y1 y2 : Nat) :
    ∃ y3 y4, u.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
             v.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
  have indep : ∀ (t : Term 4), mentionsVar 0 t = false → mentionsVar 1 t = false →
      ∀ y3 y4, t.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
               t.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
    intro t h0 h1 y3 y4
    have s1 := eval_indep_of_not_mentions 0 t h0
      (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
      (extendEnv 0 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
      (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
    have s2 := eval_indep_of_not_mentions 1 t h1
      (extendEnv 0 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
      (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
      (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl | 4 => rfl)
    exact s1.trans s2
  simp only [isTrivSatY3Y4Dir, Bool.or_eq_true] at h
  rcases h with hu | hadd
  · cases u with
    | add u1 u2 =>
      cases u1 with
      | var i1 =>
        cases u2 with
        | var i2 =>
          rcases i1 with ⟨i1, _⟩; rcases i2 with ⟨i2, _⟩
          match i1, i2 with
          | 0, 1 =>
            simp only [isY34SumOrProd, Bool.and_eq_true, Bool.not_eq_true'] at hu
            let vv := v.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
            exact ⟨0, vv, by simp only [Term.eval, extendEnv]; rw [indep v hu.1 hu.2]; omega⟩
          | 1, 0 =>
            simp only [isY34SumOrProd, Bool.and_eq_true, Bool.not_eq_true'] at hu
            let vv := v.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
            exact ⟨0, vv, by simp only [Term.eval, extendEnv]; rw [indep v hu.1 hu.2]; omega⟩
          | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 1, 1 | 1, 2 | 1, 3 | 1, 4
          | 2, _ | 3, _ | 4, _ => simp [isY34SumOrProd] at hu
        | zero | succ _ | add _ _ | mul _ _ => simp [isY34SumOrProd] at hu
      | zero | succ _ | add _ _ | mul _ _ => simp [isY34SumOrProd] at hu
    | mul u1 u2 =>
      cases u1 with
      | var i1 =>
        cases u2 with
        | var i2 =>
          rcases i1 with ⟨i1, _⟩; rcases i2 with ⟨i2, _⟩
          match i1, i2 with
          | 0, 1 =>
            simp only [isY34SumOrProd, Bool.and_eq_true, Bool.not_eq_true'] at hu
            let vv := v.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
            exact ⟨1, vv, by simp only [Term.eval, extendEnv]; rw [indep v hu.1 hu.2]; omega⟩
          | 1, 0 =>
            simp only [isY34SumOrProd, Bool.and_eq_true, Bool.not_eq_true'] at hu
            let vv := v.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))))
            exact ⟨1, vv, by simp only [Term.eval, extendEnv]; rw [indep v hu.1 hu.2]; omega⟩
          | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 1, 1 | 1, 2 | 1, 3 | 1, 4
          | 2, _ | 3, _ | 4, _ => simp [isY34SumOrProd] at hu
        | zero | succ _ | add _ _ | mul _ _ => simp [isY34SumOrProd] at hu
      | zero | succ _ | add _ _ | mul _ _ => simp [isY34SumOrProd] at hu
    | zero | var _ | succ _ => simp [isY34SumOrProd] at hu
  · cases h1 : extractVarAddY34 0 u with
    | none => simp [h1] at hadd
    | some t1 =>
      cases h2 : extractVarAddY34 1 v with
      | none => simp [h1, h2] at hadd
      | some t2 =>
        let env0 : Fin 5 → Nat := extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x))))
        let y3 := t1.eval env0
        let y4 := t2.eval env0
        let env : Fin 5 → Nat := extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))
        have ⟨hu, hm10, hm11⟩ := extractVarAddY34_sound 0 u t1 h1 env
        have ⟨hv, hm20, hm21⟩ := extractVarAddY34_sound 1 v t2 h2 env
        refine ⟨y3, y4, ?_⟩
        rw [hu, hv]
        simp only [env, extendEnv]
        rw [indep t1 hm10 hm11 y3 y4, indep t2 hm20 hm21 y3 y4]
        exact Nat.add_comm _ _

private theorem isTrivSatY3Y4_sound (a b : Term 4) (h : isTrivSatY3Y4 a b = true) (x y1 y2 : Nat) :
    ∃ y3 y4, a.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
             b.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
  simp only [isTrivSatY3Y4, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact isTrivSatY3Y4Dir_sound a b h1 x y1 y2
  · obtain ⟨y3, y4, heq⟩ := isTrivSatY3Y4Dir_sound b a h2 x y1 y2
    exact ⟨y3, y4, heq.symm⟩

private def verdictExExNotExExTrivUnsat (f : Formula 0) : Verdict :=
  match f with
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) =>
    if isTrivSatY3Y4 a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictExExNotExExTrivUnsat_sound (f : Formula 0) :
    (verdictExExNotExExTrivUnsat f).Holds f := by
  match f with
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) =>
    simp only [verdictExExNotExExTrivUnsat]
    split
    · rename_i h
      intro x ⟨y1, y2, hnot⟩
      exact hnot (isTrivSatY3Y4_sound a b h x y1 y2)
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.eq _ _)))) | .ex (.ex (.not (.ex (.not _)))) | .ex (.ex (.not (.ex (.and _ _))))
  | .ex (.ex (.not (.ex (.ex (.not _))))) | .ex (.ex (.not (.ex (.ex (.and _ _))))) | .ex (.ex (.not (.ex (.ex (.ex _))))) =>
    trivial

def exExNotExExTrivUnsatDecider : Decider :=
  ⟨verdictExExNotExExTrivUnsat, verdictExExNotExExTrivUnsat_sound⟩

/-! ## Decider 20: `quadSandwichDecider` (quadratic sandwich across 4 shapes) -/

private def verdictQuadSandwich : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if polyQuadSandwichPoly (by omega) 0 a b || polyQuadSandwichPoly (by omega) 1 a b then .unsat
    else .unknown
  | .ex (.ex (.eq a b)) =>
    if polyQuadSandwichPoly (by omega) 0 a b || polyQuadSandwichPoly (by omega) 1 a b ||
       polyQuadSandwichPoly (by omega) 2 a b then .unsat
    else .unknown
  | .not (.ex (.eq a b)) =>
    verdictOfFindNat 11 fun c =>
      polyQuadSandwichPoly (by omega) 0 (substFreeConst c a) (substFreeConst c b)
  | .not (.ex (.ex (.eq a b))) =>
    verdictOfFindNat 11 fun c =>
      polyQuadSandwichPoly (by omega) 0 (substFreeConst c a) (substFreeConst c b) ||
      polyQuadSandwichPoly (by omega) 1 (substFreeConst c a) (substFreeConst c b)
  | _ => .unknown

private theorem verdictQuadSandwich_sound (φ : Formula 0) :
    (verdictQuadSandwich φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictQuadSandwich]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, heq⟩
      rcases h with h0 | h1
      · exact polyQuadSandwichPoly_sound (by omega) 0 a b h0 (extendEnv y1 (fun _ => x)) heq
      · exact polyQuadSandwichPoly_sound (by omega) 1 a b h1 (extendEnv y1 (fun _ => x)) heq
    · trivial
  | .ex (.ex (.eq a b)) =>
    simp only [verdictQuadSandwich]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, heq⟩
      rcases h with (h0 | h1) | h2
      · exact polyQuadSandwichPoly_sound (by omega) 0 a b h0 (extendEnv y2 (extendEnv y1 (fun _ => x))) heq
      · exact polyQuadSandwichPoly_sound (by omega) 1 a b h1 (extendEnv y2 (extendEnv y1 (fun _ => x))) heq
      · exact polyQuadSandwichPoly_sound (by omega) 2 a b h2 (extendEnv y2 (extendEnv y1 (fun _ => x))) heq
    · trivial
  | .not (.ex (.eq a b)) =>
    simp only [verdictQuadSandwich]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, heq⟩
    have hne := polyQuadSandwichPoly_sound (by omega) 0 _ _ hc (extendEnv y1 (fun _ => c))
    rw [eval_substFreeConst c _ rfl, eval_substFreeConst c _ rfl] at hne
    exact hne heq
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictQuadSandwich]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, y2, heq⟩
    simp only [Bool.or_eq_true] at hc
    rcases hc with h0 | h1
    · have hne := polyQuadSandwichPoly_sound (by omega) 0 _ _ h0 (extendEnv y2 (extendEnv y1 (fun _ => c)))
      rw [eval_substFreeConst c _ rfl, eval_substFreeConst c _ rfl] at hne
      exact hne heq
    · have hne := polyQuadSandwichPoly_sound (by omega) 1 _ _ h1 (extendEnv y2 (extendEnv y1 (fun _ => c)))
      rw [eval_substFreeConst c _ rfl, eval_substFreeConst c _ rfl] at hne
      exact hne heq
  | .eq _ _ | .and _ _
  | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def quadSandwichDecider : Decider :=
  ⟨verdictQuadSandwich, verdictQuadSandwich_sound⟩

/-! ## Decider 21: `symPolyWitnessUnsatDecider` (symbolic polynomial witness UNSAT) -/

private def constTerm {d : Nat} : Nat → Term d
  | 0 => .zero
  | n + 1 => .succ (constTerm n)

private def addLin {d : Nat} (c : Nat) (t : Term d) (acc : Term d) : Term d :=
  match c with
  | 0 => acc
  | 1 => .add t acc
  | n + 1 => .add (.mul (constTerm (n + 1)) t) acc

private def poly1Cands : List (Term 1) :=
  ([0, 1, 2] : List Nat).flatMap fun c2 =>
    ([0, 1, 2] : List Nat).flatMap fun c1 =>
      ([0, 1, 2, 3, 4, 5] : List Nat).map fun c0 =>
        addLin c2 (.mul (.var 1) (.var 1)) (addLin c1 (.var 1) (constTerm c0))

private def poly2LinCands : List (Term 2) :=
  ([0, 1, 2] : List Nat).flatMap fun c1 =>
    ([0, 1, 2, 3] : List Nat).map fun c0 =>
      addLin c1 (.var 2) (constTerm c0)

private def polyExNotExCands : List (Term 2) :=
  ([0, 1] : List Nat).flatMap fun c3 =>
    ([0, 1, 2] : List Nat).flatMap fun c2 =>
      ([0, 1] : List Nat).flatMap fun c1 =>
        ([0, 1, 2, 3, 4] : List Nat).map fun c0 =>
          addLin c3 (.mul (.var 1) (.var 2))
            (addLin c2 (.var 2) (addLin c1 (.var 1) (constTerm c0)))

private def verdictSymPolyWitnessUnsat : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    if poly1Cands.any (fun t => polyIdentEq (by omega) (substVar 0 t a) (substVar 0 t b)) then
      .unsat
    else .unknown
  | .not (.ex (.ex (.eq a b))) =>
    if poly2LinCands.any (fun t1 =>
         let a1 := substVar 1 t1 a
         let b1 := substVar 1 t1 b
         poly2LinCands.any (fun t2 =>
           polyIdentEq (by omega) (substVar 0 t2 a1) (substVar 0 t2 b1))) then
      .unsat
    else .unknown
  | .ex (.not (.ex (.eq a b))) =>
    if polyExNotExCands.any (fun t =>
         !mentionsVar 0 t && polyIdentEq (by omega) (substVar 0 t a) (substVar 0 t b)) then
      .unsat
    else .unknown
  | _ => .unknown

private theorem mentionsVar_constTerm {d : Nat} (idx : Fin (d + 1)) (n : Nat) :
    mentionsVar idx (constTerm n) = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [constTerm, mentionsVar, ih]

private theorem mentionsVar_addLin {d : Nat} (idx : Fin (d + 1)) (c : Nat) (t acc : Term d)
    (ht : mentionsVar idx t = false) (ha : mentionsVar idx acc = false) :
    mentionsVar idx (addLin c t acc) = false := by
  cases c with
  | zero => exact ha
  | succ k =>
    cases k with
    | zero => simp [addLin, mentionsVar, ht, ha]
    | succ m => simp [addLin, mentionsVar, mentionsVar_constTerm, ht, ha]

private theorem verdictSymPolyWitnessUnsat_sound (φ : Formula 0) :
    (verdictSymPolyWitnessUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) =>
    simp only [verdictSymPolyWitnessUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨t, htmem, hid⟩ := h
      have hnot0 : mentionsVar 0 t = false := by
        simp only [poly1Cands, List.mem_flatMap, List.mem_map] at htmem
        obtain ⟨c2, _, c1, _, c0, _, rfl⟩ := htmem
        apply mentionsVar_addLin
        · simp [mentionsVar]
        · apply mentionsVar_addLin
          · simp [mentionsVar]
          · exact mentionsVar_constTerm 0 c0
      intro x hnot
      let y1v := t.eval (extendEnv 0 (fun _ => x))
      let env : Fin 2 → Nat := extendEnv y1v (fun _ => x)
      have hrep : env 0 = t.eval env := by
        simp only [env, extendEnv, y1v]
        exact eval_indep_of_not_mentions 0 t hnot0 _ _ (fun ⟨i, _⟩ hne => by
          match i with | 0 => exact absurd rfl hne | 1 => rfl)
      have heq := polyIdentEq_sound (by omega) _ _ hid env
      rw [eval_substVar 0 t env hrep, eval_substVar 0 t env hrep] at heq
      exact hnot ⟨y1v, heq⟩
    · trivial
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictSymPolyWitnessUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨t1, ht1mem, t2, ht2mem, hid⟩ := h
      have hdep : ∀ t ∈ poly2LinCands, mentionsVar 0 t = false ∧ mentionsVar 1 t = false := by
        intro t ht
        simp only [poly2LinCands, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨c1, _, c0, _, rfl⟩ := ht
        exact ⟨mentionsVar_addLin 0 c1 _ _ (by simp [mentionsVar]) (mentionsVar_constTerm 0 c0),
               mentionsVar_addLin 1 c1 _ _ (by simp [mentionsVar]) (mentionsVar_constTerm 1 c0)⟩
      have ⟨h10, h11⟩ := hdep t1 ht1mem
      have ⟨h20, h21⟩ := hdep t2 ht2mem
      intro x hnot
      let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
      let y1v := t1.eval env0
      let y2v := t2.eval env0
      let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
      have indep : ∀ t : Term 2, mentionsVar 0 t = false → mentionsVar 1 t = false →
          t.eval env = t.eval env0 := by
        intro t m0 m1
        have s1 := eval_indep_of_not_mentions 0 t m0 env (extendEnv 0 (extendEnv y1v (fun _ => x)))
          (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl)
        have s2 := eval_indep_of_not_mentions 1 t m1 (extendEnv 0 (extendEnv y1v (fun _ => x))) env0
          (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl)
        exact s1.trans s2
      have hrep2 : env 0 = t2.eval env := by simp only [env, extendEnv, y2v]; exact (indep t2 h20 h21).symm
      have hrep1 : env 1 = t1.eval env := by simp only [env, extendEnv, y1v]; exact (indep t1 h10 h11).symm
      have heq := polyIdentEq_sound (by omega) _ _ hid env
      rw [eval_substVar 0 t2 env hrep2, eval_substVar 0 t2 env hrep2,
          eval_substVar 1 t1 env hrep1, eval_substVar 1 t1 env hrep1] at heq
      exact hnot ⟨y1v, y2v, heq⟩
    · trivial
  | .ex (.not (.ex (.eq a b))) =>
    simp only [verdictSymPolyWitnessUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨t, _, hnot0, hid⟩ := h
      intro x ⟨y1, hnot⟩
      let y2v := t.eval (extendEnv 0 (extendEnv y1 (fun _ => x)))
      let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1 (fun _ => x))
      have hrep : env 0 = t.eval env := by
        simp only [env, extendEnv, y2v]
        exact eval_indep_of_not_mentions 0 t hnot0 _ _ (fun ⟨i, _⟩ hne => by
          match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl)
      have heq := polyIdentEq_sound (by omega) _ _ hid env
      rw [eval_substVar 0 t env hrep, eval_substVar 0 t env hrep] at heq
      exact hnot ⟨y2v, heq⟩
    · trivial
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def symPolyWitnessUnsatDecider : Decider :=
  ⟨verdictSymPolyWitnessUnsat, verdictSymPolyWitnessUnsat_sound⟩

/-! ## Decider 22: `notExAndExEqWitnessDecider` (`¬∃y1. (L1 ∧ ∃y2. a2=b2)` witness via forced `y1 = v`) -/

private def isEqUnsat2Case (a b : Term 2) : Bool :=
  polyStrictNeq (by omega) a b ||
  (polyStrictNeq (by omega) (substVar 0 .zero a) (substVar 0 .zero b) &&
   polyStrictNeq (by omega) (substVar 0 (.succ (.var 0)) a) (substVar 0 (.succ (.var 0)) b))

private theorem eval_substVar_upd {d : Nat} (idx : Fin (d + 1)) (rep : Term d) (env : Fin (d + 1) → Nat)
    (t : Term d) :
    (substVar idx rep t).eval env = t.eval (fun i => if i = idx then rep.eval env else env i) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substVar, Term.eval]
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
    · rename_i h; simp only [beq_iff_eq] at h; simp [Term.eval, h]
  | succ t ih => simp [substVar, Term.eval, ih]
  | add u v ihu ihv => simp [substVar, Term.eval, ihu, ihv]
  | mul u v ihu ihv => simp [substVar, Term.eval, ihu, ihv]

private theorem isEqUnsat2Case_sound (a b : Term 2) (h : isEqUnsat2Case a b = true)
    (env : Fin 3 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isEqUnsat2Case, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h1 | ⟨h0, hs⟩
  · exact polyStrictNeq_sound (by omega) a b h1 env
  · cases hy : env 0 with
    | zero =>
      have hne := polyStrictNeq_sound (by omega) _ _ h0 env
      have hrep : env 0 = (.zero : Term 2).eval env := hy
      rw [eval_substVar 0 .zero env hrep, eval_substVar 0 .zero env hrep] at hne
      exact hne
    | succ k =>
      let env' : Fin 3 → Nat := fun i => if i == 0 then k else env i
      have hne := polyStrictNeq_sound (by omega) _ _ hs env'
      have hfun : (fun i => if i = 0 then (Term.succ (.var 0)).eval env' else env' i) = env := by
        funext i
        by_cases hi : i = 0
        · subst hi; simp [Term.eval, env', hy]
        · simp [hi, env']
      rw [eval_substVar_upd 0 (Term.succ (.var 0)) env' a,
          eval_substVar_upd 0 (Term.succ (.var 0)) env' b, hfun] at hne
      exact hne

private def forcesVar1To2 (v : Nat) (a b : Term 2) : Bool :=
  match v with
  | 0 => isEqUnsat2Case (substVar 1 (.succ (.var 1)) a) (substVar 1 (.succ (.var 1)) b)
  | 1 => isEqUnsat2Case (substVar 1 .zero a) (substVar 1 .zero b) &&
         isEqUnsat2Case (substVar 1 (.succ (.succ (.var 1))) a) (substVar 1 (.succ (.succ (.var 1))) b)
  | 2 => isEqUnsat2Case (substVar 1 .zero a) (substVar 1 .zero b) &&
         isEqUnsat2Case (substVar 1 (.succ .zero) a) (substVar 1 (.succ .zero) b) &&
         isEqUnsat2Case (substVar 1 (.succ (.succ (.succ (.var 1)))) a)
                        (substVar 1 (.succ (.succ (.succ (.var 1)))) b)
  | _ => false

private theorem forcesVar1To2_sound (v : Nat) (a b : Term 2) (h : forcesVar1To2 v a b = true)
    (env : Fin 3 → Nat) (heq : a.eval env = b.eval env) : env 1 = v := by
  have shiftCheck : ∀ k : Nat, ∀ (rep : Term 2),
      isEqUnsat2Case (substVar 1 rep a) (substVar 1 rep b) = true →
      ∀ env' : Fin 3 → Nat, (fun i => if i = 1 then rep.eval env' else env' i) = env → False := by
    intro _ rep hu env' hfun
    have hne := isEqUnsat2Case_sound _ _ hu env'
    rw [eval_substVar_upd 1 rep env' a, eval_substVar_upd 1 rep env' b, hfun] at hne
    exact hne heq
  match v with
  | 0 =>
    simp only [forcesVar1To2] at h
    cases hy : env 1 with
    | zero => rfl
    | succ k =>
      let env' : Fin 3 → Nat := fun i => if i == 1 then k else env i
      exact False.elim (shiftCheck k (.succ (.var 1)) h env' (by
        funext i; by_cases hi : i = 1
        · subst hi; simp [Term.eval, env', hy]
        · simp [hi, env']))
  | 1 =>
    simp only [forcesVar1To2, Bool.and_eq_true] at h
    cases hy : env 1 with
    | zero =>
      exact False.elim (shiftCheck 0 .zero h.1 env (by
        funext i; by_cases hi : i = 1
        · subst hi; simp [Term.eval, hy]
        · simp [hi]))
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        let env' : Fin 3 → Nat := fun i => if i == 1 then m else env i
        exact False.elim (shiftCheck m (.succ (.succ (.var 1))) h.2 env' (by
          funext i; by_cases hi : i = 1
          · subst hi; simp [Term.eval, env', hy]
          · simp [hi, env']))
  | 2 =>
    simp only [forcesVar1To2, Bool.and_eq_true] at h
    cases hy : env 1 with
    | zero =>
      exact False.elim (shiftCheck 0 .zero h.1.1 env (by
        funext i; by_cases hi : i = 1
        · subst hi; simp [Term.eval, hy]
        · simp [hi]))
    | succ k =>
      cases k with
      | zero =>
        exact False.elim (shiftCheck 1 (.succ .zero) h.1.2 env (by
          funext i; by_cases hi : i = 1
          · subst hi; simp [Term.eval, hy]
          · simp [hi]))
      | succ m =>
        cases m with
        | zero => rfl
        | succ r =>
          let env' : Fin 3 → Nat := fun i => if i == 1 then r else env i
          exact False.elim (shiftCheck r (.succ (.succ (.succ (.var 1)))) h.2 env' (by
            funext i; by_cases hi : i = 1
            · subst hi; simp [Term.eval, env', hy]
            · simp [hi, env']))
  | v + 3 => simp [forcesVar1To2] at h

private def forcesVar0To1 (v : Nat) (a b : Term 1) : Bool :=
  match v with
  | 0 => polyStrictNeq (by omega) (substVar 0 (.succ (.var 0)) a) (substVar 0 (.succ (.var 0)) b)
  | 1 => polyStrictNeq (by omega) (substVar 0 .zero a) (substVar 0 .zero b) &&
         polyStrictNeq (by omega) (substVar 0 (.succ (.succ (.var 0))) a)
                                  (substVar 0 (.succ (.succ (.var 0))) b)
  | 2 => polyStrictNeq (by omega) (substVar 0 .zero a) (substVar 0 .zero b) &&
         polyStrictNeq (by omega) (substVar 0 (.succ .zero) a) (substVar 0 (.succ .zero) b) &&
         polyStrictNeq (by omega) (substVar 0 (.succ (.succ (.succ (.var 0)))) a)
                                  (substVar 0 (.succ (.succ (.succ (.var 0)))) b)
  | _ => false

private theorem forcesVar0To1_sound (v : Nat) (a b : Term 1) (h : forcesVar0To1 v a b = true)
    (env : Fin 2 → Nat) (heq : a.eval env = b.eval env) : env 0 = v := by
  have shiftCheck : ∀ (rep : Term 1),
      polyStrictNeq (by omega) (substVar 0 rep a) (substVar 0 rep b) = true →
      ∀ env' : Fin 2 → Nat, (fun i => if i = 0 then rep.eval env' else env' i) = env → False := by
    intro rep hu env' hfun
    have hne := polyStrictNeq_sound (by omega) _ _ hu env'
    rw [eval_substVar_upd 0 rep env' a, eval_substVar_upd 0 rep env' b, hfun] at hne
    exact hne heq
  match v with
  | 0 =>
    simp only [forcesVar0To1] at h
    cases hy : env 0 with
    | zero => rfl
    | succ k =>
      let env' : Fin 2 → Nat := fun i => if i == 0 then k else env i
      exact False.elim (shiftCheck (.succ (.var 0)) h env' (by
        funext i; by_cases hi : i = 0
        · subst hi; simp [Term.eval, env', hy]
        · simp [hi, env']))
  | 1 =>
    simp only [forcesVar0To1, Bool.and_eq_true] at h
    cases hy : env 0 with
    | zero =>
      exact False.elim (shiftCheck .zero h.1 env (by
        funext i; by_cases hi : i = 0
        · subst hi; simp [Term.eval, hy]
        · simp [hi]))
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        let env' : Fin 2 → Nat := fun i => if i == 0 then m else env i
        exact False.elim (shiftCheck (.succ (.succ (.var 0))) h.2 env' (by
          funext i; by_cases hi : i = 0
          · subst hi; simp [Term.eval, env', hy]
          · simp [hi, env']))
  | 2 =>
    simp only [forcesVar0To1, Bool.and_eq_true] at h
    cases hy : env 0 with
    | zero =>
      exact False.elim (shiftCheck .zero h.1.1 env (by
        funext i; by_cases hi : i = 0
        · subst hi; simp [Term.eval, hy]
        · simp [hi]))
    | succ k =>
      cases k with
      | zero =>
        exact False.elim (shiftCheck (.succ .zero) h.1.2 env (by
          funext i; by_cases hi : i = 0
          · subst hi; simp [Term.eval, hy]
          · simp [hi]))
      | succ m =>
        cases m with
        | zero => rfl
        | succ r =>
          let env' : Fin 2 → Nat := fun i => if i == 0 then r else env i
          exact False.elim (shiftCheck (.succ (.succ (.succ (.var 0)))) h.2 env' (by
            funext i; by_cases hi : i = 0
            · subst hi; simp [Term.eval, env', hy]
            · simp [hi, env']))
  | v + 3 => simp [forcesVar0To1] at h

private def verdictNotExAndExEqWitness : Formula 0 → Verdict
  | .not (.ex (.and (.not (.eq a1 b1)) (.ex (.eq a2 b2)))) =>
    verdictOfFindNat 6 fun c =>
      let a2c := substFreeConst c a2
      let b2c := substFreeConst c b2
      ([0, 1, 2] : List Nat).any fun v =>
        forcesVar1To2 v a2c b2c &&
        (a1.eval (extendEnv v (fun _ => c)) == b1.eval (extendEnv v (fun _ => c)))
  | .not (.ex (.and (.eq a1 b1) (.ex (.eq a2 b2)))) =>
    verdictOfFindNat 6 fun c =>
      let a1c := substFreeConst c a1
      let b1c := substFreeConst c b1
      let a2c := substFreeConst c a2
      let b2c := substFreeConst c b2
      ([0, 1, 2] : List Nat).any fun v =>
        forcesVar0To1 v a1c b1c &&
        isEqUnsat2Case (substVar 1 (constTerm v) a2c) (substVar 1 (constTerm v) b2c)
  | _ => .unknown

private theorem eval_constTerm {d : Nat} (env : Fin (d + 1) → Nat) (n : Nat) :
    (constTerm n).eval env = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [constTerm, Term.eval, ih]

private theorem verdictNotExAndExEqWitness_sound (φ : Formula 0) :
    (verdictNotExAndExEqWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.and (.not (.eq a1 b1)) (.ex (.eq a2 b2)))) =>
    simp only [verdictNotExAndExEqWitness]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, hne1, ⟨y2, heq2⟩⟩
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨v, _, hforce, heq1v⟩ := hc
    let env2 : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
    have heq2c : (substFreeConst c a2).eval env2 = (substFreeConst c b2).eval env2 := by
      rw [eval_substFreeConst c env2 rfl, eval_substFreeConst c env2 rfl]; exact heq2
    have hy1 : y1 = v := forcesVar1To2_sound v _ _ hforce env2 heq2c
    subst hy1
    exact hne1 heq1v
  | .not (.ex (.and (.eq a1 b1) (.ex (.eq a2 b2)))) =>
    simp only [verdictNotExAndExEqWitness]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, heq1, ⟨y2, heq2⟩⟩
    simp only [List.any_eq_true, Bool.and_eq_true] at hc
    obtain ⟨v, _, hforce, hunsat⟩ := hc
    let env1 : Fin 2 → Nat := extendEnv y1 (fun _ => c)
    have heq1c : (substFreeConst c a1).eval env1 = (substFreeConst c b1).eval env1 := by
      rw [eval_substFreeConst c env1 rfl, eval_substFreeConst c env1 rfl]; exact heq1
    have hy1 : y1 = v := forcesVar0To1_sound v _ _ hforce env1 heq1c
    let env2 : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
    have hrep : env2 1 = (constTerm v).eval env2 := by
      rw [eval_constTerm]; exact hy1
    have hne := isEqUnsat2Case_sound _ _ hunsat env2
    rw [eval_substVar 1 (constTerm v) env2 hrep, eval_substVar 1 (constTerm v) env2 hrep,
        eval_substFreeConst c env2 rfl, eval_substFreeConst c env2 rfl] at hne
    exact hne heq2
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.ex _))
  | .not (.ex (.and (.and _ _) _)) | .not (.ex (.and (.ex _) _))
  | .not (.ex (.and (.not (.not _)) _)) | .not (.ex (.and (.not (.and _ _)) _)) | .not (.ex (.and (.not (.ex _)) _))
  | .not (.ex (.and (.not (.eq _ _)) (.eq _ _))) | .not (.ex (.and (.not (.eq _ _)) (.not _))) | .not (.ex (.and (.not (.eq _ _)) (.and _ _)))
  | .not (.ex (.and (.not (.eq _ _)) (.ex (.not _)))) | .not (.ex (.and (.not (.eq _ _)) (.ex (.and _ _)))) | .not (.ex (.and (.not (.eq _ _)) (.ex (.ex _))))
  | .not (.ex (.and (.eq _ _) (.eq _ _))) | .not (.ex (.and (.eq _ _) (.not _))) | .not (.ex (.and (.eq _ _) (.and _ _)))
  | .not (.ex (.and (.eq _ _) (.ex (.not _)))) | .not (.ex (.and (.eq _ _) (.ex (.and _ _)))) | .not (.ex (.and (.eq _ _) (.ex (.ex _)))) =>
    trivial

def notExAndExEqWitnessDecider : Decider :=
  ⟨verdictNotExAndExEqWitness, verdictNotExAndExEqWitness_sound⟩

/-! ## Decider 23: `forall2ExSymInstDecider` (`∀y1.∀y2.∃y3. a=b` via symbolic `(y1, y2)` inst) -/

private theorem eval_mod_congr {d : Nat} (m : Nat) (env1 env2 : Fin (d + 1) → Nat)
    (h : ∀ i, env1 i % m = env2 i % m) (t : Term d) :
    t.eval env1 % m = t.eval env2 % m := by
  induction t with
  | zero => rfl
  | var i => exact h i
  | succ t ih => simp only [Term.eval]; rw [Nat.add_mod, ih, ← Nat.add_mod]
  | add a b iha ihb => simp only [Term.eval]; rw [Nat.add_mod, iha, ihb, ← Nat.add_mod]
  | mul a b iha ihb => simp only [Term.eval]; rw [Nat.mul_mod, iha, ihb, ← Nat.mul_mod]

private def allModPair (m : Nat) (p : Nat → Nat → Bool) : Bool :=
  (List.range m).all fun i => (List.range m).all fun j => p i j

private theorem allModPair_sound (m : Nat) (p : Nat → Nat → Bool)
    (h : allModPair m p = true) (a b : Nat) (ha : a < m) (hb : b < m) : p a b = true := by
  simp only [allModPair, List.all_eq_true, List.mem_range] at h
  exact h a ha b hb

private def isUnsatY3X (a b : Term 3) : Bool :=
  polyStrictNeq (by omega) a b ||
  polyQuadSandwichPoly (by omega) 0 a b ||
  (polyStrictNeq (by omega) (substVar 0 .zero a) (substVar 0 .zero b) &&
   polyStrictNeq (by omega) (substVar 0 (.succ (.var 0)) a) (substVar 0 (.succ (.var 0)) b)) ||
  (!mentionsVar 1 a && !mentionsVar 2 a && !mentionsVar 1 b && !mentionsVar 2 b &&
   ([2, 3, 4] : List Nat).any fun m =>
     allModPair m fun y3 x =>
       let env : Fin 4 → Nat := extendEnv y3 (extendEnv 0 (extendEnv 0 (fun _ => x)))
       a.eval env % m != b.eval env % m)

private theorem isUnsatY3X_sound (a b : Term 3) (h : isUnsatY3X a b = true)
    (env : Fin 4 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isUnsatY3X, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((hp | hq) | ⟨h0, hs⟩) | ⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hmod⟩
  · exact polyStrictNeq_sound (by omega) a b hp env
  · exact polyQuadSandwichPoly_sound (by omega) 0 a b hq env
  · cases hy : env 0 with
    | zero =>
      have hne := polyStrictNeq_sound (by omega) _ _ h0 env
      have hrep : env 0 = (.zero : Term 3).eval env := hy
      rw [eval_substVar 0 .zero env hrep, eval_substVar 0 .zero env hrep] at hne
      exact hne
    | succ k =>
      let env' : Fin 4 → Nat := fun i => if i == 0 then k else env i
      have hne := polyStrictNeq_sound (by omega) _ _ hs env'
      have hfun : (fun i => if i = 0 then (Term.succ (.var 0)).eval env' else env' i) = env := by
        funext i; by_cases hi : i = 0
        · subst hi; simp [Term.eval, env', hy]
        · simp [hi, env']
      rw [eval_substVar_upd 0 (Term.succ (.var 0)) env' a,
          eval_substVar_upd 0 (Term.succ (.var 0)) env' b, hfun] at hne
      exact hne
  · simp only [Bool.not_eq_true'] at ha1 ha2 hb1 hb2
    simp only [List.any_eq_true] at hmod
    obtain ⟨m, hm_mem, hall⟩ := hmod
    have hm_pos : 0 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl | rfl <;> omega
    let env0 : Fin 4 → Nat := extendEnv (env 0) (extendEnv 0 (extendEnv 0 (fun _ => env 3)))
    let envM : Fin 4 → Nat := extendEnv (env 0 % m) (extendEnv 0 (extendEnv 0 (fun _ => env 3 % m)))
    have indep : ∀ t : Term 3, mentionsVar 1 t = false → mentionsVar 2 t = false →
        t.eval env = t.eval env0 := by
      intro t m1 m2
      have s1 := eval_indep_of_not_mentions 1 t m1 env
        (extendEnv (env 0) (extendEnv 0 (extendEnv (env 2) (fun _ => env 3))))
        (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl)
      have s2 := eval_indep_of_not_mentions 2 t m2
        (extendEnv (env 0) (extendEnv 0 (extendEnv (env 2) (fun _ => env 3)))) env0
        (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => rfl | 2 => exact absurd rfl hne | 3 => rfl)
      exact s1.trans s2
    have hcongr : ∀ i : Fin 4, env0 i % m = envM i % m := by
      intro ⟨i, hi⟩
      match i with
      | 0 => simp [env0, envM, extendEnv]
      | 1 => simp [env0, envM, extendEnv]
      | 2 => simp [env0, envM, extendEnv]
      | 3 => simp [env0, envM, extendEnv]
    have hne_mod := allModPair_sound m _ hall (env 0 % m) (env 3 % m)
      (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos)
    simp only [bne_iff_ne, ne_eq] at hne_mod
    intro heq
    have ha_eq : a.eval env % m = a.eval envM % m := by
      rw [indep a ha1 ha2]; exact eval_mod_congr m env0 envM hcongr a
    have hb_eq : b.eval env % m = b.eval envM % m := by
      rw [indep b hb1 hb2]; exact eval_mod_congr m env0 envM hcongr b
    exact hne_mod (by rw [← ha_eq, ← hb_eq, heq])

private def symY1Y2Pairs : List (Term 3 × Term 3) :=
  let x : Term 3 := .var 3
  let x3 : Term 3 := .add x (.add x x)
  [ (.zero, .zero), (.succ .zero, .zero), (.zero, .succ .zero)
  , (.succ x, .zero), (.zero, .succ x)
  , (.succ (.succ x), .zero), (.succ (.succ (.succ x)), .zero)
  , (.zero, .succ (.succ (.succ x)))
  , (.succ .zero, x), (x, .succ .zero)
  , (.succ x, .succ .zero), (.succ x, .succ (.succ .zero))
  , (.succ (.succ (.succ x)), .succ .zero), (.succ .zero, .succ (.succ (.succ x)))
  , (.succ (.succ x3), .succ .zero), (.succ .zero, .succ (.succ x3))
  , (.succ (.succ .zero), x3), (x3, .succ (.succ .zero))
  , (.succ x, .succ x), (x, .succ x), (.succ x, x) ]

private def verdictForall2ExSymInst : Formula 0 → Verdict
  | .not (.ex (.ex (.not (.ex (.eq a b))))) =>
    if symY1Y2Pairs.any (fun (t1, t2) =>
         let a' := substVar 1 t2 (substVar 2 t1 a)
         let b' := substVar 1 t2 (substVar 2 t1 b)
         isUnsatY3X a' b') then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictForall2ExSymInst_sound (φ : Formula 0) :
    (verdictForall2ExSymInst φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictForall2ExSymInst]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨⟨t1, t2⟩, hmem, hunsat⟩ := h
      have hdep : ∀ p ∈ symY1Y2Pairs,
          mentionsVar 0 p.1 = false ∧ mentionsVar 1 p.1 = false ∧ mentionsVar 2 p.1 = false ∧
          mentionsVar 0 p.2 = false ∧ mentionsVar 1 p.2 = false ∧ mentionsVar 2 p.2 = false := by
        intro p hp
        simp only [symY1Y2Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      have ⟨m10, m11, m12, m20, m21, m22⟩ := hdep (t1, t2) hmem
      intro x hall
      let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv 0 (extendEnv 0 (fun _ => x)))
      let y1v := t1.eval env0
      let y2v := t2.eval env0
      apply hall
      refine ⟨y1v, y2v, fun ⟨y3, heq⟩ => ?_⟩
      let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2v (extendEnv y1v (fun _ => x)))
      have indep : ∀ t : Term 3, mentionsVar 0 t = false → mentionsVar 1 t = false → mentionsVar 2 t = false →
          t.eval env = t.eval env0 := by
        intro t h0 h1 h2
        have s1 := eval_indep_of_not_mentions 0 t h0 env
          (extendEnv 0 (extendEnv y2v (extendEnv y1v (fun _ => x))))
          (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl | 2 => rfl | 3 => rfl)
        have s2 := eval_indep_of_not_mentions 1 t h1
          (extendEnv 0 (extendEnv y2v (extendEnv y1v (fun _ => x))))
          (extendEnv 0 (extendEnv 0 (extendEnv y1v (fun _ => x))))
          (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => exact absurd rfl hne | 2 => rfl | 3 => rfl)
        have s3 := eval_indep_of_not_mentions 2 t h2
          (extendEnv 0 (extendEnv 0 (extendEnv y1v (fun _ => x)))) env0
          (fun ⟨i, _⟩ hne => by match i with | 0 => rfl | 1 => rfl | 2 => exact absurd rfl hne | 3 => rfl)
        exact (s1.trans s2).trans s3
      have hrep1 : env 2 = t1.eval env := by simp only [env, extendEnv, y1v]; exact (indep t1 m10 m11 m12).symm
      have hrep2 : env 1 = t2.eval env := by simp only [env, extendEnv, y2v]; exact (indep t2 m20 m21 m22).symm
      have hne := isUnsatY3X_sound _ _ hunsat env
      rw [eval_substVar 1 t2 env hrep2, eval_substVar 1 t2 env hrep2,
          eval_substVar 2 t1 env hrep1, eval_substVar 2 t1 env hrep1] at hne
      exact hne heq
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.not _))))) | .not (.ex (.ex (.not (.ex (.and _ _))))) | .not (.ex (.ex (.not (.ex (.ex _))))) =>
    trivial

def forall2ExSymInstDecider : Decider :=
  ⟨verdictForall2ExSymInst, verdictForall2ExSymInst_sound⟩

/-! ## Decider 24: `exConjTripleAndMulSplitDecider` (triple conj + upgraded pair subst + `u = u*v` split) -/

private def allModTriple (m : Nat) (p : Nat → Nat → Nat → Bool) : Bool :=
  (List.range m).all fun i => (List.range m).all fun j => (List.range m).all fun k => p i j k

private theorem allModTriple_sound (m : Nat) (p : Nat → Nat → Nat → Bool)
    (h : allModTriple m p = true) (a b c : Nat) (ha : a < m) (hb : b < m) (hc : c < m) :
    p a b c = true := by
  simp only [allModTriple, List.all_eq_true, List.mem_range] at h
  exact h a ha b hb c hc

private def isEqUnsat2Strong (a b : Term 2) : Bool :=
  polyStrictNeq (by omega) a b ||
  polyQuadSandwich (by omega) 0 a b ||
  polyQuadSandwich (by omega) 1 a b ||
  (polyStrictNeq (by omega) (substVar 2 .zero a) (substVar 2 .zero b) &&
   polyStrictNeq (by omega) (substVar 2 (.succ (.var 2)) a) (substVar 2 (.succ (.var 2)) b)) ||
  ([2, 3, 4] : List Nat).any fun m =>
    allModTriple m fun y2 y1 x =>
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
      a.eval env % m != b.eval env % m

private theorem isEqUnsat2Strong_sound (a b : Term 2) (h : isEqUnsat2Strong a b = true)
    (env : Fin 3 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isEqUnsat2Strong, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((hp | hq0) | hq1) | ⟨h0, hs⟩) | hmod
  · exact polyStrictNeq_sound (by omega) a b hp env
  · exact polyQuadSandwich_sound (by omega) 0 a b hq0 env
  · exact polyQuadSandwich_sound (by omega) 1 a b hq1 env
  · cases hx : env 2 with
    | zero =>
      have hne := polyStrictNeq_sound (by omega) _ _ h0 env
      have hrep : env 2 = (.zero : Term 2).eval env := hx
      rw [eval_substVar 2 .zero env hrep, eval_substVar 2 .zero env hrep] at hne
      exact hne
    | succ k =>
      let env' : Fin 3 → Nat := fun i => if i == 2 then k else env i
      have hne := polyStrictNeq_sound (by omega) _ _ hs env'
      have hfun : (fun i => if i = 2 then (Term.succ (.var 2)).eval env' else env' i) = env := by
        funext i; by_cases hi : i = 2
        · subst hi; simp [Term.eval, env', hx]
        · simp [hi, env']
      rw [eval_substVar_upd 2 (Term.succ (.var 2)) env' a,
          eval_substVar_upd 2 (Term.succ (.var 2)) env' b, hfun] at hne
      exact hne
  · simp only [List.any_eq_true] at hmod
    obtain ⟨m, hm_mem, hall⟩ := hmod
    have hm_pos : 0 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl | rfl <;> omega
    let envM : Fin 3 → Nat := extendEnv (env 0 % m) (extendEnv (env 1 % m) (fun _ => env 2 % m))
    have hcongr : ∀ i : Fin 3, env i % m = envM i % m := by
      intro ⟨i, _⟩
      match i with
      | 0 => simp [envM, extendEnv]
      | 1 => simp [envM, extendEnv]
      | 2 => simp [envM, extendEnv]
    have hne_mod := allModTriple_sound m _ hall (env 0 % m) (env 1 % m) (env 2 % m)
      (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos)
    simp only [bne_iff_ne, ne_eq] at hne_mod
    intro heq
    exact hne_mod (by rw [← eval_mod_congr m env envM hcongr a, ← eval_mod_congr m env envM hcongr b, heq])

private def trySubstPair2Strong (a1 b1 a2 b2 : Term 2) : Bool :=
  let oneDir (u v : Term 2) : Bool :=
    match u with
    | .var i => isEqUnsat2Strong (substVar i v a2) (substVar i v b2)
    | _ => false
  oneDir a1 b1 || oneDir b1 a1

private theorem trySubstPair2Strong_sound (a1 b1 a2 b2 : Term 2) (h : trySubstPair2Strong a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have helper : ∀ u v : Term 2,
      (match u with | .var i => isEqUnsat2Strong (substVar i v a2) (substVar i v b2) | _ => false) = true →
      u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | var i =>
      have hne := isEqUnsat2Strong_sound _ _ hm env
      rw [eval_substVar i v env huv, eval_substVar i v env huv] at hne
      exact hne h2
    | zero | succ _ | add _ _ | mul _ _ => simp at hm
  simp only [trySubstPair2Strong, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact helper a1 b1 hl h1
  · exact helper b1 a1 hr h1.symm

private def pairRefute2 (a1 b1 a2 b2 : Term 2) : Bool :=
  trySubstPair2Strong a1 b1 a2 b2 || trySubstPair2Strong a2 b2 a1 b1 ||
  tryCancelAddZero2 a1 b1 a2 b2 || tryCancelAddZero2 a2 b2 a1 b1

private theorem pairRefute2_sound (a1 b1 a2 b2 : Term 2) (h : pairRefute2 a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  simp only [pairRefute2, Bool.or_eq_true] at h
  rcases h with ((h1' | h2') | h3') | h4'
  · exact trySubstPair2Strong_sound a1 b1 a2 b2 h1' env h1 h2
  · exact trySubstPair2Strong_sound a2 b2 a1 b1 h2' env h2 h1
  · exact tryCancelAddZero2_sound a1 b1 a2 b2 h3' env h1 h2
  · exact tryCancelAddZero2_sound a2 b2 a1 b1 h4' env h2 h1

private def isEqUnsat1Strong (a b : Term 1) : Bool :=
  polyStrictNeq (by omega) a b ||
  ([2, 3, 4] : List Nat).any fun m =>
    allModPair m fun y1 x =>
      let env : Fin 2 → Nat := extendEnv y1 (fun _ => x)
      a.eval env % m != b.eval env % m

private theorem isEqUnsat1Strong_sound (a b : Term 1) (h : isEqUnsat1Strong a b = true)
    (env : Fin 2 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isEqUnsat1Strong, Bool.or_eq_true] at h
  rcases h with hp | hmod
  · exact polyStrictNeq_sound (by omega) a b hp env
  · simp only [List.any_eq_true] at hmod
    obtain ⟨m, hm_mem, hall⟩ := hmod
    have hm_pos : 0 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl | rfl <;> omega
    let envM : Fin 2 → Nat := extendEnv (env 0 % m) (fun _ => env 1 % m)
    have hcongr : ∀ i : Fin 2, env i % m = envM i % m := by
      intro ⟨i, _⟩
      match i with
      | 0 => simp [envM, extendEnv]
      | 1 => simp [envM, extendEnv]
    have hne_mod := allModPair_sound m _ hall (env 0 % m) (env 1 % m)
      (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos)
    simp only [bne_iff_ne, ne_eq] at hne_mod
    intro heq
    exact hne_mod (by rw [← eval_mod_congr m env envM hcongr a, ← eval_mod_congr m env envM hcongr b, heq])

private def mulIdemSplit1 (a1 b1 a2 b2 : Term 1) : Bool :=
  let check (u v : Term 1) : Bool :=
    match u, v with
    | .var i, .mul (.var i1) (.var i2) =>
      ((i == i1) &&
       isEqUnsat1Strong (substVar i .zero a2) (substVar i .zero b2) &&
       isEqUnsat1Strong (substVar i2 (.succ .zero) a2) (substVar i2 (.succ .zero) b2)) ||
      ((i == i2) &&
       isEqUnsat1Strong (substVar i .zero a2) (substVar i .zero b2) &&
       isEqUnsat1Strong (substVar i1 (.succ .zero) a2) (substVar i1 (.succ .zero) b2))
    | _, _ => false
  check a1 b1 || check b1 a1

private theorem nat_eq_mul_zero_or_one (a b : Nat) (h : a = a * b) : a = 0 ∨ b = 1 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    cases b with
    | zero => simp at h
    | succ m =>
      cases m with
      | zero => rfl
      | succ r =>
        have h1 : (k + 1) * (r + 1 + 1) = (k + 1) * r + (k + 1) + (k + 1) := by
          rw [Nat.mul_succ, Nat.mul_succ]
        omega

private theorem mulIdemSplit1_sound (a1 b1 a2 b2 : Term 1) (h : mulIdemSplit1 a1 b1 a2 b2 = true)
    (env : Fin 2 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have helper : ∀ u v : Term 1,
      (match u, v with
       | .var i, .mul (.var i1) (.var i2) =>
         ((i == i1) &&
          isEqUnsat1Strong (substVar i .zero a2) (substVar i .zero b2) &&
          isEqUnsat1Strong (substVar i2 (.succ .zero) a2) (substVar i2 (.succ .zero) b2)) ||
         ((i == i2) &&
          isEqUnsat1Strong (substVar i .zero a2) (substVar i .zero b2) &&
          isEqUnsat1Strong (substVar i1 (.succ .zero) a2) (substVar i1 (.succ .zero) b2))
       | _, _ => false) = true → u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | var i =>
      cases v with
      | mul v1 v2 =>
        cases v1 with
        | var i1 =>
          cases v2 with
          | var i2 =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
            simp only [Term.eval] at huv
            rcases hm with ⟨⟨rfl, hu0⟩, hu1⟩ | ⟨⟨rfl, hu0⟩, hu1⟩
            · rcases nat_eq_mul_zero_or_one (env i) (env i2) huv with h0 | h1'
              · have hne := isEqUnsat1Strong_sound _ _ hu0 env
                rw [eval_substVar i .zero env h0, eval_substVar i .zero env h0] at hne
                exact hne h2
              · have hne := isEqUnsat1Strong_sound _ _ hu1 env
                have hrep : env i2 = (.succ .zero : Term 1).eval env := h1'
                rw [eval_substVar i2 (.succ .zero) env hrep, eval_substVar i2 (.succ .zero) env hrep] at hne
                exact hne h2
            · rw [Nat.mul_comm] at huv
              rcases nat_eq_mul_zero_or_one (env i) (env i1) huv with h0 | h1'
              · have hne := isEqUnsat1Strong_sound _ _ hu0 env
                rw [eval_substVar i .zero env h0, eval_substVar i .zero env h0] at hne
                exact hne h2
              · have hne := isEqUnsat1Strong_sound _ _ hu1 env
                have hrep : env i1 = (.succ .zero : Term 1).eval env := h1'
                rw [eval_substVar i1 (.succ .zero) env hrep, eval_substVar i1 (.succ .zero) env hrep] at hne
                exact hne h2
          | zero | succ _ | add _ _ | mul _ _ => simp at hm
        | zero | succ _ | add _ _ | mul _ _ => simp at hm
      | zero | var _ | succ _ | add _ _ => simp at hm
    | zero | succ _ | add _ _ | mul _ _ => simp at hm
  simp only [mulIdemSplit1, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact helper a1 b1 hl h1
  · exact helper b1 a1 hr h1.symm

private def verdictExConjTripleAndMulSplit : Formula 0 → Verdict
  | .ex (.ex (.and (.eq a1 b1) (.and (.eq a2 b2) (.eq a3 b3)))) =>
    if pairRefute2 a1 b1 a2 b2 || pairRefute2 a1 b1 a3 b3 || pairRefute2 a2 b2 a3 b3 then .unsat
    else .unknown
  | .ex (.ex (.and (.and (.eq a1 b1) (.eq a2 b2)) (.eq a3 b3))) =>
    if pairRefute2 a1 b1 a2 b2 || pairRefute2 a1 b1 a3 b3 || pairRefute2 a2 b2 a3 b3 then .unsat
    else .unknown
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    if pairRefute2 a1 b1 a2 b2 then .unsat else .unknown
  | .ex (.and (.eq a1 b1) (.eq a2 b2)) =>
    if mulIdemSplit1 a1 b1 a2 b2 || mulIdemSplit1 a2 b2 a1 b1 then .unsat else .unknown
  | _ => .unknown

private theorem verdictExConjTripleAndMulSplit_sound (φ : Formula 0) :
    (verdictExConjTripleAndMulSplit φ).Holds φ := by
  match φ with
  | .ex (.ex (.and (.eq a1 b1) (.and (.eq a2 b2) (.eq a3 b3)))) =>
    simp only [verdictExConjTripleAndMulSplit]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, h1, h2, h3⟩
      rcases h with (h12 | h13) | h23
      · exact pairRefute2_sound a1 b1 a2 b2 h12 _ h1 h2
      · exact pairRefute2_sound a1 b1 a3 b3 h13 _ h1 h3
      · exact pairRefute2_sound a2 b2 a3 b3 h23 _ h2 h3
    · trivial
  | .ex (.ex (.and (.and (.eq a1 b1) (.eq a2 b2)) (.eq a3 b3))) =>
    simp only [verdictExConjTripleAndMulSplit]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, ⟨h1, h2⟩, h3⟩
      rcases h with (h12 | h13) | h23
      · exact pairRefute2_sound a1 b1 a2 b2 h12 _ h1 h2
      · exact pairRefute2_sound a1 b1 a3 b3 h13 _ h1 h3
      · exact pairRefute2_sound a2 b2 a3 b3 h23 _ h2 h3
    · trivial
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    simp only [verdictExConjTripleAndMulSplit]
    split
    · rename_i h
      intro x ⟨y1, y2, h1, h2⟩
      exact pairRefute2_sound a1 b1 a2 b2 h _ h1 h2
    · trivial
  | .ex (.and (.eq a1 b1) (.eq a2 b2)) =>
    simp only [verdictExConjTripleAndMulSplit]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, h1, h2⟩
      rcases h with hl | hr
      · exact mulIdemSplit1_sound a1 b1 a2 b2 hl _ h1 h2
      · exact mulIdemSplit1_sound a2 b2 a1 b1 hr _ h2 h1
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.and (.not _) _) | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.and (.eq _ _) (.not _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.and (.not _) _))) | .ex (.ex (.and (.eq _ _) (.and (.and _ _) _))) | .ex (.ex (.and (.eq _ _) (.and (.ex _) _)))
  | .ex (.ex (.and (.eq _ _) (.and (.eq _ _) (.not _)))) | .ex (.ex (.and (.eq _ _) (.and (.eq _ _) (.and _ _)))) | .ex (.ex (.and (.eq _ _) (.and (.eq _ _) (.ex _))))
  | .ex (.ex (.and (.and (.not _) _) _)) | .ex (.ex (.and (.and (.and _ _) _) _)) | .ex (.ex (.and (.and (.ex _) _) _))
  | .ex (.ex (.and (.and (.eq _ _) (.not _)) _)) | .ex (.ex (.and (.and (.eq _ _) (.and _ _)) _)) | .ex (.ex (.and (.and (.eq _ _) (.ex _)) _))
  | .ex (.ex (.and (.and (.eq _ _) (.eq _ _)) (.not _))) | .ex (.ex (.and (.and (.eq _ _) (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.and (.eq _ _) (.eq _ _)) (.ex _))) =>
    trivial

def exConjTripleAndMulSplitDecider : Decider :=
  ⟨verdictExConjTripleAndMulSplit, verdictExConjTripleAndMulSplit_sound⟩

/-! ## Decider 25: `forall1AndFirstBoundDecider` (`∀y1. (a1=b1 ∧ F)` → `.unsat` or `.allLe 0`) -/

private def verdictForall1AndFirstBound : Formula 0 → Verdict
  | .not (.ex (.not (.and (.eq a1 b1) _))) =>
    let a0 := substVar 0 .zero a1
    let b0 := substVar 0 .zero b1
    if polyStrictNeq (by omega) a0 b0 then .unsat
    else if polyStrictNeq (by omega) (substVar 1 (.succ (.var 1)) a0)
                                     (substVar 1 (.succ (.var 1)) b0) then .allLe 0
    else .unknown
  | _ => .unknown

private theorem verdictForall1AndFirstBound_sound (φ : Formula 0) :
    (verdictForall1AndFirstBound φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.and (.eq a1 b1) f2))) =>
    simp only [verdictForall1AndFirstBound]
    split
    · rename_i h
      intro x hall
      apply hall
      refine ⟨0, fun ⟨heq, _⟩ => ?_⟩
      let env : Fin 2 → Nat := extendEnv 0 (fun _ => x)
      have hne := polyStrictNeq_sound (by omega) _ _ h env
      have hrep : env 0 = (.zero : Term 1).eval env := rfl
      rw [eval_substVar 0 .zero env hrep, eval_substVar 0 .zero env hrep] at hne
      exact hne heq
    · split
      · rename_i h
        intro x hall
        cases x with
        | zero => omega
        | succ k =>
          exfalso
          apply hall
          refine ⟨0, fun ⟨heq, _⟩ => ?_⟩
          let env' : Fin 2 → Nat := extendEnv 0 (fun _ => k)
          let env : Fin 2 → Nat := extendEnv 0 (fun _ => k + 1)
          have hne := polyStrictNeq_sound (by omega) _ _ h env'
          have hfun : (fun i => if i = 1 then (Term.succ (.var 1)).eval env' else env' i) = env := by
            funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
          rw [eval_substVar_upd 1 (Term.succ (.var 1)) env',
              eval_substVar_upd 1 (Term.succ (.var 1)) env', hfun] at hne
          have hrep : env 0 = (.zero : Term 1).eval env := rfl
          rw [eval_substVar 0 .zero env hrep, eval_substVar 0 .zero env hrep] at hne
          exact hne heq
      · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.ex _)))
  | .not (.ex (.not (.and (.not _) _))) | .not (.ex (.not (.and (.and _ _) _))) | .not (.ex (.not (.and (.ex _) _))) =>
    trivial

def forall1AndFirstBoundDecider : Decider :=
  ⟨verdictForall1AndFirstBound, verdictForall1AndFirstBound_sound⟩

/-! ## Decider 26: `forall1Ex1NotAndDecider` (`∀y1. ∃y2. ¬(a1=b1 ∧ a2=b2)` → `.constTrue` or `.witness 1`) -/

private def verdictForall1Ex1NotAnd : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.not (.and (.eq a1 b1) (.eq a2 b2)))))) =>
    let rep : Term 2 := .succ (.add (.var 1) (.add (.var 2) (.mul (.var 1) (.var 2))))
    if polyStrictNeq (by omega) (substVar 0 rep a1) (substVar 0 rep b1) ||
       polyStrictNeq (by omega) (substVar 0 rep a2) (substVar 0 rep b2) then .constSat
    else
      let rep1 : Term 2 := .succ (.var 1)
      let a1_1 := substFreeConst 1 a1; let b1_1 := substFreeConst 1 b1
      let a2_1 := substFreeConst 1 a2; let b2_1 := substFreeConst 1 b2
      if polyStrictNeq (by omega) (substVar 0 rep1 a1_1) (substVar 0 rep1 b1_1) ||
         polyStrictNeq (by omega) (substVar 0 rep1 a2_1) (substVar 0 rep1 b2_1) then .witness 1
      else .unknown
  | _ => .unknown

private theorem verdictForall1Ex1NotAnd_sound (φ : Formula 0) :
    (verdictForall1Ex1NotAnd φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.not (.and (.eq a1 b1) (.eq a2 b2)))))) =>
    simp only [verdictForall1Ex1NotAnd]
    let rep : Term 2 := .succ (.add (.var 1) (.add (.var 2) (.mul (.var 1) (.var 2))))
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      have hsat_all : ∀ x, Sat (.not (.ex (.not (.ex (.not (.and (.eq a1 b1) (.eq a2 b2))))))) x := by
        intro x ⟨y1, hno⟩
        let y2v := rep.eval (extendEnv 0 (extendEnv y1 (fun _ => x)))
        let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1 (fun _ => x))
        have hrep : env 0 = rep.eval env := rfl
        refine hno ⟨y2v, fun ⟨heq1, heq2⟩ => ?_⟩
        rcases h with h1 | h2
        · have hne := polyStrictNeq_sound (by omega) _ _ h1 env
          rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne
          exact hne heq1
        · have hne := polyStrictNeq_sound (by omega) _ _ h2 env
          rw [eval_substVar 0 rep env hrep, eval_substVar 0 rep env hrep] at hne
          exact hne heq2
      intro x
      exact ⟨fun _ => hsat_all 0, fun _ => hsat_all x⟩
    · split
      · rename_i h1
        simp only [Bool.or_eq_true] at h1
        let rep1 : Term 2 := .succ (.var 1)
        intro ⟨y1, hno⟩
        let y2v := rep1.eval (extendEnv 0 (extendEnv y1 (fun _ => 1)))
        let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1 (fun _ => 1))
        have hrep : env 0 = rep1.eval env := rfl
        refine hno ⟨y2v, fun ⟨heq1, heq2⟩ => ?_⟩
        rcases h1 with ha | hb
        · have hne := polyStrictNeq_sound (by omega) _ _ ha env
          rw [eval_substVar 0 rep1 env hrep, eval_substVar 0 rep1 env hrep,
              eval_substFreeConst 1 env rfl, eval_substFreeConst 1 env rfl] at hne
          exact hne heq1
        · have hne := polyStrictNeq_sound (by omega) _ _ hb env
          rw [eval_substVar 0 rep1 env hrep, eval_substVar 0 rep1 env hrep,
              eval_substFreeConst 1 env rfl, eval_substFreeConst 1 env rfl] at hne
          exact hne heq2
      · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.eq _ _))))) | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.ex _)))))
  | .not (.ex (.not (.ex (.not (.and (.not _) _))))) | .not (.ex (.not (.ex (.not (.and (.and _ _) _))))) | .not (.ex (.not (.ex (.not (.and (.ex _) _)))))
  | .not (.ex (.not (.ex (.not (.and (.eq _ _) (.not _)))))) | .not (.ex (.not (.ex (.not (.and (.eq _ _) (.and _ _)))))) | .not (.ex (.not (.ex (.not (.and (.eq _ _) (.ex _)))))) =>
    trivial

def forall1Ex1NotAndDecider : Decider :=
  ⟨verdictForall1Ex1NotAnd, verdictForall1Ex1NotAnd_sound⟩

/-! ## Decider 27: `ex1Forall1AndUnsatDecider` (`∃y1. ∀y2. (a1=b1 ∧ a2=b2)` UNSAT) -/

private def pairRefute1 (a1 b1 a2 b2 : Term 1) : Bool :=
  let tryOne (u v p q : Term 1) : Bool :=
    match u with
    | .var i => isEqUnsat1Strong (substVar i v p) (substVar i v q)
    | _ => false
  isEqUnsat1Strong a1 b1 || isEqUnsat1Strong a2 b2 ||
  tryOne a1 b1 a2 b2 || tryOne b1 a1 a2 b2 ||
  tryOne a2 b2 a1 b1 || tryOne b2 a2 a1 b1

private theorem pairRefute1_sound (a1 b1 a2 b2 : Term 1) (h : pairRefute1 a1 b1 a2 b2 = true)
    (env : Fin 2 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have helper : ∀ u v p q : Term 1,
      (match u with | .var i => isEqUnsat1Strong (substVar i v p) (substVar i v q) | _ => false) = true →
      u.eval env = v.eval env → p.eval env = q.eval env → False := by
    intro u v p q hm huv hpq
    cases u with
    | var i =>
      have hne := isEqUnsat1Strong_sound _ _ hm env
      rw [eval_substVar i v env huv, eval_substVar i v env huv] at hne
      exact hne hpq
    | zero | succ _ | add _ _ | mul _ _ => simp at hm
  simp only [pairRefute1, Bool.or_eq_true] at h
  rcases h with ((((hu1 | hu2) | h12a) | h12b) | h21a) | h21b
  · exact isEqUnsat1Strong_sound _ _ hu1 env h1
  · exact isEqUnsat1Strong_sound _ _ hu2 env h2
  · exact helper a1 b1 a2 b2 h12a h1 h2
  · exact helper b1 a1 a2 b2 h12b h1.symm h2
  · exact helper a2 b2 a1 b1 h21a h2 h1
  · exact helper b2 a2 a1 b1 h21b h2.symm h1

private def verdictEx1Forall1AndUnsat : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.and (.eq a1 b1) (.eq a2 b2))))) =>
    let a1_0 := substVar 0 .zero a1; let b1_0 := substVar 0 .zero b1
    let a2_0 := substVar 0 .zero a2; let b2_0 := substVar 0 .zero b2
    let a1_1 := substVar 0 (.succ .zero) a1; let b1_1 := substVar 0 (.succ .zero) b1
    let a2_1 := substVar 0 (.succ .zero) a2; let b2_1 := substVar 0 (.succ .zero) b2
    if isEqUnsat2Strong a1_0 b1_0 || isEqUnsat2Strong a2_0 b2_0 ||
       isEqUnsat2Strong a1_1 b1_1 || isEqUnsat2Strong a2_1 b2_1 ||
       pairRefute2 a1_0 b1_0 a2_0 b2_0 ||
       pairRefute2 a1_1 b1_1 a2_1 b2_1 ||
       pairRefute2 a1_0 b1_0 a1_1 b1_1 ||
       pairRefute2 a2_0 b2_0 a2_1 b2_1 ||
       pairRefute2 a1_0 b1_0 a2_1 b2_1 ||
       pairRefute2 a2_0 b2_0 a1_1 b1_1 then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictEx1Forall1AndUnsat_sound (φ : Formula 0) :
    (verdictEx1Forall1AndUnsat φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.and (.eq a1 b1) (.eq a2 b2))))) =>
    simp only [verdictEx1Forall1AndUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, hall⟩
      let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv y1 (fun _ => x))
      let env1 : Fin 3 → Nat := extendEnv 1 (extendEnv y1 (fun _ => x))
      have h0 : a1.eval env0 = b1.eval env0 ∧ a2.eval env0 = b2.eval env0 :=
        Classical.byContradiction fun hne => hall ⟨0, hne⟩
      have h1 : a1.eval env1 = b1.eval env1 ∧ a2.eval env1 = b2.eval env1 :=
        Classical.byContradiction fun hne => hall ⟨1, hne⟩
      have eval0 : ∀ t : Term 2, (substVar 0 .zero t).eval env0 = t.eval env0 := fun t =>
        eval_substVar 0 .zero env0 rfl t
      have eval1 : ∀ t : Term 2, (substVar 0 (.succ .zero) t).eval env0 = t.eval env1 := fun t => by
        rw [eval_substVar_upd 0 (.succ .zero) env0 t]
        have hf : (fun i => if i = 0 then (Term.succ .zero : Term 2).eval env0 else env0 i) = env1 := by
          funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hf]
      have e10 : (substVar 0 .zero a1).eval env0 = (substVar 0 .zero b1).eval env0 := by
        rw [eval0, eval0]; exact h0.1
      have e20 : (substVar 0 .zero a2).eval env0 = (substVar 0 .zero b2).eval env0 := by
        rw [eval0, eval0]; exact h0.2
      have e11 : (substVar 0 (.succ .zero) a1).eval env0 = (substVar 0 (.succ .zero) b1).eval env0 := by
        rw [eval1, eval1]; exact h1.1
      have e21 : (substVar 0 (.succ .zero) a2).eval env0 = (substVar 0 (.succ .zero) b2).eval env0 := by
        rw [eval1, eval1]; exact h1.2
      rcases h with (((((((((u1 | u2) | u3) | u4) | p1) | p2) | p3) | p4) | p5) | p6)
      · exact isEqUnsat2Strong_sound _ _ u1 env0 e10
      · exact isEqUnsat2Strong_sound _ _ u2 env0 e20
      · exact isEqUnsat2Strong_sound _ _ u3 env0 e11
      · exact isEqUnsat2Strong_sound _ _ u4 env0 e21
      · exact pairRefute2_sound _ _ _ _ p1 env0 e10 e20
      · exact pairRefute2_sound _ _ _ _ p2 env0 e11 e21
      · exact pairRefute2_sound _ _ _ _ p3 env0 e10 e11
      · exact pairRefute2_sound _ _ _ _ p4 env0 e20 e21
      · exact pairRefute2_sound _ _ _ _ p5 env0 e10 e21
      · exact pairRefute2_sound _ _ _ _ p6 env0 e20 e11
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.ex _))))
  | .ex (.not (.ex (.not (.and (.not _) _)))) | .ex (.not (.ex (.not (.and (.and _ _) _)))) | .ex (.not (.ex (.not (.and (.ex _) _))))
  | .ex (.not (.ex (.not (.and (.eq _ _) (.not _))))) | .ex (.not (.ex (.not (.and (.eq _ _) (.and _ _))))) | .ex (.not (.ex (.not (.and (.eq _ _) (.ex _))))) =>
    trivial

def ex1Forall1AndUnsatDecider : Decider :=
  ⟨verdictEx1Forall1AndUnsat, verdictEx1Forall1AndUnsat_sound⟩

/-! ## Decider 28: `exNotEqEqForceUnsatDecider` (`∃(y1.)(y2.) ¬(a1=b1) ∧ a2=b2` forced-var UNSAT) -/

private def forcesVarZero {d : Nat} (hd : d ≤ 3) (i : Fin (d + 1)) (a b : Term d) : Bool :=
  polyStrictNeq hd (substVar i (.succ (.var i)) a) (substVar i (.succ (.var i)) b)

private theorem forcesVarZero_sound {d : Nat} (hd : d ≤ 3) (i : Fin (d + 1)) (a b : Term d)
    (h : forcesVarZero hd i a b = true) (env : Fin (d + 1) → Nat) (heq : a.eval env = b.eval env) :
    env i = 0 := by
  cases hv : env i with
  | zero => rfl
  | succ k =>
    exfalso
    let env' : Fin (d + 1) → Nat := fun j => if j == i then k else env j
    have hne := polyStrictNeq_sound hd _ _ h env'
    have hfun : (fun j => if j = i then (Term.succ (.var i)).eval env' else env' j) = env := by
      funext j; by_cases hj : j = i
      · subst hj; simp [Term.eval, env', hv]
      · simp [hj, env']
    rw [eval_substVar_upd i (Term.succ (.var i)) env' a,
        eval_substVar_upd i (Term.succ (.var i)) env' b, hfun] at hne
    exact hne heq

private def checkNotEqForcedZero {d : Nat} (hd : d ≤ 3) (i : Fin (d + 1)) (a1 b1 a2 b2 : Term d) : Bool :=
  forcesVarZero hd i a2 b2 &&
  polyIdentEq hd (substVar i .zero a1) (substVar i .zero b1)

private theorem checkNotEqForcedZero_sound {d : Nat} (hd : d ≤ 3) (i : Fin (d + 1))
    (a1 b1 a2 b2 : Term d) (h : checkNotEqForcedZero hd i a1 b1 a2 b2 = true)
    (env : Fin (d + 1) → Nat) (hne1 : a1.eval env ≠ b1.eval env) (heq2 : a2.eval env = b2.eval env) :
    False := by
  simp only [checkNotEqForcedZero, Bool.and_eq_true] at h
  have hi0 : env i = (.zero : Term d).eval env := forcesVarZero_sound hd i a2 b2 h.1 env heq2
  have hid := polyIdentEq_sound hd _ _ h.2 env
  rw [eval_substVar i .zero env hi0, eval_substVar i .zero env hi0] at hid
  exact hne1 hid

private def verdictExNotEqEqForceUnsat : Formula 0 → Verdict
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) =>
    if checkNotEqForcedZero (by omega) 0 a1 b1 a2 b2 ||
       checkNotEqForcedZero (by omega) 1 a1 b1 a2 b2 ||
       checkNotEqForcedZero (by omega) 2 a1 b1 a2 b2 then .unsat else .unknown
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) =>
    if checkNotEqForcedZero (by omega) 0 a1 b1 a2 b2 ||
       checkNotEqForcedZero (by omega) 1 a1 b1 a2 b2 ||
       checkNotEqForcedZero (by omega) 2 a1 b1 a2 b2 then .unsat else .unknown
  | .ex (.and (.not (.eq a1 b1)) (.eq a2 b2)) =>
    if checkNotEqForcedZero (by omega) 0 a1 b1 a2 b2 ||
       checkNotEqForcedZero (by omega) 1 a1 b1 a2 b2 then .unsat else .unknown
  | .ex (.and (.eq a2 b2) (.not (.eq a1 b1))) =>
    if checkNotEqForcedZero (by omega) 0 a1 b1 a2 b2 ||
       checkNotEqForcedZero (by omega) 1 a1 b1 a2 b2 then .unsat else .unknown
  | _ => .unknown

private theorem verdictExNotEqEqForceUnsat_sound (φ : Formula 0) :
    (verdictExNotEqEqForceUnsat φ).Holds φ := by
  match φ with
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) =>
    simp only [verdictExNotEqEqForceUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, hne1, heq2⟩
      rcases h with (h0 | h1) | h2
      · exact checkNotEqForcedZero_sound (by omega) 0 a1 b1 a2 b2 h0 _ hne1 heq2
      · exact checkNotEqForcedZero_sound (by omega) 1 a1 b1 a2 b2 h1 _ hne1 heq2
      · exact checkNotEqForcedZero_sound (by omega) 2 a1 b1 a2 b2 h2 _ hne1 heq2
    · trivial
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) =>
    simp only [verdictExNotEqEqForceUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, heq2, hne1⟩
      rcases h with (h0 | h1) | h2
      · exact checkNotEqForcedZero_sound (by omega) 0 a1 b1 a2 b2 h0 _ hne1 heq2
      · exact checkNotEqForcedZero_sound (by omega) 1 a1 b1 a2 b2 h1 _ hne1 heq2
      · exact checkNotEqForcedZero_sound (by omega) 2 a1 b1 a2 b2 h2 _ hne1 heq2
    · trivial
  | .ex (.and (.not (.eq a1 b1)) (.eq a2 b2)) =>
    simp only [verdictExNotEqEqForceUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, hne1, heq2⟩
      rcases h with h0 | h1
      · exact checkNotEqForcedZero_sound (by omega) 0 a1 b1 a2 b2 h0 _ hne1 heq2
      · exact checkNotEqForcedZero_sound (by omega) 1 a1 b1 a2 b2 h1 _ hne1 heq2
    · trivial
  | .ex (.and (.eq a2 b2) (.not (.eq a1 b1))) =>
    simp only [verdictExNotEqEqForceUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, heq2, hne1⟩
      rcases h with h0 | h1
      · exact checkNotEqForcedZero_sound (by omega) 0 a1 b1 a2 b2 h0 _ hne1 heq2
      · exact checkNotEqForcedZero_sound (by omega) 1 a1 b1 a2 b2 h1 _ hne1 heq2
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.and (.not (.not _)) _) | .ex (.and (.not (.and _ _)) _) | .ex (.and (.not (.ex _)) _)
  | .ex (.and (.not (.eq _ _)) (.not _)) | .ex (.and (.not (.eq _ _)) (.and _ _)) | .ex (.and (.not (.eq _ _)) (.ex _))
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.and (.eq _ _) (.not (.not _))) | .ex (.and (.eq _ _) (.not (.and _ _))) | .ex (.and (.eq _ _) (.not (.ex _)))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.not (.not _)) _)) | .ex (.ex (.and (.not (.and _ _)) _)) | .ex (.ex (.and (.not (.ex _)) _))
  | .ex (.ex (.and (.not (.eq _ _)) (.not _))) | .ex (.ex (.and (.not (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.eq _ _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.not (.not _)))) | .ex (.ex (.and (.eq _ _) (.not (.and _ _)))) | .ex (.ex (.and (.eq _ _) (.not (.ex _)))) =>
    trivial

def exNotEqEqForceUnsatDecider : Decider :=
  ⟨verdictExNotEqEqForceUnsat, verdictExNotEqEqForceUnsat_sound⟩

/-! ## Decider 29: `notEx3EqSplitWitnessDecider` (`¬∃y1.∃y2.∃y3. a=b` witness via 2-var 0/S split) -/

private def isEqUnsat3Split (i j : Fin 4) (a b : Term 3) : Bool :=
  polyStrictNeq (by omega) (substVar i .zero a) (substVar i .zero b) &&
  let ai := substVar i (.succ (.var i)) a
  let bi := substVar i (.succ (.var i)) b
  polyStrictNeq (by omega) (substVar j .zero ai) (substVar j .zero bi) &&
  polyStrictNeq (by omega) (substVar j (.succ (.var j)) ai) (substVar j (.succ (.var j)) bi)

private theorem isEqUnsat3Split_sound (i j : Fin 4) (a b : Term 3)
    (h : isEqUnsat3Split i j a b = true) (env : Fin 4 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isEqUnsat3Split, Bool.and_eq_true] at h
  rcases h with ⟨h0, hs0, hss⟩
  by_cases hi0 : env i = 0
  · have hne := polyStrictNeq_sound (by omega) _ _ h0 env
    have hrep : env i = (.zero : Term 3).eval env := hi0
    rw [eval_substVar i .zero env hrep, eval_substVar i .zero env hrep] at hne
    exact hne
  · obtain ⟨ki, hi⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    let env1 : Fin 4 → Nat := fun k => if k == i then ki else env k
    have hfun1 : (fun k => if k = i then (Term.succ (.var i)).eval env1 else env1 k) = env := by
      funext k; by_cases hk : k = i
      · subst hk; simp [Term.eval, env1, hi]
      · simp [hk, env1]
    by_cases hj0 : env1 j = 0
    · have hne := polyStrictNeq_sound (by omega) _ _ hs0 env1
      have hrep : env1 j = (.zero : Term 3).eval env1 := hj0
      rw [eval_substVar j .zero env1 hrep, eval_substVar j .zero env1 hrep,
          eval_substVar_upd i (Term.succ (.var i)) env1 a,
          eval_substVar_upd i (Term.succ (.var i)) env1 b, hfun1] at hne
      exact hne
    · obtain ⟨kj, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      let env2 : Fin 4 → Nat := fun k => if k == j then kj else env1 k
      have hfun2 : (fun k => if k = j then (Term.succ (.var j)).eval env2 else env2 k) = env1 := by
        funext k; by_cases hk : k = j
        · subst hk; simp [Term.eval, env2, hj]
        · simp [hk, env2]
      have hne := polyStrictNeq_sound (by omega) _ _ hss env2
      rw [eval_substVar_upd j (Term.succ (.var j)) env2,
          eval_substVar_upd j (Term.succ (.var j)) env2, hfun2,
          eval_substVar_upd i (Term.succ (.var i)) env1 a,
          eval_substVar_upd i (Term.succ (.var i)) env1 b, hfun1] at hne
      exact hne

private def verdictNotEx3EqSplitWitness : Formula 0 → Verdict
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    verdictOfFindNat 4 fun c =>
      let ac := substFreeConst c a
      let bc := substFreeConst c b
      isEqUnsat3Split 0 1 ac bc || isEqUnsat3Split 0 2 ac bc || isEqUnsat3Split 1 2 ac bc
  | _ => .unknown

private theorem verdictNotEx3EqSplitWitness_sound (φ : Formula 0) :
    (verdictNotEx3EqSplitWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    simp only [verdictNotEx3EqSplitWitness]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, y2, y3, heq⟩
    simp only [Bool.or_eq_true] at hc
    let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => c)))
    have hne : (substFreeConst c a).eval env ≠ (substFreeConst c b).eval env := by
      rcases hc with (h01 | h02) | h12
      · exact isEqUnsat3Split_sound 0 1 _ _ h01 env
      · exact isEqUnsat3Split_sound 0 2 _ _ h02 env
      · exact isEqUnsat3Split_sound 1 2 _ _ h12 env
    rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
    exact hne heq
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.and _ _)))) | .not (.ex (.ex (.ex (.ex _)))) =>
    trivial

def notEx3EqSplitWitnessDecider : Decider :=
  ⟨verdictNotEx3EqSplitWitness, verdictNotEx3EqSplitWitness_sound⟩

/-! ## Decider 30: `notExExNotEqEqDecider` (`¬∃y1.∃y2. ¬(a1=b1) ∧ a2=b2` witness or UNSAT) -/

private def tryIsoNotEqEq (a1 b1 u v : Term 2) : Bool :=
  match u with
  | .var i =>
    if i != 2 && !mentionsVar i v then
      let other : Fin 3 := if i == 0 then 1 else 0
      let a1s := substVar i v a1; let b1s := substVar i v b1
      ([Term.succ .zero, Term.succ v] : List (Term 2)).any fun tOther =>
        !mentionsVar other tOther && !mentionsVar i tOther &&
        polyStrictNeq (by omega) (substVar other tOther a1s) (substVar other tOther b1s)
    else false
  | _ => false

private theorem tryIsoNotEqEq_sound (a1 b1 u v : Term 2) (hm : tryIsoNotEqEq a1 b1 u v = true) (x : Nat) :
    ∃ y1 y2, a1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
             b1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ∧
             u.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
             v.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  cases u with
  | var i =>
    simp only [tryIsoNotEqEq] at hm
    split at hm
    · rename_i hnv
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hnv
      rcases hnv with ⟨hne2, hnv⟩
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
      obtain ⟨tOther, _, ⟨hno, hni⟩, hne⟩ := hm
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
        let y1v := tOther.eval env0
        let env1 : Fin 3 → Nat := extendEnv 0 (extendEnv y1v (fun _ => x))
        let y2v := v.eval env1
        let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
        have hrep2 : env 0 = v.eval env := by
          simp only [env, extendEnv, y2v]
          exact eval_indep_of_not_mentions 0 v hnv env1 env
            (fun ⟨k, _⟩ hk => by match k with | 0 => exact absurd rfl hk | 1 => rfl | 2 => rfl)
        have hrep1 : env 1 = tOther.eval env := by
          simp only [env, extendEnv, y1v]
          have s1 := eval_indep_of_not_mentions 0 tOther hni env0
            (extendEnv y2v (extendEnv 0 (fun _ => x)))
            (fun ⟨k, _⟩ hk => by match k with | 0 => exact absurd rfl hk | 1 => rfl | 2 => rfl)
          have s2 := eval_indep_of_not_mentions 1 tOther hno
            (extendEnv y2v (extendEnv 0 (fun _ => x))) env
            (fun ⟨k, _⟩ hk => by match k with | 0 => rfl | 1 => exact absurd rfl hk | 2 => rfl)
          exact s1.trans s2
        refine ⟨y1v, y2v, ?_, hrep2⟩
        have hne' := polyStrictNeq_sound (by omega) _ _ hne env
        have h0eq : (⟨0, hiv⟩ : Fin 3) = 0 := rfl
        simp only [h0eq, beq_self_eq_true, ↓reduceIte] at hne'
        rw [eval_substVar 1 tOther env hrep1, eval_substVar 1 tOther env hrep1,
            eval_substVar 0 v env hrep2, eval_substVar 0 v env hrep2] at hne'
        exact hne'
      | 1 =>
        let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
        let y2v := tOther.eval env0
        let env1 : Fin 3 → Nat := extendEnv y2v (extendEnv 0 (fun _ => x))
        let y1v := v.eval env1
        let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
        have hrep1 : env 1 = v.eval env := by
          simp only [env, extendEnv, y1v]
          exact eval_indep_of_not_mentions 1 v hnv env1 env
            (fun ⟨k, _⟩ hk => by match k with | 0 => rfl | 1 => exact absurd rfl hk | 2 => rfl)
        have hrep2 : env 0 = tOther.eval env := by
          simp only [env, extendEnv, y2v]
          have s1 := eval_indep_of_not_mentions 0 tOther hno env0
            (extendEnv y2v (extendEnv 0 (fun _ => x)))
            (fun ⟨k, _⟩ hk => by match k with | 0 => exact absurd rfl hk | 1 => rfl | 2 => rfl)
          have s2 := eval_indep_of_not_mentions 1 tOther hni
            (extendEnv y2v (extendEnv 0 (fun _ => x))) env
            (fun ⟨k, _⟩ hk => by match k with | 0 => rfl | 1 => exact absurd rfl hk | 2 => rfl)
          exact s1.trans s2
        refine ⟨y1v, y2v, ?_, hrep1⟩
        have hne' := polyStrictNeq_sound (by omega) _ _ hne env
        have h1eq : (⟨1, hiv⟩ : Fin 3) = 1 := rfl
        have h10 : ((1 : Fin 3) == 0) = false := rfl
        simp only [h1eq, h10, Bool.false_eq_true, ↓reduceIte] at hne'
        rw [eval_substVar 0 tOther env hrep2, eval_substVar 0 tOther env hrep2,
            eval_substVar 1 v env hrep1, eval_substVar 1 v env hrep1] at hne'
        exact hne'
      | 2 => exact absurd rfl hne2
    · cases hm
  | zero | succ _ | add _ _ | mul _ _ => simp [tryIsoNotEqEq] at hm

private def verdictNotExExNotEqEq : Formula 0 → Verdict
  | .not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) =>
    let wit := findNat 4 fun c =>
      let a1c := substFreeConst c a1; let b1c := substFreeConst c b1
      let a2c := substFreeConst c a2; let b2c := substFreeConst c b2
      (forcesVarZero (by omega) 0 a2c b2c && polyIdentEq (by omega) (substVar 0 .zero a1c) (substVar 0 .zero b1c)) ||
      (forcesVarZero (by omega) 1 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c)) ||
      (forcesVar1To2 0 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c))
    match wit with
    | some c => .witness c
    | none =>
      if tryIsoNotEqEq a1 b1 a2 b2 || tryIsoNotEqEq a1 b1 b2 a2 then .unsat else .unknown
  | .not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) =>
    let wit := findNat 4 fun c =>
      let a1c := substFreeConst c a1; let b1c := substFreeConst c b1
      let a2c := substFreeConst c a2; let b2c := substFreeConst c b2
      (forcesVarZero (by omega) 0 a2c b2c && polyIdentEq (by omega) (substVar 0 .zero a1c) (substVar 0 .zero b1c)) ||
      (forcesVarZero (by omega) 1 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c)) ||
      (forcesVar1To2 0 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c))
    match wit with
    | some c => .witness c
    | none =>
      if tryIsoNotEqEq a1 b1 a2 b2 || tryIsoNotEqEq a1 b1 b2 a2 then .unsat else .unknown
  | _ => .unknown

private theorem verdictNotExExNotEqEq_sound (φ : Formula 0) :
    (verdictNotExExNotEqEq φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) =>
    simp only [verdictNotExExNotEqEq]
    cases hw : findNat 4 (fun c =>
      let a1c := substFreeConst c a1; let b1c := substFreeConst c b1
      let a2c := substFreeConst c a2; let b2c := substFreeConst c b2
      (forcesVarZero (by omega) 0 a2c b2c && polyIdentEq (by omega) (substVar 0 .zero a1c) (substVar 0 .zero b1c)) ||
      (forcesVarZero (by omega) 1 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c)) ||
      (forcesVar1To2 0 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c))) with
    | some c =>
      have hc := findNat_sound 4 _ c hw
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      intro ⟨y1, y2, hne1, heq2⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
      have heq2c : (substFreeConst c a2).eval env = (substFreeConst c b2).eval env := by
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl]; exact heq2
      have hne1c : (substFreeConst c a1).eval env ≠ (substFreeConst c b1).eval env := by
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl]; exact hne1
      rcases hc with (⟨hf0, hid0⟩ | ⟨hf1, hid1⟩) | ⟨hf1', hid1'⟩
      · have h0 : env 0 = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) 0 _ _ hf0 env heq2c
        have heq1c := polyIdentEq_sound (by omega) _ _ hid0 env
        rw [eval_substVar 0 .zero env h0, eval_substVar 0 .zero env h0] at heq1c
        exact hne1c heq1c
      · have h0 : env 1 = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) 1 _ _ hf1 env heq2c
        have heq1c := polyIdentEq_sound (by omega) _ _ hid1 env
        rw [eval_substVar 1 .zero env h0, eval_substVar 1 .zero env h0] at heq1c
        exact hne1c heq1c
      · have h0 : env 1 = (.zero : Term 2).eval env := forcesVar1To2_sound 0 _ _ hf1' env heq2c
        have heq1c := polyIdentEq_sound (by omega) _ _ hid1' env
        rw [eval_substVar 1 .zero env h0, eval_substVar 1 .zero env h0] at heq1c
        exact hne1c heq1c
    | none =>
      dsimp only
      split
      · rename_i hiso
        simp only [Bool.or_eq_true] at hiso
        intro x hnot
        rcases hiso with hl | hr
        · exact hnot (tryIsoNotEqEq_sound a1 b1 a2 b2 hl x)
        · obtain ⟨y1, y2, hne, heq⟩ := tryIsoNotEqEq_sound a1 b1 b2 a2 hr x
          exact hnot ⟨y1, y2, hne, heq.symm⟩
      · trivial
  | .not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) =>
    simp only [verdictNotExExNotEqEq]
    cases hw : findNat 4 (fun c =>
      let a1c := substFreeConst c a1; let b1c := substFreeConst c b1
      let a2c := substFreeConst c a2; let b2c := substFreeConst c b2
      (forcesVarZero (by omega) 0 a2c b2c && polyIdentEq (by omega) (substVar 0 .zero a1c) (substVar 0 .zero b1c)) ||
      (forcesVarZero (by omega) 1 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c)) ||
      (forcesVar1To2 0 a2c b2c && polyIdentEq (by omega) (substVar 1 .zero a1c) (substVar 1 .zero b1c))) with
    | some c =>
      have hc := findNat_sound 4 _ c hw
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      intro ⟨y1, y2, heq2, hne1⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
      have heq2c : (substFreeConst c a2).eval env = (substFreeConst c b2).eval env := by
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl]; exact heq2
      have hne1c : (substFreeConst c a1).eval env ≠ (substFreeConst c b1).eval env := by
        rw [eval_substFreeConst c env rfl, eval_substFreeConst c env rfl]; exact hne1
      rcases hc with (⟨hf0, hid0⟩ | ⟨hf1, hid1⟩) | ⟨hf1', hid1'⟩
      · have h0 : env 0 = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) 0 _ _ hf0 env heq2c
        have heq1c := polyIdentEq_sound (by omega) _ _ hid0 env
        rw [eval_substVar 0 .zero env h0, eval_substVar 0 .zero env h0] at heq1c
        exact hne1c heq1c
      · have h0 : env 1 = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) 1 _ _ hf1 env heq2c
        have heq1c := polyIdentEq_sound (by omega) _ _ hid1 env
        rw [eval_substVar 1 .zero env h0, eval_substVar 1 .zero env h0] at heq1c
        exact hne1c heq1c
      · have h0 : env 1 = (.zero : Term 2).eval env := forcesVar1To2_sound 0 _ _ hf1' env heq2c
        have heq1c := polyIdentEq_sound (by omega) _ _ hid1' env
        rw [eval_substVar 1 .zero env h0, eval_substVar 1 .zero env h0] at heq1c
        exact hne1c heq1c
    | none =>
      dsimp only
      split
      · rename_i hiso
        simp only [Bool.or_eq_true] at hiso
        intro x hnot
        rcases hiso with hl | hr
        · obtain ⟨y1, y2, hne, heq⟩ := tryIsoNotEqEq_sound a1 b1 a2 b2 hl x
          exact hnot ⟨y1, y2, heq, hne⟩
        · obtain ⟨y1, y2, hne, heq⟩ := tryIsoNotEqEq_sound a1 b1 b2 a2 hr x
          exact hnot ⟨y1, y2, heq.symm, hne⟩
      · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.and (.and _ _) _))) | .not (.ex (.ex (.and (.ex _) _)))
  | .not (.ex (.ex (.and (.eq _ _) (.eq _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.and _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.ex _))))
  | .not (.ex (.ex (.and (.eq _ _) (.not (.not _))))) | .not (.ex (.ex (.and (.eq _ _) (.not (.and _ _))))) | .not (.ex (.ex (.and (.eq _ _) (.not (.ex _)))))
  | .not (.ex (.ex (.and (.not (.not _)) _))) | .not (.ex (.ex (.and (.not (.and _ _)) _))) | .not (.ex (.ex (.and (.not (.ex _)) _)))
  | .not (.ex (.ex (.and (.not (.eq _ _)) (.not _)))) | .not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _)))) | .not (.ex (.ex (.and (.not (.eq _ _)) (.ex _)))) =>
    trivial

def notExExNotEqEqDecider : Decider :=
  ⟨verdictNotExExNotEqEq, verdictNotExExNotEqEq_sound⟩

/-! ## Decider 31: `notExEqCommonXFactorDecider` (`¬∃y1. x*S(y1) = x*rhs` UNSAT) -/

private def isCommonXFactorSat (a b : Term 1) : Bool :=
  let oneDir (u v : Term 1) : Bool :=
    match u, v with
    | .mul (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)), .mul (.var ⟨1, _⟩) rhs =>
      !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
    | .mul (.succ (.var ⟨0, _⟩)) (.var ⟨1, _⟩), .mul (.var ⟨1, _⟩) rhs =>
      !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
    | .mul (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)), .mul rhs (.var ⟨1, _⟩) =>
      !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
    | _, _ => false
  oneDir a b || oneDir b a

private theorem isCommonXFactorSat_sound (a b : Term 1) (h : isCommonXFactorSat a b = true) (x : Nat) :
    ∃ y1, a.eval (extendEnv y1 (fun _ => x)) = b.eval (extendEnv y1 (fun _ => x)) := by
  have helper : ∀ rhs : Term 1,
      mentionsVar 0 rhs = false →
      polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs) = true →
      ∃ y1, x * (y1 + 1) = x * rhs.eval (extendEnv y1 (fun _ => x)) := by
    intro rhs hnm hpos
    cases x with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      let r := rhs.eval (extendEnv 0 (fun _ => k + 1))
      have hr_pos : 0 < r := by
        let env' : Fin 2 → Nat := extendEnv 0 (fun _ => k)
        have hne := polyStrictNeq_sound (by omega) _ _ hpos env'
        rw [eval_substVar_upd 1 (Term.succ (.var 1)) env' rhs] at hne
        have hfun : (fun i => if i = 1 then (Term.succ (.var 1)).eval env' else env' i) =
                    extendEnv 0 (fun _ => k + 1) := by
          funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
        rw [hfun] at hne
        simp only [Term.eval] at hne
        omega
      refine ⟨r - 1, ?_⟩
      have hind := eval_indep_of_not_mentions 0 rhs hnm
        (extendEnv (r - 1) (fun _ => k + 1)) (extendEnv 0 (fun _ => k + 1))
        (fun ⟨i, _⟩ hne => by match i with | 0 => exact absurd rfl hne | 1 => rfl)
      rw [hind]
      change (k + 1) * (r - 1 + 1) = (k + 1) * r
      congr 1; omega
  have oneDir_sound : ∀ u v : Term 1,
      (match u, v with
       | .mul (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)), .mul (.var ⟨1, _⟩) rhs =>
         !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
       | .mul (.succ (.var ⟨0, _⟩)) (.var ⟨1, _⟩), .mul (.var ⟨1, _⟩) rhs =>
         !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
       | .mul (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)), .mul rhs (.var ⟨1, _⟩) =>
         !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
       | _, _ => false) = true →
      ∃ y1, u.eval (extendEnv y1 (fun _ => x)) = v.eval (extendEnv y1 (fun _ => x)) := by
    intro u v hm
    cases u with
    | mul u1 u2 =>
      cases v with
      | mul v1 v2 =>
        cases u1 with
        | var i1 =>
          rcases i1 with ⟨i1, _⟩
          match i1 with
          | 1 =>
            cases u2 with
            | succ u2' =>
              cases u2' with
              | var i2 =>
                rcases i2 with ⟨i2, _⟩
                match i2 with
                | 0 =>
                  cases v1 with
                  | var j1 =>
                    rcases j1 with ⟨j1, _⟩
                    match j1 with
                    | 1 =>
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
                      obtain ⟨y1, hy⟩ := helper v2 hm.1 hm.2
                      exact ⟨y1, by simp only [Term.eval, extendEnv]; exact hy⟩
                    | 0 =>
                      cases v2 with
                      | var j2 =>
                        rcases j2 with ⟨j2, _⟩
                        match j2 with
                        | 1 =>
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
                          obtain ⟨y1, hy⟩ := helper (.var ⟨0, by omega⟩) hm.1 hm.2
                          exact ⟨y1, by simp only [Term.eval, extendEnv]; rw [Nat.mul_comm _ x]; exact hy⟩
                        | 0 => simp at hm
                      | zero | succ _ | add _ _ | mul _ _ => simp at hm
                  | zero | succ _ | add _ _ | mul _ _ =>
                    cases v2 with
                    | var j2 =>
                      rcases j2 with ⟨j2, _⟩
                      match j2 with
                      | 1 =>
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
                        obtain ⟨y1, hy⟩ := helper _ hm.1 hm.2
                        exact ⟨y1, by simp only [Term.eval, extendEnv]; rw [Nat.mul_comm _ x]; exact hy⟩
                      | 0 => simp at hm
                    | zero | succ _ | add _ _ | mul _ _ => simp at hm
                | 1 => simp at hm
              | zero | succ _ | add _ _ | mul _ _ => simp at hm
            | zero | var _ | add _ _ | mul _ _ => simp at hm
          | 0 => simp at hm
        | succ u1' =>
          cases u1' with
          | var i1 =>
            rcases i1 with ⟨i1, _⟩
            match i1 with
            | 0 =>
              cases u2 with
              | var i2 =>
                rcases i2 with ⟨i2, _⟩
                match i2 with
                | 1 =>
                  cases v1 with
                  | var j1 =>
                    rcases j1 with ⟨j1, _⟩
                    match j1 with
                    | 1 =>
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
                      obtain ⟨y1, hy⟩ := helper v2 hm.1 hm.2
                      exact ⟨y1, by simp only [Term.eval, extendEnv]; rw [Nat.mul_comm _ x]; exact hy⟩
                    | 0 => simp at hm
                  | zero | succ _ | add _ _ | mul _ _ => simp at hm
                | 0 => simp at hm
              | zero | succ _ | add _ _ | mul _ _ => simp at hm
            | 1 => simp at hm
          | zero | succ _ | add _ _ | mul _ _ => simp at hm
        | zero | add _ _ | mul _ _ => simp at hm
      | zero | var _ | succ _ | add _ _ => simp at hm
    | zero | var _ | succ _ | add _ _ => simp at hm
  simp only [isCommonXFactorSat, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact oneDir_sound a b hl
  · obtain ⟨y1, hy⟩ := oneDir_sound b a hr
    exact ⟨y1, hy.symm⟩

private def verdictNotExEqCommonXFactor : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    if isCommonXFactorSat a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictNotExEqCommonXFactor_sound (φ : Formula 0) :
    (verdictNotExEqCommonXFactor φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) =>
    simp only [verdictNotExEqCommonXFactor]
    split
    · rename_i h
      intro x hnot
      exact hnot (isCommonXFactorSat_sound a b h x)
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _)) => trivial

def notExEqCommonXFactorDecider : Decider :=
  ⟨verdictNotExEqCommonXFactor, verdictNotExEqCommonXFactor_sound⟩

/-! ## Decider 32: `succEqVarMulPairDecider` (`∃y1.∃y2. e1 ∧ e2` via `u*v = S(u) ⟹ u=1 ∧ v=2`) -/

private theorem nat_mul_eq_succ (u v : Nat) (h : u * v = u + 1) : u = 1 ∧ v = 2 := by
  cases u with
  | zero => simp at h
  | succ k =>
    cases k with
    | zero => exact ⟨rfl, by omega⟩
    | succ m =>
      cases v with
      | zero => simp at h
      | succ r =>
        cases r with
        | zero => simp at h
        | succ s =>
          have h1 : (m + 2) * (s + 2) = (m + 2) * s + (m + 2) + (m + 2) := by
            rw [Nat.mul_succ, Nat.mul_succ]
          rw [h1] at h
          omega

private def checkSuccEqVarMul2 (a b : Term 2) : Bool :=
  let oneDir (u v : Term 2) : Bool :=
    match u, v with
    | .succ (.var i), .mul t1 t2 =>
      (match t1 with
       | .var i' => (i == i') && isEqUnsat2Strong (substVar i (.succ .zero) t2) (.succ (.succ .zero))
       | _ => false) ||
      (match t2 with
       | .var i' => (i == i') && isEqUnsat2Strong (substVar i (.succ .zero) t1) (.succ (.succ .zero))
       | _ => false)
    | _, _ => false
  oneDir a b || oneDir b a

private theorem checkSuccEqVarMul2_sound (a b : Term 2) (h : checkSuccEqVarMul2 a b = true)
    (env : Fin 3 → Nat) : a.eval env ≠ b.eval env := by
  have helper : ∀ u v : Term 2,
      (match u, v with
       | .succ (.var i), .mul t1 t2 =>
         (match t1 with
          | .var i' => (i == i') && isEqUnsat2Strong (substVar i (.succ .zero) t2) (.succ (.succ .zero))
          | _ => false) ||
         (match t2 with
          | .var i' => (i == i') && isEqUnsat2Strong (substVar i (.succ .zero) t1) (.succ (.succ .zero))
          | _ => false)
       | _, _ => false) = true → u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | succ u' =>
      cases u' with
      | var i =>
        cases v with
        | mul t1 t2 =>
          simp only [Bool.or_eq_true] at hm
          rcases hm with hl | hr
          · cases t1 with
            | var i' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hl
              rcases hl with ⟨rfl, hne⟩
              simp only [Term.eval] at huv
              have ⟨hi1, ht2⟩ := nat_mul_eq_succ (env i) (t2.eval env) huv.symm
              have hne' := isEqUnsat2Strong_sound _ _ hne env
              have hrep : env i = (.succ .zero : Term 2).eval env := hi1
              rw [eval_substVar i (.succ .zero) env hrep] at hne'
              exact hne' ht2
            | zero | succ _ | add _ _ | mul _ _ => simp at hl
          · cases t2 with
            | var i' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              rcases hr with ⟨rfl, hne⟩
              simp only [Term.eval] at huv
              rw [Nat.mul_comm] at huv
              have ⟨hi1, ht1⟩ := nat_mul_eq_succ (env i) (t1.eval env) huv.symm
              have hne' := isEqUnsat2Strong_sound _ _ hne env
              have hrep : env i = (.succ .zero : Term 2).eval env := hi1
              rw [eval_substVar i (.succ .zero) env hrep] at hne'
              exact hne' ht1
            | zero | succ _ | add _ _ | mul _ _ => simp at hr
        | zero | var _ | succ _ | add _ _ => simp at hm
      | zero | succ _ | add _ _ | mul _ _ => simp at hm
    | zero | var _ | add _ _ | mul _ _ => simp at hm
  simp only [checkSuccEqVarMul2, Bool.or_eq_true] at h
  intro heq
  rcases h with hl | hr
  · exact helper a b hl heq
  · exact helper b a hr heq.symm

private def trySubstSuccMul2 (a1 b1 a2 b2 : Term 2) : Bool :=
  let oneDir (u v : Term 2) : Bool :=
    match u with
    | .var i => checkSuccEqVarMul2 (substVar i v a2) (substVar i v b2)
    | _ => false
  oneDir a1 b1 || oneDir b1 a1

private theorem trySubstSuccMul2_sound (a1 b1 a2 b2 : Term 2) (h : trySubstSuccMul2 a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have helper : ∀ u v : Term 2,
      (match u with | .var i => checkSuccEqVarMul2 (substVar i v a2) (substVar i v b2) | _ => false) = true →
      u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | var i =>
      have hne := checkSuccEqVarMul2_sound _ _ hm env
      rw [eval_substVar i v env huv, eval_substVar i v env huv] at hne
      exact hne h2
    | zero | succ _ | add _ _ | mul _ _ => simp at hm
  simp only [trySubstSuccMul2, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact helper a1 b1 hl h1
  · exact helper b1 a1 hr h1.symm

private def verdictSuccEqVarMulPair : Formula 0 → Verdict
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    if trySubstSuccMul2 a1 b1 a2 b2 || trySubstSuccMul2 a2 b2 a1 b1 then .unsat else .unknown
  | .ex (.ex (.eq a b)) =>
    if checkSuccEqVarMul2 a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictSuccEqVarMulPair_sound (φ : Formula 0) :
    (verdictSuccEqVarMulPair φ).Holds φ := by
  match φ with
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    simp only [verdictSuccEqVarMulPair]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, h1, h2⟩
      rcases h with hl | hr
      · exact trySubstSuccMul2_sound a1 b1 a2 b2 hl _ h1 h2
      · exact trySubstSuccMul2_sound a2 b2 a1 b1 hr _ h2 h1
    · trivial
  | .ex (.ex (.eq a b)) =>
    simp only [verdictSuccEqVarMulPair]
    split
    · rename_i h
      intro x ⟨y1, y2, heq⟩
      exact checkSuccEqVarMul2_sound a b h _ heq
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _))) =>
    trivial

def succEqVarMulPairDecider : Decider :=
  ⟨verdictSuccEqVarMulPair, verdictSuccEqVarMulPair_sound⟩

/-! ## Decider 33: `notExAndNotEqExEqUnsatDecider` (`¬∃y1. ¬(a1=b1) ∧ ∃y2. a2=b2` symbolic UNSAT) -/

private def lift1To2 : Term 1 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 1
  | .var ⟨1, _⟩ => .var 2
  | .succ t => .succ (lift1To2 t)
  | .add a b => .add (lift1To2 a) (lift1To2 b)
  | .mul a b => .mul (lift1To2 a) (lift1To2 b)

private theorem eval_lift1To2 (t : Term 1) (y2 y1 x : Nat) :
    (lift1To2 t).eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv y1 (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  | succ t ih => simp [lift1To2, Term.eval, ih]
  | add a b iha ihb => simp [lift1To2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [lift1To2, Term.eval, iha, ihb]

private def symY1ForAndCands : List (Term 1) :=
  let x : Term 1 := .var 1
  [ .zero, .succ .zero, .succ (.succ .zero), x, .succ x, .succ (.succ x), .succ (.succ (.succ x))
  , .succ (.add x x), .succ (.mul x x) ]

private def symY2ForAndCands : List (Term 2) :=
  let x : Term 2 := .var 2
  [ .zero, .succ .zero, x, .succ x, .succ (.succ x) ]

private def verdictNotExAndNotEqExEqUnsat : Formula 0 → Verdict
  | .not (.ex (.and (.not (.eq a1 b1)) (.ex (.eq a2 b2)))) =>
    if symY1ForAndCands.any (fun t1 =>
         polyStrictNeq (by omega) (substVar 0 t1 a1) (substVar 0 t1 b1) &&
         let t1' := lift1To2 t1
         let a2' := substVar 1 t1' a2
         let b2' := substVar 1 t1' b2
         symY2ForAndCands.any (fun t2 =>
           polyIdentEq (by omega) (substVar 0 t2 a2') (substVar 0 t2 b2'))) then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictNotExAndNotEqExEqUnsat_sound (φ : Formula 0) :
    (verdictNotExAndNotEqExEqUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.and (.not (.eq a1 b1)) (.ex (.eq a2 b2)))) =>
    simp only [verdictNotExAndNotEqExEqUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨t1, ht1mem, hne1, t2, ht2mem, hid2⟩ := h
      have hm1 : mentionsVar 0 t1 = false := by
        simp only [symY1ForAndCands, List.mem_cons, List.not_mem_nil, or_false] at ht1mem
        rcases ht1mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hm2 : mentionsVar 0 t2 = false ∧ mentionsVar 1 t2 = false := by
        simp only [symY2ForAndCands, List.mem_cons, List.not_mem_nil, or_false] at ht2mem
        rcases ht2mem with rfl | rfl | rfl | rfl | rfl <;> decide
      intro x hnot
      let y1v := t1.eval (extendEnv 0 (fun _ => x))
      let env1 : Fin 2 → Nat := extendEnv y1v (fun _ => x)
      have hrep1 : env1 0 = t1.eval env1 := by
        simp only [env1, extendEnv, y1v]
        exact eval_indep_of_not_mentions 0 t1 hm1 _ _ (fun ⟨i, _⟩ hi => by
          match i with | 0 => exact absurd rfl hi | 1 => rfl)
      let env20 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
      let y2v := t2.eval env20
      let env2 : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
      have hrep2_y1 : env2 1 = (lift1To2 t1).eval env2 := by
        rw [eval_lift1To2]; exact hrep1
      have hrep2_y2 : env2 0 = t2.eval env2 := by
        simp only [env2, extendEnv, y2v]
        have s1 := eval_indep_of_not_mentions 0 t2 hm2.1 env20
          (extendEnv y2v (extendEnv 0 (fun _ => x)))
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
        have s2 := eval_indep_of_not_mentions 1 t2 hm2.2
          (extendEnv y2v (extendEnv 0 (fun _ => x))) env2
          (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl)
        exact s1.trans s2
      apply hnot
      refine ⟨y1v, ?_, ⟨y2v, ?_⟩⟩
      · have hne := polyStrictNeq_sound (by omega) _ _ hne1 env1
        rw [eval_substVar 0 t1 env1 hrep1, eval_substVar 0 t1 env1 hrep1] at hne
        exact hne
      · have heq := polyIdentEq_sound (by omega) _ _ hid2 env2
        rw [eval_substVar 0 t2 env2 hrep2_y2, eval_substVar 0 t2 env2 hrep2_y2,
            eval_substVar 1 (lift1To2 t1) env2 hrep2_y1,
            eval_substVar 1 (lift1To2 t1) env2 hrep2_y1] at heq
        exact heq
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.ex _))
  | .not (.ex (.and (.eq _ _) _)) | .not (.ex (.and (.and _ _) _)) | .not (.ex (.and (.ex _) _))
  | .not (.ex (.and (.not (.not _)) _)) | .not (.ex (.and (.not (.and _ _)) _)) | .not (.ex (.and (.not (.ex _)) _))
  | .not (.ex (.and (.not (.eq _ _)) (.eq _ _))) | .not (.ex (.and (.not (.eq _ _)) (.not _))) | .not (.ex (.and (.not (.eq _ _)) (.and _ _)))
  | .not (.ex (.and (.not (.eq _ _)) (.ex (.not _)))) | .not (.ex (.and (.not (.eq _ _)) (.ex (.and _ _)))) | .not (.ex (.and (.not (.eq _ _)) (.ex (.ex _)))) =>
    trivial

def notExAndNotEqExEqUnsatDecider : Decider :=
  ⟨verdictNotExAndNotEqExEqUnsat, verdictNotExAndNotEqExEqUnsat_sound⟩

/-! ## Decider 34: `forall1Ex1QuadUnsatDecider` (`∀y1. ∃y2. a=b` via poly-shift quadSandwich / mod) -/

private def symY1QuadCands : List (Term 2) :=
  let x : Term 2 := .var 2
  [ .zero, .succ .zero, .succ (.succ .zero), .succ (.succ (.succ .zero))
  , x, .succ x, .succ (.succ x), .succ (.succ (.succ x))
  , .add x x, .succ (.add x x), .succ (.succ (.add x x)) ]

private def verdictForall1Ex1QuadUnsat : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if symY1QuadCands.any (fun t =>
         let a' := substVar 1 t a
         let b' := substVar 1 t b
         polyStrictNeq (by omega) a' b' ||
         polyQuadSandwichPoly (by omega) 0 a' b' ||
         isEqUnsat2Strong a' b') then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictForall1Ex1QuadUnsat_sound (φ : Formula 0) :
    (verdictForall1Ex1QuadUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    simp only [verdictForall1Ex1QuadUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.or_eq_true] at h
      obtain ⟨t, htmem, hdisj⟩ := h
      have hm : mentionsVar 0 t = false ∧ mentionsVar 1 t = false := by
        simp only [symY1QuadCands, List.mem_cons, List.not_mem_nil, or_false] at htmem
        rcases htmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      intro x hall
      let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
      let y1v := t.eval env0
      apply hall
      refine ⟨y1v, fun ⟨y2, heq⟩ => ?_⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1v (fun _ => x))
      have hrep : env 1 = t.eval env := by
        simp only [env, extendEnv, y1v]
        have s1 := eval_indep_of_not_mentions 0 t hm.1 env0
          (extendEnv y2 (extendEnv 0 (fun _ => x)))
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
        have s2 := eval_indep_of_not_mentions 1 t hm.2
          (extendEnv y2 (extendEnv 0 (fun _ => x))) env
          (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl)
        exact s1.trans s2
      have hne : (substVar 1 t a).eval env ≠ (substVar 1 t b).eval env := by
        rcases hdisj with (hp | hq) | hs
        · exact polyStrictNeq_sound (by omega) _ _ hp env
        · exact polyQuadSandwichPoly_sound (by omega) 0 _ _ hq env
        · exact isEqUnsat2Strong_sound _ _ hs env
      rw [eval_substVar 1 t env hrep, eval_substVar 1 t env hrep] at hne
      exact hne heq
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _)))) =>
    trivial

def forall1Ex1QuadUnsatDecider : Decider :=
  ⟨verdictForall1Ex1QuadUnsat, verdictForall1Ex1QuadUnsat_sound⟩

/-! ## Decider 35: `forall1Ex1Forall1NeqDecider` (`∀y1. ∃y2. ∀y3. a≠b` witness via `y2 = t(y1)`) -/

private def isUnsatY3Y1 (a b : Term 3) : Bool :=
  polyStrictNeq (by omega) a b ||
  (!mentionsVar 1 a && !mentionsVar 3 a && !mentionsVar 1 b && !mentionsVar 3 b &&
   ([2, 3, 4] : List Nat).any fun m =>
     allModPair m fun y3 y1 =>
       let env : Fin 4 → Nat := extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ => 0)))
       a.eval env % m != b.eval env % m)

private theorem isUnsatY3Y1_sound (a b : Term 3) (h : isUnsatY3Y1 a b = true)
    (env : Fin 4 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isUnsatY3Y1, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hp | ⟨⟨⟨⟨ha1, ha3⟩, hb1⟩, hb3⟩, hmod⟩
  · exact polyStrictNeq_sound (by omega) a b hp env
  · simp only [Bool.not_eq_true'] at ha1 ha3 hb1 hb3
    simp only [List.any_eq_true] at hmod
    obtain ⟨m, hm_mem, hall⟩ := hmod
    have hm_pos : 0 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl | rfl <;> omega
    let env0 : Fin 4 → Nat := extendEnv (env 0) (extendEnv 0 (extendEnv (env 2) (fun _ => 0)))
    let envM : Fin 4 → Nat := extendEnv (env 0 % m) (extendEnv 0 (extendEnv (env 2 % m) (fun _ => 0)))
    have indep : ∀ t : Term 3, mentionsVar 1 t = false → mentionsVar 3 t = false →
        t.eval env = t.eval env0 := by
      intro t m1 m3
      have s1 := eval_indep_of_not_mentions 1 t m1 env
        (extendEnv (env 0) (extendEnv 0 (extendEnv (env 2) (fun _ => env 3))))
        (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl | 3 => rfl)
      have s2 := eval_indep_of_not_mentions 3 t m3
        (extendEnv (env 0) (extendEnv 0 (extendEnv (env 2) (fun _ => env 3)))) env0
        (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => exact absurd rfl hi)
      exact s1.trans s2
    have hcongr : ∀ i : Fin 4, env0 i % m = envM i % m := by
      intro ⟨i, _⟩
      match i with
      | 0 => simp [env0, envM, extendEnv]
      | 1 => simp [env0, envM, extendEnv]
      | 2 => simp [env0, envM, extendEnv]
      | 3 => simp [env0, envM, extendEnv]
    have hne_mod := allModPair_sound m _ hall (env 0 % m) (env 2 % m)
      (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos)
    simp only [bne_iff_ne, ne_eq] at hne_mod
    intro heq
    have ha_eq : a.eval env % m = a.eval envM % m := by
      rw [indep a ha1 ha3]; exact eval_mod_congr m env0 envM hcongr a
    have hb_eq : b.eval env % m = b.eval envM % m := by
      rw [indep b hb1 hb3]; exact eval_mod_congr m env0 envM hcongr b
    exact hne_mod (by rw [← ha_eq, ← hb_eq, heq])

private def y2OfY1Cands : List (Term 3) :=
  let y1 : Term 3 := .var 2
  [ .zero, .succ .zero, y1, .succ y1, .succ (.succ y1), .succ (.add y1 y1) ]

private def verdictForall1Ex1Forall1Neq : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    verdictOfFindNat 4 fun c =>
      let ac := substFreeConst c a
      let bc := substFreeConst c b
      y2OfY1Cands.any fun t =>
        isUnsatY3Y1 (substVar 1 t ac) (substVar 1 t bc)
  | _ => .unknown

private theorem verdictForall1Ex1Forall1Neq_sound (φ : Formula 0) :
    (verdictForall1Ex1Forall1Neq φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    simp only [verdictForall1Ex1Forall1Neq]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, hno2⟩
    simp only [List.any_eq_true] at hc
    obtain ⟨t, htmem, hunsat⟩ := hc
    have hm : mentionsVar 0 t = false ∧ mentionsVar 1 t = false := by
      simp only [y2OfY1Cands, List.mem_cons, List.not_mem_nil, or_false] at htmem
      rcases htmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => c)))
    let y2v := t.eval env0
    apply hno2
    refine ⟨y2v, fun ⟨y3, heq⟩ => ?_⟩
    let env : Fin 4 → Nat := extendEnv y3 (extendEnv y2v (extendEnv y1 (fun _ => c)))
    have hrep : env 1 = t.eval env := by
      simp only [env, extendEnv, y2v]
      have s1 := eval_indep_of_not_mentions 0 t hm.1 env0
        (extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ => c))))
        (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl | 3 => rfl)
      have s2 := eval_indep_of_not_mentions 1 t hm.2
        (extendEnv y3 (extendEnv 0 (extendEnv y1 (fun _ => c)))) env
        (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl | 3 => rfl)
      exact s1.trans s2
    have hne := isUnsatY3Y1_sound _ _ hunsat env
    rw [eval_substVar 1 t env hrep, eval_substVar 1 t env hrep,
        eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at hne
    exact hne heq
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.eq _ _))))) | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _)))))
  | .not (.ex (.not (.ex (.not (.ex (.not _)))))) | .not (.ex (.not (.ex (.not (.ex (.and _ _)))))) | .not (.ex (.not (.ex (.not (.ex (.ex _)))))) =>
    trivial

def forall1Ex1Forall1NeqDecider : Decider :=
  ⟨verdictForall1Ex1Forall1Neq, verdictForall1Ex1Forall1Neq_sound⟩

/-! ## Decider 36: `notExExAndEqSymUnsatDecider` (`¬∃y1.∃y2. (a1=b1 ∧ a2=b2)` symbolic UNSAT) -/

private def poly2QuadCands : List (Term 2) :=
  ([0, 1] : List Nat).flatMap fun c2 =>
    ([0, 1, 2] : List Nat).flatMap fun c1 =>
      ([0, 1, 2, 3] : List Nat).map fun c0 =>
        addLin c2 (.mul (.var 2) (.var 2)) (addLin c1 (.var 2) (constTerm c0))

private def verdictNotExExAndEqSymUnsat : Formula 0 → Verdict
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) =>
    if poly2QuadCands.any (fun t1 =>
         let a1' := substVar 1 t1 a1; let b1' := substVar 1 t1 b1
         let a2' := substVar 1 t1 a2; let b2' := substVar 1 t1 b2
         poly2QuadCands.any (fun t2 =>
           polyIdentEq (by omega) (substVar 0 t2 a1') (substVar 0 t2 b1') &&
           polyIdentEq (by omega) (substVar 0 t2 a2') (substVar 0 t2 b2'))) then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictNotExExAndEqSymUnsat_sound (φ : Formula 0) :
    (verdictNotExExAndEqSymUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) =>
    simp only [verdictNotExExAndEqSymUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨t1, ht1, t2, ht2, hid1, hid2⟩ := h
      have hdep : ∀ t ∈ poly2QuadCands, mentionsVar 0 t = false ∧ mentionsVar 1 t = false := by
        intro t ht
        simp only [poly2QuadCands, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨c2, _, c1, _, c0, _, rfl⟩ := ht
        exact ⟨mentionsVar_addLin 0 c2 _ _ (by simp [mentionsVar])
                 (mentionsVar_addLin 0 c1 _ _ (by simp [mentionsVar]) (mentionsVar_constTerm 0 c0)),
               mentionsVar_addLin 1 c2 _ _ (by simp [mentionsVar])
                 (mentionsVar_addLin 1 c1 _ _ (by simp [mentionsVar]) (mentionsVar_constTerm 1 c0))⟩
      have ⟨h10, h11⟩ := hdep t1 ht1
      have ⟨h20, h21⟩ := hdep t2 ht2
      intro x hnot
      let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
      let y1v := t1.eval env0
      let y2v := t2.eval env0
      let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
      have indep : ∀ t : Term 2, mentionsVar 0 t = false → mentionsVar 1 t = false →
          t.eval env = t.eval env0 := by
        intro t m0 m1
        have s1 := eval_indep_of_not_mentions 0 t m0 env (extendEnv 0 (extendEnv y1v (fun _ => x)))
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
        have s2 := eval_indep_of_not_mentions 1 t m1 (extendEnv 0 (extendEnv y1v (fun _ => x))) env0
          (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl)
        exact s1.trans s2
      have hrep2 : env 0 = t2.eval env := by simp only [env, extendEnv, y2v]; exact (indep t2 h20 h21).symm
      have hrep1 : env 1 = t1.eval env := by simp only [env, extendEnv, y1v]; exact (indep t1 h10 h11).symm
      apply hnot
      refine ⟨y1v, y2v, ?_, ?_⟩
      · have heq := polyIdentEq_sound (by omega) _ _ hid1 env
        rw [eval_substVar 0 t2 env hrep2, eval_substVar 0 t2 env hrep2,
            eval_substVar 1 t1 env hrep1, eval_substVar 1 t1 env hrep1] at heq
        exact heq
      · have heq := polyIdentEq_sound (by omega) _ _ hid2 env
        rw [eval_substVar 0 t2 env hrep2, eval_substVar 0 t2 env hrep2,
            eval_substVar 1 t1 env hrep1, eval_substVar 1 t1 env hrep1] at heq
        exact heq
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.and (.not _) _))) | .not (.ex (.ex (.and (.and _ _) _))) | .not (.ex (.ex (.and (.ex _) _)))
  | .not (.ex (.ex (.and (.eq _ _) (.not _)))) | .not (.ex (.ex (.and (.eq _ _) (.and _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.ex _)))) =>
    trivial

def notExExAndEqSymUnsatDecider : Decider :=
  ⟨verdictNotExExAndEqSymUnsat, verdictNotExExAndEqSymUnsat_sound⟩

/-! ## Decider 37: `exNotEx3EqWitnessDecider` (`∃y1. ∀y2.∀y3.∀y4. a≠b` witness via 2-var 0/S split) -/

private def substY1X4 (cy1 cx : Nat) : Term 4 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => .var 1
  | .var ⟨2, _⟩ => .var 2
  | .var ⟨3, _⟩ => constTerm cy1
  | .var ⟨4, _⟩ => constTerm cx
  | .succ t => .succ (substY1X4 cy1 cx t)
  | .add a b => .add (substY1X4 cy1 cx a) (substY1X4 cy1 cx b)
  | .mul a b => .mul (substY1X4 cy1 cx a) (substY1X4 cy1 cx b)

private theorem eval_substY1X4 (cy1 cx : Nat) (t : Term 4) (y4 y3 y2 : Nat) :
    (substY1X4 cy1 cx t).eval (extendEnv y4 (extendEnv y3 (fun _ => y2))) =
    t.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv cy1 (fun _ => cx))))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, _⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => simp [substY1X4, eval_constTerm, Term.eval, extendEnv]
    | 4 => simp [substY1X4, eval_constTerm, Term.eval, extendEnv]
  | succ t ih => simp [substY1X4, Term.eval, ih]
  | add a b iha ihb => simp [substY1X4, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY1X4, Term.eval, iha, ihb]

private def isEqUnsat2Split2 (i j : Fin 3) (a b : Term 2) : Bool :=
  polyStrictNeq (by omega) (substVar i .zero a) (substVar i .zero b) &&
  let ai := substVar i (.succ (.var i)) a
  let bi := substVar i (.succ (.var i)) b
  polyStrictNeq (by omega) (substVar j .zero ai) (substVar j .zero bi) &&
  polyStrictNeq (by omega) (substVar j (.succ (.var j)) ai) (substVar j (.succ (.var j)) bi)

private theorem isEqUnsat2Split2_sound (i j : Fin 3) (a b : Term 2)
    (h : isEqUnsat2Split2 i j a b = true) (env : Fin 3 → Nat) : a.eval env ≠ b.eval env := by
  simp only [isEqUnsat2Split2, Bool.and_eq_true] at h
  rcases h with ⟨h0, hs0, hss⟩
  by_cases hi0 : env i = 0
  · have hne := polyStrictNeq_sound (by omega) _ _ h0 env
    have hrep : env i = (.zero : Term 2).eval env := hi0
    rw [eval_substVar i .zero env hrep, eval_substVar i .zero env hrep] at hne
    exact hne
  · obtain ⟨ki, hi⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    let env1 : Fin 3 → Nat := fun k => if k == i then ki else env k
    have hfun1 : (fun k => if k = i then (Term.succ (.var i)).eval env1 else env1 k) = env := by
      funext k; by_cases hk : k = i
      · subst hk; simp [Term.eval, env1, hi]
      · simp [hk, env1]
    by_cases hj0 : env1 j = 0
    · have hne := polyStrictNeq_sound (by omega) _ _ hs0 env1
      have hrep : env1 j = (.zero : Term 2).eval env1 := hj0
      rw [eval_substVar j .zero env1 hrep, eval_substVar j .zero env1 hrep,
          eval_substVar_upd i (Term.succ (.var i)) env1 a,
          eval_substVar_upd i (Term.succ (.var i)) env1 b, hfun1] at hne
      exact hne
    · obtain ⟨kj, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      let env2 : Fin 3 → Nat := fun k => if k == j then kj else env1 k
      have hfun2 : (fun k => if k = j then (Term.succ (.var j)).eval env2 else env2 k) = env1 := by
        funext k; by_cases hk : k = j
        · subst hk; simp [Term.eval, env2, hj]
        · simp [hk, env2]
      have hne := polyStrictNeq_sound (by omega) _ _ hss env2
      rw [eval_substVar_upd j (Term.succ (.var j)) env2,
          eval_substVar_upd j (Term.succ (.var j)) env2, hfun2,
          eval_substVar_upd i (Term.succ (.var i)) env1 a,
          eval_substVar_upd i (Term.succ (.var i)) env1 b, hfun1] at hne
      exact hne

private def verdictExNotEx3EqWitness : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.ex (.eq a b))))) =>
    verdictOfFindNat 3 fun cx =>
      ([0, 1, 2, 3] : List Nat).any fun cy1 =>
        let a' := substY1X4 cy1 cx a
        let b' := substY1X4 cy1 cx b
        polyStrictNeq (by omega) a' b' ||
        isEqUnsat2Case a' b' ||
        isEqUnsat2Split2 0 1 a' b' || isEqUnsat2Split2 0 2 a' b' || isEqUnsat2Split2 1 2 a' b'
  | _ => .unknown

private theorem verdictExNotEx3EqWitness_sound (φ : Formula 0) :
    (verdictExNotEx3EqWitness φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.ex (.eq a b))))) =>
    simp only [verdictExNotEx3EqWitness]
    apply verdictOfFindNat_sound
    intro cx hc
    simp only [List.any_eq_true, Bool.or_eq_true] at hc
    obtain ⟨cy1, _, hdisj⟩ := hc
    refine ⟨cy1, fun ⟨y2, y3, y4, heq⟩ => ?_⟩
    let env : Fin 3 → Nat := extendEnv y4 (extendEnv y3 (fun _ => y2))
    have heq' : (substY1X4 cy1 cx a).eval env = (substY1X4 cy1 cx b).eval env := by
      rw [eval_substY1X4, eval_substY1X4]; exact heq
    rcases hdisj with (((hp | h2) | h01) | h02) | h12
    · exact polyStrictNeq_sound (by omega) _ _ hp env heq'
    · exact isEqUnsat2Case_sound _ _ h2 env heq'
    · exact isEqUnsat2Split2_sound 0 1 _ _ h01 env heq'
    · exact isEqUnsat2Split2_sound 0 2 _ _ h02 env heq'
    · exact isEqUnsat2Split2_sound 1 2 _ _ h12 env heq'
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _))))
  | .ex (.not (.ex (.ex (.ex (.not _))))) | .ex (.not (.ex (.ex (.ex (.and _ _))))) | .ex (.not (.ex (.ex (.ex (.ex _))))) =>
    trivial

def exNotEx3EqWitnessDecider : Decider :=
  ⟨verdictExNotEx3EqWitness, verdictExNotEx3EqWitness_sound⟩

/-! ## Decider 38: `exNotExNotEqLinCombDecider` (`∃y1. ∀y2. a=b` via linear comb of `y2=0,1,2`) -/

private def linCombRefute2 (a1 b1 a2 b2 : Term 2) : Bool :=
  let check (c1 c2 : Nat) : Bool :=
    let l1 := Term.add (Term.mul (constTerm c1) a1) (Term.mul (constTerm c2) b2)
    let r1 := Term.add (Term.mul (constTerm c1) b1) (Term.mul (constTerm c2) a2)
    let l2 := Term.add (Term.mul (constTerm c1) a1) (Term.mul (constTerm c2) a2)
    let r2 := Term.add (Term.mul (constTerm c1) b1) (Term.mul (constTerm c2) b2)
    polyStrictNeq (by omega) l1 r1 || polyStrictNeq (by omega) l2 r2
  isEqUnsat2Strong a1 b1 || isEqUnsat2Strong a2 b2 ||
  check 1 1 || check 2 1 || check 1 2 || check 3 1 || check 1 3 || check 4 1 || check 1 4

private theorem linCombRefute2_sound (a1 b1 a2 b2 : Term 2) (h : linCombRefute2 a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have chk : ∀ c1 c2 : Nat,
      (polyStrictNeq (by omega)
        (Term.add (Term.mul (constTerm c1) a1) (Term.mul (constTerm c2) b2))
        (Term.add (Term.mul (constTerm c1) b1) (Term.mul (constTerm c2) a2)) = true ∨
       polyStrictNeq (by omega)
        (Term.add (Term.mul (constTerm c1) a1) (Term.mul (constTerm c2) a2))
        (Term.add (Term.mul (constTerm c1) b1) (Term.mul (constTerm c2) b2)) = true) → False := by
    intro c1 c2 hm
    rcases hm with hl | hr
    · have hne := polyStrictNeq_sound (by omega) _ _ hl env
      simp only [Term.eval, h1, h2] at hne; exact hne rfl
    · have hne := polyStrictNeq_sound (by omega) _ _ hr env
      simp only [Term.eval, h1, h2] at hne; exact hne rfl
  simp only [linCombRefute2, Bool.or_eq_true] at h
  rcases h with (((((((u1 | u2) | c11) | c21) | c12) | c31) | c13) | c41) | c14
  · exact isEqUnsat2Strong_sound _ _ u1 env h1
  · exact isEqUnsat2Strong_sound _ _ u2 env h2
  · exact chk 1 1 c11
  · exact chk 2 1 c21
  · exact chk 1 2 c12
  · exact chk 3 1 c31
  · exact chk 1 3 c13
  · exact chk 4 1 c41
  · exact chk 1 4 c14

private def verdictExNotExNotEqLinComb : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.eq a b)))) =>
    let a0 := substVar 0 .zero a; let b0 := substVar 0 .zero b
    let a1 := substVar 0 (.succ .zero) a; let b1 := substVar 0 (.succ .zero) b
    let a2 := substVar 0 (.succ (.succ .zero)) a; let b2 := substVar 0 (.succ (.succ .zero)) b
    if linCombRefute2 a0 b0 a1 b1 || linCombRefute2 a0 b0 a2 b2 || linCombRefute2 a1 b1 a2 b2 then
      .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExNotExNotEqLinComb_sound (φ : Formula 0) :
    (verdictExNotExNotEqLinComb φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.eq a b)))) =>
    simp only [verdictExNotExNotEqLinComb]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, hall⟩
      let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv y1 (fun _ => x))
      have getVal : ∀ c : Nat, a.eval (extendEnv c (extendEnv y1 (fun _ => x))) =
                               b.eval (extendEnv c (extendEnv y1 (fun _ => x))) := fun c =>
        Classical.byContradiction fun hne => hall ⟨c, hne⟩
      have evalC : ∀ (c : Nat) (t : Term 2),
          (substVar 0 (constTerm c) t).eval env0 = t.eval (extendEnv c (extendEnv y1 (fun _ => x))) := by
        intro c t
        rw [eval_substVar_upd 0 (constTerm c) env0 t]
        have hf : (fun i => if i = 0 then (constTerm c).eval env0 else env0 i) =
                  extendEnv c (extendEnv y1 (fun _ => x)) := by
          funext ⟨i, _⟩
          match i with
          | 0 => simp [eval_constTerm, extendEnv]
          | 1 => rfl
          | 2 => rfl
        rw [hf]
      have e0 : (substVar 0 .zero a).eval env0 = (substVar 0 .zero b).eval env0 := by
        have h0a := evalC 0 a; have h0b := evalC 0 b; simp only [constTerm] at h0a h0b
        rw [h0a, h0b]; exact getVal 0
      have e1 : (substVar 0 (.succ .zero) a).eval env0 = (substVar 0 (.succ .zero) b).eval env0 := by
        have h1a := evalC 1 a; have h1b := evalC 1 b; simp only [constTerm] at h1a h1b
        rw [h1a, h1b]; exact getVal 1
      have e2 : (substVar 0 (.succ (.succ .zero)) a).eval env0 =
                (substVar 0 (.succ (.succ .zero)) b).eval env0 := by
        have h2a := evalC 2 a; have h2b := evalC 2 b; simp only [constTerm] at h2a h2b
        rw [h2a, h2b]; exact getVal 2
      rcases h with (h01 | h02) | h12
      · exact linCombRefute2_sound _ _ _ _ h01 env0 e0 e1
      · exact linCombRefute2_sound _ _ _ _ h02 env0 e0 e2
      · exact linCombRefute2_sound _ _ _ _ h12 env0 e1 e2
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _)))) | .ex (.not (.ex (.not (.ex _)))) =>
    trivial

def exNotExNotEqLinCombDecider : Decider :=
  ⟨verdictExNotExNotEqLinComb, verdictExNotExNotEqLinComb_sound⟩

/-! ## Decider 39: `exExNotExEqDecider` (`∃y1.∃y2. ∀y3. a≠b` UNSAT or small witness) -/

private def y3SymCands : List (Term 3) :=
  let y2 : Term 3 := .var 1
  let y1 : Term 3 := .var 2
  let x : Term 3 := .var 3
  [ .succ (.add y1 x), .succ (.mul y1 x), .mul y1 (.succ x), .mul x (.succ y1)
  , .succ (.add y2 x), .succ (.mul y2 x), .add y1 x, .mul y1 x ]

private def verdictExExNotExEq : Formula 0 → Verdict
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    if y3SymCands.any (fun t => polyIdentEq (by omega) (substVar 0 t a) (substVar 0 t b)) then .unsat
    else
      verdictOfFindNat 3 fun cx =>
        let ac := substFreeConst cx a; let bc := substFreeConst cx b
        ([0, 1] : List Nat).any fun cy1 =>
          let a1 := substVar 2 (constTerm cy1) ac; let b1 := substVar 2 (constTerm cy1) bc
          ([0, 1, 2, 3, 4] : List Nat).any fun cy2 =>
            polyStrictNeq (by omega) (substVar 1 (constTerm cy2) a1) (substVar 1 (constTerm cy2) b1)
  | _ => .unknown

private theorem verdictExExNotExEq_sound (φ : Formula 0) :
    (verdictExExNotExEq φ).Holds φ := by
  match φ with
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    simp only [verdictExExNotExEq]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨t, htmem, hid⟩ := h
      have hm0 : mentionsVar 0 t = false := by
        simp only [y3SymCands, List.mem_cons, List.not_mem_nil, or_false] at htmem
        rcases htmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      intro x ⟨y1, y2, hnot⟩
      let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))
      let y3v := t.eval env0
      let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2 (extendEnv y1 (fun _ => x)))
      have hrep : env 0 = t.eval env := by
        simp only [env, extendEnv, y3v]
        exact eval_indep_of_not_mentions 0 t hm0 env0 env
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl | 3 => rfl)
      have heq := polyIdentEq_sound (by omega) _ _ hid env
      rw [eval_substVar 0 t env hrep, eval_substVar 0 t env hrep] at heq
      exact hnot ⟨y3v, heq⟩
    · apply verdictOfFindNat_sound
      intro cx hc
      simp only [List.any_eq_true] at hc
      obtain ⟨cy1, _, cy2, _, hne⟩ := hc
      refine ⟨cy1, cy2, fun ⟨y3, heq⟩ => ?_⟩
      let env : Fin 4 → Nat := extendEnv y3 (extendEnv cy2 (extendEnv cy1 (fun _ => cx)))
      have hne' := polyStrictNeq_sound (by omega) _ _ hne env
      have hrep2 : env 1 = (constTerm cy2).eval env := by simp [env, extendEnv, eval_constTerm]
      have hrep1 : env 2 = (constTerm cy1).eval env := by simp [env, extendEnv, eval_constTerm]
      rw [eval_substVar 1 (constTerm cy2) env hrep2, eval_substVar 1 (constTerm cy2) env hrep2,
          eval_substVar 2 (constTerm cy1) env hrep1, eval_substVar 2 (constTerm cy1) env hrep1,
          eval_substFreeConst cx env rfl, eval_substFreeConst cx env rfl] at hne'
      exact hne' heq
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.not _)))) | .ex (.ex (.not (.ex (.and _ _)))) | .ex (.ex (.not (.ex (.ex _)))) =>
    trivial

def exExNotExEqDecider : Decider :=
  ⟨verdictExExNotExEq, verdictExExNotExEq_sound⟩

/-! ## Decider 40: `exNotExExAndEqWitnessDecider` (`∃y1. ∀y2.∀y3. ¬(e1 ∧ e2)` witness) -/

private def substY1X3 (cy1 cx : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => .var 1
  | .var ⟨2, _⟩ => constTerm cy1
  | .var ⟨3, _⟩ => constTerm cx
  | .succ t => .succ (substY1X3 cy1 cx t)
  | .add a b => .add (substY1X3 cy1 cx a) (substY1X3 cy1 cx b)
  | .mul a b => .mul (substY1X3 cy1 cx a) (substY1X3 cy1 cx b)

private theorem eval_substY1X3 (cy1 cx : Nat) (t : Term 3) (y3 y2 : Nat) :
    (substY1X3 cy1 cx t).eval (extendEnv y3 (fun _ => y2)) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv cy1 (fun _ => cx)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, _⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => simp [substY1X3, eval_constTerm, Term.eval, extendEnv]
    | 3 => simp [substY1X3, eval_constTerm, Term.eval, extendEnv]
  | succ t ih => simp [substY1X3, Term.eval, ih]
  | add a b iha ihb => simp [substY1X3, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY1X3, Term.eval, iha, ihb]

private def verdictExNotExExAndEqWitness : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) =>
    verdictOfFindNat 4 fun cx =>
      ([0, 1, 2] : List Nat).any fun cy1 =>
        pairRefute1 (substY1X3 cy1 cx a1) (substY1X3 cy1 cx b1)
                    (substY1X3 cy1 cx a2) (substY1X3 cy1 cx b2)
  | _ => .unknown

private theorem verdictExNotExExAndEqWitness_sound (φ : Formula 0) :
    (verdictExNotExExAndEqWitness φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) =>
    simp only [verdictExNotExExAndEqWitness]
    apply verdictOfFindNat_sound
    intro cx hc
    simp only [List.any_eq_true] at hc
    obtain ⟨cy1, _, href⟩ := hc
    refine ⟨cy1, fun ⟨y2, y3, h1, h2⟩ => ?_⟩
    let env : Fin 2 → Nat := extendEnv y3 (fun _ => y2)
    have e1 : (substY1X3 cy1 cx a1).eval env = (substY1X3 cy1 cx b1).eval env := by
      rw [eval_substY1X3, eval_substY1X3]; exact h1
    have e2 : (substY1X3 cy1 cx a2).eval env = (substY1X3 cy1 cx b2).eval env := by
      rw [eval_substY1X3, eval_substY1X3]; exact h2
    exact pairRefute1_sound _ _ _ _ href env e1 e2
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.and (.not _) _)))) | .ex (.not (.ex (.ex (.and (.and _ _) _)))) | .ex (.not (.ex (.ex (.and (.ex _) _))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) (.not _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.ex _))))) =>
    trivial

def exNotExExAndEqWitnessDecider : Decider :=
  ⟨verdictExNotExExAndEqWitness, verdictExNotExExAndEqWitness_sound⟩

/-! ## Decider 41: `exConjForceZeroUnsatDecider` (`∃(y1.)(y2.) e1 ∧ e2` via `forcesVarZero` & nested `S(v)=t1*(v*t2)`) -/

private def checkForceZeroRefute1 (i : Fin 2) (a1 b1 a2 b2 : Term 1) : Bool :=
  forcesVarZero (by omega) i a1 b1 &&
  isEqUnsat1Strong (substVar i .zero a2) (substVar i .zero b2)

private theorem checkForceZeroRefute1_sound (i : Fin 2) (a1 b1 a2 b2 : Term 1)
    (h : checkForceZeroRefute1 i a1 b1 a2 b2 = true) (env : Fin 2 → Nat)
    (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  simp only [checkForceZeroRefute1, Bool.and_eq_true] at h
  have hi0 : env i = (.zero : Term 1).eval env := forcesVarZero_sound (by omega) i a1 b1 h.1 env h1
  have hne := isEqUnsat1Strong_sound _ _ h.2 env
  rw [eval_substVar i .zero env hi0, eval_substVar i .zero env hi0] at hne
  exact hne h2

private def checkForceZeroRefute2 (i : Fin 3) (a1 b1 a2 b2 : Term 2) : Bool :=
  forcesVarZero (by omega) i a1 b1 &&
  isEqUnsat2Strong (substVar i .zero a2) (substVar i .zero b2)

private theorem checkForceZeroRefute2_sound (i : Fin 3) (a1 b1 a2 b2 : Term 2)
    (h : checkForceZeroRefute2 i a1 b1 a2 b2 = true) (env : Fin 3 → Nat)
    (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  simp only [checkForceZeroRefute2, Bool.and_eq_true] at h
  have hi0 : env i = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) i a1 b1 h.1 env h1
  have hne := isEqUnsat2Strong_sound _ _ h.2 env
  rw [eval_substVar i .zero env hi0, eval_substVar i .zero env hi0] at hne
  exact hne h2

private def extractFactorVar {d : Nat} (i : Fin (d + 1)) : Term d → Option (Term d)
  | .var j => if j == i then some (.succ .zero) else none
  | .mul a b =>
    match extractFactorVar i a with
    | some q => some (.mul q b)
    | none =>
      match extractFactorVar i b with
      | some q => some (.mul a q)
      | none => none
  | _ => none

private theorem extractFactorVar_sound {d : Nat} (i : Fin (d + 1)) (t q : Term d)
    (h : extractFactorVar i t = some q) (env : Fin (d + 1) → Nat) :
    t.eval env = env i * q.eval env := by
  induction t generalizing q with
  | var j =>
    simp only [extractFactorVar] at h
    split at h
    · rename_i hj; simp only [beq_iff_eq] at hj; cases h; subst hj; simp [Term.eval]
    · cases h
  | mul a b iha ihb =>
    simp only [extractFactorVar] at h
    cases ha : extractFactorVar i a with
    | some qa =>
      simp only [ha, Option.some.injEq] at h; subst h
      simp only [Term.eval, iha qa ha, Nat.mul_assoc]
    | none =>
      simp only [ha] at h
      cases hb : extractFactorVar i b with
      | some qb =>
        simp only [hb, Option.some.injEq] at h; subst h
        simp only [Term.eval, ihb qb hb]
        rw [Nat.mul_left_comm]
      | none => simp [hb] at h
  | zero | succ _ | add _ _ => simp [extractFactorVar] at h

private def checkSuccEqFactor2 (a b : Term 2) : Bool :=
  let oneDir (u v : Term 2) : Bool :=
    match u with
    | .succ (.var i) =>
      match extractFactorVar i v with
      | some q => isEqUnsat2Strong (substVar i (.succ .zero) q) (.succ (.succ .zero))
      | none => false
    | _ => false
  oneDir a b || oneDir b a

private theorem checkSuccEqFactor2_sound (a b : Term 2) (h : checkSuccEqFactor2 a b = true)
    (env : Fin 3 → Nat) : a.eval env ≠ b.eval env := by
  have helper : ∀ u v : Term 2,
      (match u with
       | .succ (.var i) =>
         match extractFactorVar i v with
         | some q => isEqUnsat2Strong (substVar i (.succ .zero) q) (.succ (.succ .zero))
         | none => false
       | _ => false) = true → u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | succ u' =>
      cases u' with
      | var i =>
        cases hq : extractFactorVar i v with
        | none => simp [hq] at hm
        | some q =>
          simp only [hq] at hm
          have hv := extractFactorVar_sound i v q hq env
          simp only [Term.eval] at huv
          rw [hv] at huv
          have ⟨hi1, hq2⟩ := nat_mul_eq_succ (env i) (q.eval env) huv.symm
          have hne := isEqUnsat2Strong_sound _ _ hm env
          have hrep : env i = (.succ .zero : Term 2).eval env := hi1
          rw [eval_substVar i (.succ .zero) env hrep] at hne
          exact hne hq2
      | zero | succ _ | add _ _ | mul _ _ => simp at hm
    | zero | var _ | add _ _ | mul _ _ => simp at hm
  simp only [checkSuccEqFactor2, Bool.or_eq_true] at h
  intro heq
  rcases h with hl | hr
  · exact helper a b hl heq
  · exact helper b a hr heq.symm

private def trySubstSuccFactor2 (a1 b1 a2 b2 : Term 2) : Bool :=
  let oneDir (u v : Term 2) : Bool :=
    match u with
    | .var i => checkSuccEqFactor2 (substVar i v a2) (substVar i v b2)
    | _ => false
  oneDir a1 b1 || oneDir b1 a1

private theorem trySubstSuccFactor2_sound (a1 b1 a2 b2 : Term 2) (h : trySubstSuccFactor2 a1 b1 a2 b2 = true)
    (env : Fin 3 → Nat) (h1 : a1.eval env = b1.eval env) (h2 : a2.eval env = b2.eval env) : False := by
  have helper : ∀ u v : Term 2,
      (match u with | .var i => checkSuccEqFactor2 (substVar i v a2) (substVar i v b2) | _ => false) = true →
      u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | var i =>
      have hne := checkSuccEqFactor2_sound _ _ hm env
      rw [eval_substVar i v env huv, eval_substVar i v env huv] at hne
      exact hne h2
    | zero | succ _ | add _ _ | mul _ _ => simp at hm
  simp only [trySubstSuccFactor2, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact helper a1 b1 hl h1
  · exact helper b1 a1 hr h1.symm

private def verdictExConjForceZeroUnsat : Formula 0 → Verdict
  | .ex (.and (.eq a1 b1) (.eq a2 b2)) =>
    if checkForceZeroRefute1 0 a1 b1 a2 b2 || checkForceZeroRefute1 1 a1 b1 a2 b2 ||
       checkForceZeroRefute1 0 a2 b2 a1 b1 || checkForceZeroRefute1 1 a2 b2 a1 b1 then .unsat
    else .unknown
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    if checkForceZeroRefute2 0 a1 b1 a2 b2 || checkForceZeroRefute2 1 a1 b1 a2 b2 ||
       checkForceZeroRefute2 2 a1 b1 a2 b2 || checkForceZeroRefute2 0 a2 b2 a1 b1 ||
       checkForceZeroRefute2 1 a2 b2 a1 b1 || checkForceZeroRefute2 2 a2 b2 a1 b1 ||
       trySubstSuccFactor2 a1 b1 a2 b2 || trySubstSuccFactor2 a2 b2 a1 b1 then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExConjForceZeroUnsat_sound (φ : Formula 0) :
    (verdictExConjForceZeroUnsat φ).Holds φ := by
  match φ with
  | .ex (.and (.eq a1 b1) (.eq a2 b2)) =>
    simp only [verdictExConjForceZeroUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, h1, h2⟩
      rcases h with ((h0 | h1') | h2') | h3'
      · exact checkForceZeroRefute1_sound 0 a1 b1 a2 b2 h0 _ h1 h2
      · exact checkForceZeroRefute1_sound 1 a1 b1 a2 b2 h1' _ h1 h2
      · exact checkForceZeroRefute1_sound 0 a2 b2 a1 b1 h2' _ h2 h1
      · exact checkForceZeroRefute1_sound 1 a2 b2 a1 b1 h3' _ h2 h1
    · trivial
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) =>
    simp only [verdictExConjForceZeroUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, h1, h2⟩
      rcases h with ((((((h0 | h1') | h2') | h3') | h4') | h5') | h6') | h7'
      · exact checkForceZeroRefute2_sound 0 a1 b1 a2 b2 h0 _ h1 h2
      · exact checkForceZeroRefute2_sound 1 a1 b1 a2 b2 h1' _ h1 h2
      · exact checkForceZeroRefute2_sound 2 a1 b1 a2 b2 h2' _ h1 h2
      · exact checkForceZeroRefute2_sound 0 a2 b2 a1 b1 h3' _ h2 h1
      · exact checkForceZeroRefute2_sound 1 a2 b2 a1 b1 h4' _ h2 h1
      · exact checkForceZeroRefute2_sound 2 a2 b2 a1 b1 h5' _ h2 h1
      · exact trySubstSuccFactor2_sound a1 b1 a2 b2 h6' _ h1 h2
      · exact trySubstSuccFactor2_sound a2 b2 a1 b1 h7' _ h2 h1
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.and (.not _) _) | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.and (.eq _ _) (.not _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _))) =>
    trivial

def exConjForceZeroUnsatDecider : Decider :=
  ⟨verdictExConjForceZeroUnsat, verdictExConjForceZeroUnsat_sound⟩

/-! ## Decider 42: `exSuccDivSelfDecider` (`S(S(S(t))) = k * S(S(t))` UNSAT) -/

private theorem nat_mul_add2_ne_add3 (k t : Nat) : k * (t + 2) ≠ t + 3 := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      have h : (r + 1 + 1) * (t + 2) = r * (t + 2) + (t + 2) + (t + 2) := by
        rw [Nat.succ_mul, Nat.succ_mul]
      omega

private def hasTermFactor {d : Nat} (fac : Term d) : Term d → Bool
  | .mul a b => (Term.mul a b == fac) || hasTermFactor fac a || hasTermFactor fac b
  | t => t == fac

private theorem hasTermFactor_sound {d : Nat} (fac t : Term d) (h : hasTermFactor fac t = true)
    (env : Fin (d + 1) → Nat) : ∃ k, t.eval env = k * fac.eval env := by
  induction t with
  | mul a b iha ihb =>
    simp only [hasTermFactor, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (heq | ha) | hb
    · rw [heq]; exact ⟨1, by simp⟩
    · obtain ⟨k, hk⟩ := iha ha
      exact ⟨k * b.eval env, by simp only [Term.eval, hk]; ac_rfl⟩
    · obtain ⟨k, hk⟩ := ihb hb
      exact ⟨a.eval env * k, by simp only [Term.eval, hk]; ac_rfl⟩
  | zero | var _ | succ _ | add _ _ =>
    simp only [hasTermFactor, beq_iff_eq] at h
    rw [h]; exact ⟨1, by simp⟩

private def isSuccDivSelf {d : Nat} (a b : Term d) : Bool :=
  let oneDir (u v : Term d) : Bool :=
    match u with
    | .succ (.succ (.succ t)) => hasTermFactor (.succ (.succ t)) v
    | _ => false
  oneDir a b || oneDir b a

private theorem isSuccDivSelf_sound {d : Nat} (a b : Term d) (h : isSuccDivSelf a b = true)
    (env : Fin (d + 1) → Nat) : a.eval env ≠ b.eval env := by
  have helper : ∀ u v : Term d,
      (match u with | .succ (.succ (.succ t)) => hasTermFactor (.succ (.succ t)) v | _ => false) = true →
      u.eval env = v.eval env → False := by
    intro u v hm huv
    cases u with
    | succ u1 =>
      cases u1 with
      | succ u2 =>
        cases u2 with
        | succ t =>
          obtain ⟨k, hk⟩ := hasTermFactor_sound (.succ (.succ t)) v hm env
          simp only [Term.eval] at huv hk
          have h2 : t.eval env + 1 + 1 = t.eval env + 2 := by omega
          rw [h2] at hk
          exact nat_mul_add2_ne_add3 k (t.eval env) (by omega)
        | zero | var _ | add _ _ | mul _ _ => simp at hm
      | zero | var _ | add _ _ | mul _ _ => simp at hm
    | zero | var _ | add _ _ | mul _ _ => simp at hm
  simp only [isSuccDivSelf, Bool.or_eq_true] at h
  intro heq
  rcases h with hl | hr
  · exact helper a b hl heq
  · exact helper b a hr heq.symm

private def verdictExSuccDivSelf : Formula 0 → Verdict
  | .ex (.eq a b) => if isSuccDivSelf a b then .unsat else .unknown
  | .ex (.ex (.eq a b)) => if isSuccDivSelf a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictExSuccDivSelf_sound (φ : Formula 0) :
    (verdictExSuccDivSelf φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictExSuccDivSelf]
    split
    · rename_i h; intro x ⟨y1, heq⟩; exact isSuccDivSelf_sound a b h _ heq
    · trivial
  | .ex (.ex (.eq a b)) =>
    simp only [verdictExSuccDivSelf]
    split
    · rename_i h; intro x ⟨y1, y2, heq⟩; exact isSuccDivSelf_sound a b h _ heq
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) => trivial

def exSuccDivSelfDecider : Decider :=
  ⟨verdictExSuccDivSelf, verdictExSuccDivSelf_sound⟩

/-! ## Decider 43: `forall1Ex1ConstWitnessDecider` (`∀y1. ∃y2. a=b` witness via `y2 = t(y1)`) -/

private def y2OfY1Cands2 : List (Term 2) :=
  let y1 : Term 2 := .var 1
  [ .zero, .succ .zero, y1, .succ y1, .succ (.succ y1), .add y1 y1, .succ (.add y1 y1), .mul y1 y1 ]

private def verdictForall1Ex1ConstWitness : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    verdictOfFindNat 8 fun c =>
      let ac := substFreeConst c a
      let bc := substFreeConst c b
      y2OfY1Cands2.any fun t =>
        polyIdentEq (by omega) (substVar 0 t ac) (substVar 0 t bc)
  | _ => .unknown

private theorem verdictForall1Ex1ConstWitness_sound (φ : Formula 0) :
    (verdictForall1Ex1ConstWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    simp only [verdictForall1Ex1ConstWitness]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, hno⟩
    simp only [List.any_eq_true] at hc
    obtain ⟨t, htmem, hid⟩ := hc
    have hm0 : mentionsVar 0 t = false := by
      simp only [y2OfY1Cands2, List.mem_cons, List.not_mem_nil, or_false] at htmem
      rcases htmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv y1 (fun _ => c))
    let y2v := t.eval env0
    let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1 (fun _ => c))
    have hrep : env 0 = t.eval env := by
      simp only [env, extendEnv, y2v]
      exact eval_indep_of_not_mentions 0 t hm0 env0 env
        (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
    have heq := polyIdentEq_sound (by omega) _ _ hid env
    rw [eval_substVar 0 t env hrep, eval_substVar 0 t env hrep,
        eval_substFreeConst c env rfl, eval_substFreeConst c env rfl] at heq
    exact hno ⟨y2v, heq⟩
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _)))) =>
    trivial

def forall1Ex1ConstWitnessDecider : Decider :=
  ⟨verdictForall1Ex1ConstWitness, verdictForall1Ex1ConstWitness_sound⟩

/-! ## Decider 44: `exForallExModAndForceUnsatDecider` (`∃y1. ∀y2. ∃y3. a=b` UNSAT via `y2=0,1,2`) -/

private def substY2To2 (c : Nat) : Term 3 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => constTerm c
  | .var ⟨2, _⟩ => .var 1
  | .var ⟨3, _⟩ => .var 2
  | .succ t => .succ (substY2To2 c t)
  | .add a b => .add (substY2To2 c a) (substY2To2 c b)
  | .mul a b => .mul (substY2To2 c a) (substY2To2 c b)

private theorem eval_substY2To2 (c : Nat) (t : Term 3) (y3 y1 x : Nat) :
    (substY2To2 c t).eval (extendEnv y3 (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv y3 (extendEnv c (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, _⟩
    match i with
    | 0 => rfl
    | 1 => simp [substY2To2, eval_constTerm, Term.eval, extendEnv]
    | 2 => rfl
    | 3 => rfl
  | succ t ih => simp [substY2To2, Term.eval, ih]
  | add a b iha ihb => simp [substY2To2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY2To2, Term.eval, iha, ihb]

private def mod2PairConflict (a0 b0 a1 b1 : Term 2) : Bool :=
  ([0, 1] : List Nat).all fun y1 =>
    ([0, 1] : List Nat).all fun x =>
      let ok0 := ([0, 1] : List Nat).any fun y3 =>
        let env : Fin 3 → Nat := extendEnv y3 (extendEnv y1 (fun _ => x))
        a0.eval env % 2 == b0.eval env % 2
      let ok1 := ([0, 1] : List Nat).any fun y3 =>
        let env : Fin 3 → Nat := extendEnv y3 (extendEnv y1 (fun _ => x))
        a1.eval env % 2 == b1.eval env % 2
      !(ok0 && ok1)

private theorem mod2PairConflict_sound (a0 b0 a1 b1 : Term 2) (h : mod2PairConflict a0 b0 a1 b1 = true)
    (y1 x y3a y3b : Nat)
    (heq0 : a0.eval (extendEnv y3a (extendEnv y1 (fun _ => x))) =
            b0.eval (extendEnv y3a (extendEnv y1 (fun _ => x))))
    (heq1 : a1.eval (extendEnv y3b (extendEnv y1 (fun _ => x))) =
            b1.eval (extendEnv y3b (extendEnv y1 (fun _ => x)))) : False := by
  simp only [mod2PairConflict, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h
  have hy1m : y1 % 2 = 0 ∨ y1 % 2 = 1 := by omega
  have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have h3a : y3a % 2 = 0 ∨ y3a % 2 = 1 := by omega
  have h3b : y3b % 2 = 0 ∨ y3b % 2 = 1 := by omega
  have hboth := h (y1 % 2) hy1m (x % 2) hxm
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hboth
  have congr0 : ∀ t : Term 2,
      t.eval (extendEnv y3a (extendEnv y1 (fun _ => x))) % 2 =
      t.eval (extendEnv (y3a % 2) (extendEnv (y1 % 2) (fun _ => x % 2))) % 2 :=
    eval_mod_congr 2 _ _ (fun ⟨i, _⟩ => by match i with | 0 => simp [extendEnv] | 1 => simp [extendEnv] | 2 => simp [extendEnv])
  have congr1 : ∀ t : Term 2,
      t.eval (extendEnv y3b (extendEnv y1 (fun _ => x))) % 2 =
      t.eval (extendEnv (y3b % 2) (extendEnv (y1 % 2) (fun _ => x % 2))) % 2 :=
    eval_mod_congr 2 _ _ (fun ⟨i, _⟩ => by match i with | 0 => simp [extendEnv] | 1 => simp [extendEnv] | 2 => simp [extendEnv])
  rcases hboth with hno0 | hno1
  · simp only [List.any_eq_false, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hno0
    exact hno0 (y3a % 2) h3a (by rw [← congr0 a0, ← congr0 b0, heq0])
  · simp only [List.any_eq_false, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hno1
    exact hno1 (y3b % 2) h3b (by rw [← congr1 a1, ← congr1 b1, heq1])

private def forcesVar2To2 (v : Nat) (a b : Term 2) : Bool :=
  match v with
  | 0 => isEqUnsat2Case (substVar 2 (.succ (.var 2)) a) (substVar 2 (.succ (.var 2)) b)
  | 1 => isEqUnsat2Case (substVar 2 .zero a) (substVar 2 .zero b) &&
         isEqUnsat2Case (substVar 2 (.succ (.succ (.var 2))) a) (substVar 2 (.succ (.succ (.var 2))) b)
  | _ => false

private theorem forcesVar2To2_sound (v : Nat) (a b : Term 2) (h : forcesVar2To2 v a b = true)
    (env : Fin 3 → Nat) (heq : a.eval env = b.eval env) : env 2 = v := by
  have shiftCheck : ∀ (rep : Term 2),
      isEqUnsat2Case (substVar 2 rep a) (substVar 2 rep b) = true →
      ∀ env' : Fin 3 → Nat, (fun i => if i = 2 then rep.eval env' else env' i) = env → False := by
    intro rep hu env' hfun
    have hne := isEqUnsat2Case_sound _ _ hu env'
    rw [eval_substVar_upd 2 rep env' a, eval_substVar_upd 2 rep env' b, hfun] at hne
    exact hne heq
  match v with
  | 0 =>
    simp only [forcesVar2To2] at h
    cases hx : env 2 with
    | zero => rfl
    | succ k =>
      let env' : Fin 3 → Nat := fun i => if i == 2 then k else env i
      exact False.elim (shiftCheck (.succ (.var 2)) h env' (by
        funext i; by_cases hi : i = 2
        · subst hi; simp [Term.eval, env', hx]
        · simp [hi, env']))
  | 1 =>
    simp only [forcesVar2To2, Bool.and_eq_true] at h
    cases hx : env 2 with
    | zero =>
      exact False.elim (shiftCheck .zero h.1 env (by
        funext i; by_cases hi : i = 2
        · subst hi; simp [Term.eval, hx]
        · simp [hi]))
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        let env' : Fin 3 → Nat := fun i => if i == 2 then m else env i
        exact False.elim (shiftCheck (.succ (.succ (.var 2))) h.2 env' (by
          funext i; by_cases hi : i = 2
          · subst hi; simp [Term.eval, env', hx]
          · simp [hi, env']))
  | v + 2 => simp [forcesVar2To2] at h

private def refuteTriple2 (a0 b0 a1 b1 a2 b2 : Term 2) : Bool :=
  isEqUnsat2Strong a0 b0 || isEqUnsat2Strong a1 b1 || isEqUnsat2Strong a2 b2 ||
  mod2PairConflict a0 b0 a1 b1 ||
  (forcesVar2To2 0 a1 b1 && (isEqUnsat2Strong (substVar 2 .zero a0) (substVar 2 .zero b0) ||
                             isEqUnsat2Strong (substVar 2 .zero a2) (substVar 2 .zero b2))) ||
  (forcesVar2To2 1 a1 b1 && (isEqUnsat2Strong (substVar 2 (.succ .zero) a0) (substVar 2 (.succ .zero) b0) ||
                             isEqUnsat2Strong (substVar 2 (.succ .zero) a2) (substVar 2 (.succ .zero) b2)))

private theorem refuteTriple2_sound (a0 b0 a1 b1 a2 b2 : Term 2) (h : refuteTriple2 a0 b0 a1 b1 a2 b2 = true)
    (y1 x y3a y3b y3c : Nat)
    (heq0 : a0.eval (extendEnv y3a (extendEnv y1 (fun _ => x))) =
            b0.eval (extendEnv y3a (extendEnv y1 (fun _ => x))))
    (heq1 : a1.eval (extendEnv y3b (extendEnv y1 (fun _ => x))) =
            b1.eval (extendEnv y3b (extendEnv y1 (fun _ => x))))
    (heq2 : a2.eval (extendEnv y3c (extendEnv y1 (fun _ => x))) =
            b2.eval (extendEnv y3c (extendEnv y1 (fun _ => x)))) : False := by
  simp only [refuteTriple2, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((u0 | u1) | u2) | hm) | ⟨fx0, r0 | r2⟩) | ⟨fx1, r0 | r2⟩
  · exact isEqUnsat2Strong_sound _ _ u0 _ heq0
  · exact isEqUnsat2Strong_sound _ _ u1 _ heq1
  · exact isEqUnsat2Strong_sound _ _ u2 _ heq2
  · exact mod2PairConflict_sound _ _ _ _ hm y1 x y3a y3b heq0 heq1
  · have hx : x = 0 := forcesVar2To2_sound 0 a1 b1 fx0 (extendEnv y3b (extendEnv y1 (fun _ => x))) heq1
    subst hx
    have hne := isEqUnsat2Strong_sound _ _ r0 (extendEnv y3a (extendEnv y1 (fun _ => 0)))
    rw [eval_substVar 2 .zero _ rfl, eval_substVar 2 .zero _ rfl] at hne; exact hne heq0
  · have hx : x = 0 := forcesVar2To2_sound 0 a1 b1 fx0 (extendEnv y3b (extendEnv y1 (fun _ => x))) heq1
    subst hx
    have hne := isEqUnsat2Strong_sound _ _ r2 (extendEnv y3c (extendEnv y1 (fun _ => 0)))
    rw [eval_substVar 2 .zero _ rfl, eval_substVar 2 .zero _ rfl] at hne; exact hne heq2
  · have hx : x = 1 := forcesVar2To2_sound 1 a1 b1 fx1 (extendEnv y3b (extendEnv y1 (fun _ => x))) heq1
    subst hx
    have hne := isEqUnsat2Strong_sound _ _ r0 (extendEnv y3a (extendEnv y1 (fun _ => 1)))
    rw [eval_substVar 2 (.succ .zero) _ rfl, eval_substVar 2 (.succ .zero) _ rfl] at hne; exact hne heq0
  · have hx : x = 1 := forcesVar2To2_sound 1 a1 b1 fx1 (extendEnv y3b (extendEnv y1 (fun _ => x))) heq1
    subst hx
    have hne := isEqUnsat2Strong_sound _ _ r2 (extendEnv y3c (extendEnv y1 (fun _ => 1)))
    rw [eval_substVar 2 (.succ .zero) _ rfl, eval_substVar 2 (.succ .zero) _ rfl] at hne; exact hne heq2

private def verdictExForallExModAndForceUnsat : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    let a0 := substY2To2 0 a; let b0 := substY2To2 0 b
    let a1 := substY2To2 1 a; let b1 := substY2To2 1 b
    let a2 := substY2To2 2 a; let b2 := substY2To2 2 b
    if refuteTriple2 a0 b0 a1 b1 a2 b2 ||
       (forcesVar1To2 0 a0 b0 &&
        refuteTriple2 (substVar 1 .zero a0) (substVar 1 .zero b0)
                      (substVar 1 .zero a1) (substVar 1 .zero b1)
                      (substVar 1 .zero a2) (substVar 1 .zero b2)) then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExForallExModAndForceUnsat_sound (φ : Formula 0) :
    (verdictExForallExModAndForceUnsat φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictExForallExModAndForceUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro x ⟨y1, hall⟩
      have getY3 : ∀ c : Nat, ∃ y3, (substY2To2 c a).eval (extendEnv y3 (extendEnv y1 (fun _ => x))) =
                                    (substY2To2 c b).eval (extendEnv y3 (extendEnv y1 (fun _ => x))) := by
        intro c
        have ⟨y3, hy3⟩ := Classical.byContradiction fun hne => hall ⟨c, hne⟩
        exact ⟨y3, by rw [eval_substY2To2, eval_substY2To2]; exact hy3⟩
      obtain ⟨y3a, heq0⟩ := getY3 0
      obtain ⟨y3b, heq1⟩ := getY3 1
      obtain ⟨y3c, heq2⟩ := getY3 2
      rcases h with h1 | ⟨fy1, h2⟩
      · exact refuteTriple2_sound _ _ _ _ _ _ h1 y1 x y3a y3b y3c heq0 heq1 heq2
      · have hy1 : y1 = 0 := forcesVar1To2_sound 0 _ _ fy1 (extendEnv y3a (extendEnv y1 (fun _ => x))) heq0
        subst hy1
        have e0 : (substVar 1 .zero (substY2To2 0 a)).eval (extendEnv y3a (extendEnv 0 (fun _ => x))) =
                  (substVar 1 .zero (substY2To2 0 b)).eval (extendEnv y3a (extendEnv 0 (fun _ => x))) := by
          rw [eval_substVar 1 .zero _ rfl, eval_substVar 1 .zero _ rfl]; exact heq0
        have e1 : (substVar 1 .zero (substY2To2 1 a)).eval (extendEnv y3b (extendEnv 0 (fun _ => x))) =
                  (substVar 1 .zero (substY2To2 1 b)).eval (extendEnv y3b (extendEnv 0 (fun _ => x))) := by
          rw [eval_substVar 1 .zero _ rfl, eval_substVar 1 .zero _ rfl]; exact heq1
        have e2 : (substVar 1 .zero (substY2To2 2 a)).eval (extendEnv y3c (extendEnv 0 (fun _ => x))) =
                  (substVar 1 .zero (substY2To2 2 b)).eval (extendEnv y3c (extendEnv 0 (fun _ => x))) := by
          rw [eval_substVar 1 .zero _ rfl, eval_substVar 1 .zero _ rfl]; exact heq2
        exact refuteTriple2_sound _ _ _ _ _ _ h2 0 x y3a y3b y3c e0 e1 e2
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _))))) =>
    trivial

def exForallExModAndForceUnsatDecider : Decider :=
  ⟨verdictExForallExModAndForceUnsat, verdictExForallExModAndForceUnsat_sound⟩

/-! ## Decider 45: `notExExQuadAndParityUnsatDecider` (`¬∃y1.∃y2. a=b` via quad / 0-S / parity sym witness) -/

private def poly2Deg2Cands : List (Term 2) :=
  let x : Term 2 := .var 2
  let x2 : Term 2 := .mul x x
  [ .zero, .succ .zero, .succ (.succ .zero), x, .succ x, .succ (.succ x), .succ (.succ (.succ x))
  , .add x x, .succ (.add x x), .succ (.succ (.add x x))
  , x2, .succ x2, .add x2 x, .add x2 (.add x x), .add (.add x2 x2) x
  , .add (.add x2 x2) (.add (.add x x) (.succ .zero))
  , .add (.add x2 x2) (.add (.add x (.add x x)) (.succ .zero))
  , .add (.add x2 x2) (.add (.add x (.add x x)) (.succ (.succ .zero)))
  , .add (.add x2 x2) (.add (.add x (.add x (.add x (.add x x)))) (.succ (.succ (.succ .zero))))
  , .add (.mul x2 x2) (.add (.mul x2 x) x2) ]

private def hasPoly2SymPair (a b : Term 2) : Bool :=
  poly2Deg2Cands.any fun t1 =>
    let a1 := substVar 1 t1 a; let b1 := substVar 1 t1 b
    poly2Deg2Cands.any fun t2 =>
      polyIdentEq (by omega) (substVar 0 t2 a1) (substVar 0 t2 b1)

private theorem hasPoly2SymPair_sound (a b : Term 2) (h : hasPoly2SymPair a b = true) (x : Nat) :
    ∃ y1 y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
             b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  simp only [hasPoly2SymPair, List.any_eq_true] at h
  obtain ⟨t1, ht1, t2, ht2, hid⟩ := h
  have hdep : ∀ t ∈ poly2Deg2Cands, mentionsVar 0 t = false ∧ mentionsVar 1 t = false := by
    intro t ht
    simp only [poly2Deg2Cands, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ⟨h10, h11⟩ := hdep t1 ht1
  have ⟨h20, h21⟩ := hdep t2 ht2
  let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
  let y1v := t1.eval env0
  let y2v := t2.eval env0
  let env : Fin 3 → Nat := extendEnv y2v (extendEnv y1v (fun _ => x))
  have indep : ∀ t : Term 2, mentionsVar 0 t = false → mentionsVar 1 t = false →
      t.eval env = t.eval env0 := by
    intro t m0 m1
    have s1 := eval_indep_of_not_mentions 0 t m0 env (extendEnv 0 (extendEnv y1v (fun _ => x)))
      (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
    have s2 := eval_indep_of_not_mentions 1 t m1 (extendEnv 0 (extendEnv y1v (fun _ => x))) env0
      (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl)
    exact s1.trans s2
  have hrep2 : env 0 = t2.eval env := by simp only [env, extendEnv, y2v]; exact (indep t2 h20 h21).symm
  have hrep1 : env 1 = t1.eval env := by simp only [env, extendEnv, y1v]; exact (indep t1 h10 h11).symm
  have heq := polyIdentEq_sound (by omega) _ _ hid env
  rw [eval_substVar 0 t2 env hrep2, eval_substVar 0 t2 env hrep2,
      eval_substVar 1 t1 env hrep1, eval_substVar 1 t1 env hrep1] at heq
  exact ⟨y1v, y2v, heq⟩

private def verdictNotExExQuadAndParityUnsat : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    let x2 : Term 2 := .add (.var 2) (.var 2)
    let x2s : Term 2 := .succ x2
    if hasPoly2SymPair a b ||
       (hasPoly2SymPair (substVar 2 .zero a) (substVar 2 .zero b) &&
        hasPoly2SymPair (substVar 2 (.succ (.var 2)) a) (substVar 2 (.succ (.var 2)) b)) ||
       (hasPoly2SymPair (substVar 2 x2 a) (substVar 2 x2 b) &&
        hasPoly2SymPair (substVar 2 x2s a) (substVar 2 x2s b)) then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictNotExExQuadAndParityUnsat_sound (φ : Formula 0) :
    (verdictNotExExQuadAndParityUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExExQuadAndParityUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro x hnot
      rcases h with (hd | ⟨h0, hs⟩) | ⟨heven, hodd⟩
      · exact hnot (hasPoly2SymPair_sound a b hd x)
      · cases x with
        | zero =>
          obtain ⟨y1, y2, heq⟩ := hasPoly2SymPair_sound _ _ h0 0
          rw [eval_substVar 2 .zero _ rfl, eval_substVar 2 .zero _ rfl] at heq
          exact hnot ⟨y1, y2, heq⟩
        | succ k =>
          obtain ⟨y1, y2, heq⟩ := hasPoly2SymPair_sound _ _ hs k
          let env' : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => k))
          have hfun : (fun i => if i = 2 then (Term.succ (.var 2)).eval env' else env' i) =
                      extendEnv y2 (extendEnv y1 (fun _ => k + 1)) := by
            funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
          rw [eval_substVar_upd 2 (Term.succ (.var 2)) env' a,
              eval_substVar_upd 2 (Term.succ (.var 2)) env' b, hfun] at heq
          exact hnot ⟨y1, y2, heq⟩
      · let k := x / 2
        by_cases hpar : x % 2 = 0
        · have hx : x = k + k := by omega
          obtain ⟨y1, y2, heq⟩ := hasPoly2SymPair_sound _ _ heven k
          let env' : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => k))
          have hfun : (fun i => if i = 2 then (Term.add (.var 2) (.var 2)).eval env' else env' i) =
                      extendEnv y2 (extendEnv y1 (fun _ => x)) := by
            funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => simp [Term.eval, env', extendEnv, hx]
          rw [eval_substVar_upd 2 (Term.add (.var 2) (.var 2)) env' a,
              eval_substVar_upd 2 (Term.add (.var 2) (.var 2)) env' b, hfun] at heq
          exact hnot ⟨y1, y2, heq⟩
        · have hx : x = (k + k) + 1 := by omega
          obtain ⟨y1, y2, heq⟩ := hasPoly2SymPair_sound _ _ hodd k
          let env' : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => k))
          have hfun : (fun i => if i = 2 then (Term.succ (Term.add (.var 2) (.var 2))).eval env' else env' i) =
                      extendEnv y2 (extendEnv y1 (fun _ => x)) := by
            funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => simp [Term.eval, env', extendEnv, hx]
          rw [eval_substVar_upd 2 (Term.succ (Term.add (.var 2) (.var 2))) env' a,
              eval_substVar_upd 2 (Term.succ (Term.add (.var 2) (.var 2))) env' b, hfun] at heq
          exact hnot ⟨y1, y2, heq⟩
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExExQuadAndParityUnsatDecider : Decider :=
  ⟨verdictNotExExQuadAndParityUnsat, verdictNotExExQuadAndParityUnsat_sound⟩

/-! ## Decider 46: `conicDiscDecider` (`Δ < 0` or `Δ = d * Q²` with `d` non-square) -/

private def verdictConicDisc : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if polyConicUnsat (by omega) 0 a b || polyConicUnsat (by omega) 1 a b then .unsat else .unknown
  | .ex (.ex (.eq a b)) =>
    if polyConicUnsat (by omega) 0 a b || polyConicUnsat (by omega) 1 a b ||
       polyConicUnsat (by omega) 2 a b then .unsat else .unknown
  | .not (.ex (.eq a b)) =>
    verdictOfFindNat 7 fun c =>
      polyConicUnsat (by omega) 0 (substFreeConst c a) (substFreeConst c b)
  | .not (.ex (.ex (.eq a b))) =>
    verdictOfFindNat 7 fun c =>
      polyConicUnsat (by omega) 0 (substFreeConst c a) (substFreeConst c b) ||
      polyConicUnsat (by omega) 1 (substFreeConst c a) (substFreeConst c b)
  | _ => .unknown

private theorem verdictConicDisc_sound (φ : Formula 0) :
    (verdictConicDisc φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictConicDisc]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, heq⟩
      rcases h with h0 | h1
      · exact polyConicUnsat_sound (by omega) 0 a b h0 (extendEnv y1 (fun _ => x)) heq
      · exact polyConicUnsat_sound (by omega) 1 a b h1 (extendEnv y1 (fun _ => x)) heq
    · trivial
  | .ex (.ex (.eq a b)) =>
    simp only [verdictConicDisc]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, heq⟩
      rcases h with (h0 | h1) | h2
      · exact polyConicUnsat_sound (by omega) 0 a b h0 (extendEnv y2 (extendEnv y1 (fun _ => x))) heq
      · exact polyConicUnsat_sound (by omega) 1 a b h1 (extendEnv y2 (extendEnv y1 (fun _ => x))) heq
      · exact polyConicUnsat_sound (by omega) 2 a b h2 (extendEnv y2 (extendEnv y1 (fun _ => x))) heq
    · trivial
  | .not (.ex (.eq a b)) =>
    simp only [verdictConicDisc]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, heq⟩
    have hne := polyConicUnsat_sound (by omega) 0 _ _ hc (extendEnv y1 (fun _ => c))
    rw [eval_substFreeConst c _ rfl, eval_substFreeConst c _ rfl] at hne
    exact hne heq
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictConicDisc]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, y2, heq⟩
    simp only [Bool.or_eq_true] at hc
    rcases hc with h0 | h1
    · have hne := polyConicUnsat_sound (by omega) 0 _ _ h0 (extendEnv y2 (extendEnv y1 (fun _ => c)))
      rw [eval_substFreeConst c _ rfl, eval_substFreeConst c _ rfl] at hne
      exact hne heq
    · have hne := polyConicUnsat_sound (by omega) 1 _ _ h1 (extendEnv y2 (extendEnv y1 (fun _ => c)))
      rw [eval_substFreeConst c _ rfl, eval_substFreeConst c _ rfl] at hne
      exact hne heq
  | .eq _ _ | .and _ _
  | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def conicDiscDecider : Decider :=
  ⟨verdictConicDisc, verdictConicDisc_sound⟩

/-! ## Decider 47: `exNotExExEqSymUnsatDecider` (`∃y1. ∀y2.∀y3. a≠b` UNSAT via 4-case `(y1, x)` sym witness) -/

private def y2y3SymPairs3 : List (Term 3 × Term 3) :=
  let y1 : Term 3 := .var 2
  let x : Term 3 := .var 3
  let sy1 : Term 3 := .succ y1
  let sx : Term 3 := .succ x
  let prod1 : Term 3 := .add (.mul y1 x) (.add y1 x)
  let sprod : Term 3 := .mul sy1 sx
  let sumS : Term 3 := .succ (.add y1 x)
  let y1sx2 : Term 3 := .add (.mul y1 (.mul sx sx)) (.succ sx)
  let xsy12 : Term 3 := .add (.mul x (.mul sy1 sy1)) (.succ sy1)
  let y1sx2_sub : Term 3 := .add (.mul y1 (.mul sx sx)) (.mul x sx)
  let xsy12_sub : Term 3 := .add (.mul x (.mul sy1 sy1)) (.mul y1 sy1)
  let sy1sx2_sub : Term 3 := .add (.mul y1 (.mul sx sx)) (.add (.mul x x) sx)
  let sxsy12_sub : Term 3 := .add (.mul x (.mul sy1 sy1)) (.add (.mul y1 y1) sy1)
  [ (.zero, .zero), (.succ (.succ .zero), .succ .zero), (.succ .zero, .succ (.succ .zero))
  , (.zero, y1), (y1, .zero), (.zero, x), (x, .zero)
  , (.zero, sumS), (sumS, .zero), (.zero, prod1), (prod1, .zero)
  , (prod1, sprod), (sprod, prod1)
  , (.add y1 x, sumS), (sumS, .add y1 x)
  , (.succ (.mul y1 x), .succ (.mul y1 x))
  , (y1sx2, .succ (.mul y1 sx)), (.succ (.mul y1 sx), y1sx2)
  , (xsy12, .succ (.mul x sy1)), (.succ (.mul x sy1), xsy12)
  , (y1sx2_sub, .mul sy1 sx), (xsy12_sub, .mul sx sy1)
  , (sy1sx2_sub, .mul sy1 sx), (sxsy12_sub, .mul sx sy1) ]

private def hasY2Y3SymPair (a b : Term 3) : Bool :=
  y2y3SymPairs3.any fun (t2, t3) =>
    polyIdentEq (by omega) (substVar 0 t3 (substVar 1 t2 a)) (substVar 0 t3 (substVar 1 t2 b))

private theorem hasY2Y3SymPair_sound (a b : Term 3) (h : hasY2Y3SymPair a b = true) (y1 x : Nat) :
    ∃ y2 y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
             b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  simp only [hasY2Y3SymPair, List.any_eq_true] at h
  obtain ⟨⟨t2, t3⟩, hmem, hid⟩ := h
  have hdep : ∀ p ∈ y2y3SymPairs3,
      mentionsVar 0 p.1 = false ∧ mentionsVar 1 p.1 = false ∧
      mentionsVar 0 p.2 = false ∧ mentionsVar 1 p.2 = false := by
    intro p hp
    simp only [y2y3SymPairs3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ⟨m20, m21, m30, m31⟩ := hdep (t2, t3) hmem
  let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))
  let y2v := t2.eval env0
  let y3v := t3.eval env0
  let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
  have indep : ∀ t : Term 3, mentionsVar 0 t = false → mentionsVar 1 t = false →
      t.eval env = t.eval env0 := by
    intro t h0 h1
    have s1 := eval_indep_of_not_mentions 0 t h0 env
      (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x))))
      (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl | 3 => rfl)
    have s2 := eval_indep_of_not_mentions 1 t h1
      (extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))) env0
      (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl | 3 => rfl)
    exact s1.trans s2
  have hrep3 : env 0 = t3.eval env := by simp only [env, extendEnv, y3v]; exact (indep t3 m30 m31).symm
  have hrep2 : env 1 = t2.eval env := by simp only [env, extendEnv, y2v]; exact (indep t2 m20 m21).symm
  have heq := polyIdentEq_sound (by omega) _ _ hid env
  rw [eval_substVar 0 t3 env hrep3, eval_substVar 0 t3 env hrep3,
      eval_substVar 1 t2 env hrep2, eval_substVar 1 t2 env hrep2] at heq
  exact ⟨y2v, y3v, heq⟩

private def verdictExNotExExEqSymUnsat : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if hasY2Y3SymPair a b ||
       (let a00 := substVar 3 .zero (substVar 2 .zero a)
        let b00 := substVar 3 .zero (substVar 2 .zero b)
        let a0s := substVar 3 (.succ (.var 3)) (substVar 2 .zero a)
        let b0s := substVar 3 (.succ (.var 3)) (substVar 2 .zero b)
        let as0 := substVar 3 .zero (substVar 2 (.succ (.var 2)) a)
        let bs0 := substVar 3 .zero (substVar 2 (.succ (.var 2)) b)
        let ass := substVar 3 (.succ (.var 3)) (substVar 2 (.succ (.var 2)) a)
        let bss := substVar 3 (.succ (.var 3)) (substVar 2 (.succ (.var 2)) b)
        hasY2Y3SymPair a00 b00 && hasY2Y3SymPair a0s b0s &&
        hasY2Y3SymPair as0 bs0 && hasY2Y3SymPair ass bss) then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExNotExExEqSymUnsat_sound (φ : Formula 0) :
    (verdictExNotExExEqSymUnsat φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    simp only [verdictExNotExExEqSymUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro x ⟨y1, hnot⟩
      rcases h with hdirect | ⟨⟨⟨h00, h0s⟩, hs0⟩, hss⟩
      · exact hnot (hasY2Y3SymPair_sound a b hdirect y1 x)
      · cases y1 with
        | zero =>
          cases x with
          | zero =>
            obtain ⟨y2, y3, heq⟩ := hasY2Y3SymPair_sound _ _ h00 0 0
            rw [eval_substVar 3 .zero _ rfl, eval_substVar 3 .zero _ rfl,
                eval_substVar 2 .zero _ rfl, eval_substVar 2 .zero _ rfl] at heq
            exact hnot ⟨y2, y3, heq⟩
          | succ x' =>
            obtain ⟨y2, y3, heq⟩ := hasY2Y3SymPair_sound _ _ h0s 0 x'
            let env' : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv 0 (fun _ => x')))
            have hf : (fun i => if i = 3 then (Term.succ (.var 3)).eval env' else env' i) =
                      extendEnv y3 (extendEnv y2 (extendEnv 0 (fun _ => x' + 1))) := by
              funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [eval_substVar_upd 3 (Term.succ (.var 3)) env',
                eval_substVar_upd 3 (Term.succ (.var 3)) env', hf,
                eval_substVar 2 .zero _ rfl, eval_substVar 2 .zero _ rfl] at heq
            exact hnot ⟨y2, y3, heq⟩
        | succ y1' =>
          cases x with
          | zero =>
            obtain ⟨y2, y3, heq⟩ := hasY2Y3SymPair_sound _ _ hs0 y1' 0
            let env' : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1' (fun _ => 0)))
            have hf : (fun i => if i = 2 then (Term.succ (.var 2)).eval env' else env' i) =
                      extendEnv y3 (extendEnv y2 (extendEnv (y1' + 1) (fun _ => 0))) := by
              funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [eval_substVar 3 .zero _ rfl, eval_substVar 3 .zero _ rfl,
                eval_substVar_upd 2 (Term.succ (.var 2)) env',
                eval_substVar_upd 2 (Term.succ (.var 2)) env', hf] at heq
            exact hnot ⟨y2, y3, heq⟩
          | succ x' =>
            obtain ⟨y2, y3, heq⟩ := hasY2Y3SymPair_sound _ _ hss y1' x'
            let env' : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1' (fun _ => x')))
            let env1 : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1' (fun _ => x' + 1)))
            have hf3 : (fun i => if i = 3 then (Term.succ (.var 3)).eval env' else env' i) = env1 := by
              funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            have hf2 : (fun i => if i = 2 then (Term.succ (.var 2)).eval env1 else env1 i) =
                       extendEnv y3 (extendEnv y2 (extendEnv (y1' + 1) (fun _ => x' + 1))) := by
              funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [eval_substVar_upd 3 (Term.succ (.var 3)) env',
                eval_substVar_upd 3 (Term.succ (.var 3)) env', hf3,
                eval_substVar_upd 2 (Term.succ (.var 2)) env1,
                eval_substVar_upd 2 (Term.succ (.var 2)) env1, hf2] at heq
            exact hnot ⟨y2, y3, heq⟩
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _)))) =>
    trivial

def exNotExExEqSymUnsatDecider : Decider :=
  ⟨verdictExNotExExEqSymUnsat, verdictExNotExExEqSymUnsat_sound⟩

/-! ## Decider 48: `exNotExEqCommonFactorDecider` (`∃y1. ¬∃y2. v*S(y2) = v*rhs` UNSAT) -/

private def isCommonFactorSat2 (a b : Term 2) : Bool :=
  let oneDir (u v : Term 2) : Bool :=
    match u with
    | .mul (.var i) (.succ (.var ⟨0, _⟩)) =>
      if i != 0 then
        match extractFactorVar i v with
        | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar i (.succ (.var i)) rhs)
        | none => false
      else false
    | .mul (.succ (.var ⟨0, _⟩)) (.var i) =>
      if i != 0 then
        match extractFactorVar i v with
        | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar i (.succ (.var i)) rhs)
        | none => false
      else false
    | _ => false
  oneDir a b || oneDir b a

private theorem isCommonFactorSat2_sound (a b : Term 2) (h : isCommonFactorSat2 a b = true) (y1 x : Nat) :
    ∃ y2, a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
          b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  have solve : ∀ (i : Fin 3) (rhs : Term 2), i ≠ 0 →
      mentionsVar 0 rhs = false →
      polyStrictNeq (by omega) .zero (substVar i (.succ (.var i)) rhs) = true →
      ∃ y2, (extendEnv y2 (extendEnv y1 (fun _ => x))) i * (y2 + 1) =
            (extendEnv y2 (extendEnv y1 (fun _ => x))) i *
              rhs.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
    intro i rhs hi0 hnm hpos
    let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv y1 (fun _ => x))
    have hval_indep : ∀ y2, (extendEnv y2 (extendEnv y1 (fun _ => x))) i = env0 i := by
      intro y2; rcases i with ⟨iv, _⟩
      match iv with | 0 => exact absurd rfl hi0 | 1 => rfl | 2 => rfl
    by_cases hv0 : env0 i = 0
    · refine ⟨0, ?_⟩; rw [hval_indep 0, hv0]; simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv0
      let r := rhs.eval env0
      have hr_pos : 0 < r := by
        let env' : Fin 3 → Nat := fun j => if j == i then k else env0 j
        have hne := polyStrictNeq_sound (by omega) _ _ hpos env'
        have hfun : (fun j => if j = i then (Term.succ (.var i)).eval env' else env' j) = env0 := by
          funext j; by_cases hj : j = i
          · subst hj; simp [Term.eval, env', hk]
          · simp [hj, env']
        rw [eval_substVar_upd i (Term.succ (.var i)) env' rhs, hfun] at hne
        simp only [Term.eval] at hne
        omega
      refine ⟨r - 1, ?_⟩
      have hind := eval_indep_of_not_mentions 0 rhs hnm
        (extendEnv (r - 1) (extendEnv y1 (fun _ => x))) env0
        (fun ⟨j, _⟩ hj => by match j with | 0 => exact absurd rfl hj | 1 => rfl | 2 => rfl)
      rw [hind, hval_indep (r - 1)]
      congr 1; omega
  have oneDir_sound : ∀ u v : Term 2,
      (match u with
       | .mul (.var i) (.succ (.var ⟨0, _⟩)) =>
         if i != 0 then
           match extractFactorVar i v with
           | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar i (.succ (.var i)) rhs)
           | none => false
         else false
       | .mul (.succ (.var ⟨0, _⟩)) (.var i) =>
         if i != 0 then
           match extractFactorVar i v with
           | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar i (.succ (.var i)) rhs)
           | none => false
         else false
       | _ => false) = true →
      ∃ y2, u.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
            v.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
    intro u v hm
    cases u with
    | mul u1 u2 =>
      cases u1 with
      | var i =>
        cases u2 with
        | succ u2' =>
          cases u2' with
          | var j =>
            rcases j with ⟨jv, _⟩
            match jv with
            | 0 =>
              simp only at hm
              split at hm
              · rename_i hi0
                simp only [bne_iff_ne, ne_eq] at hi0
                cases hq : extractFactorVar i v with
                | none => simp [hq] at hm
                | some rhs =>
                  simp only [hq, Bool.and_eq_true, Bool.not_eq_true'] at hm
                  obtain ⟨y2, hy2⟩ := solve i rhs hi0 hm.1 hm.2
                  refine ⟨y2, ?_⟩
                  rw [extractFactorVar_sound i v rhs hq]
                  exact hy2
              · cases hm
            | 1 | 2 => simp at hm
          | zero | succ _ | add _ _ | mul _ _ => simp at hm
        | zero | var _ | add _ _ | mul _ _ => simp at hm
      | succ u1' =>
        cases u1' with
        | var j =>
          rcases j with ⟨jv, _⟩
          match jv with
          | 0 =>
            cases u2 with
            | var i =>
              simp only at hm
              split at hm
              · rename_i hi0
                simp only [bne_iff_ne, ne_eq] at hi0
                cases hq : extractFactorVar i v with
                | none => simp [hq] at hm
                | some rhs =>
                  simp only [hq, Bool.and_eq_true, Bool.not_eq_true'] at hm
                  obtain ⟨y2, hy2⟩ := solve i rhs hi0 hm.1 hm.2
                  refine ⟨y2, ?_⟩
                  rw [extractFactorVar_sound i v rhs hq]
                  simp only [Term.eval, extendEnv]
                  rw [Nat.mul_comm]
                  exact hy2
              · cases hm
            | zero | succ _ | add _ _ | mul _ _ => simp at hm
          | 1 | 2 => simp at hm
        | zero | succ _ | add _ _ | mul _ _ => simp at hm
      | zero | add _ _ | mul _ _ => simp at hm
    | zero | var _ | succ _ | add _ _ => simp at hm
  simp only [isCommonFactorSat2, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact oneDir_sound a b hl
  · obtain ⟨y2, hy2⟩ := oneDir_sound b a hr
    exact ⟨y2, hy2.symm⟩

private def verdictExNotExEqCommonFactor : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) =>
    if isCommonFactorSat2 a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictExNotExEqCommonFactor_sound (φ : Formula 0) :
    (verdictExNotExEqCommonFactor φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    simp only [verdictExNotExEqCommonFactor]
    split
    · rename_i h
      intro x ⟨y1, hnot⟩
      exact hnot (isCommonFactorSat2_sound a b h y1 x)
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _))) =>
    trivial

def exNotExEqCommonFactorDecider : Decider :=
  ⟨verdictExNotExEqCommonFactor, verdictExNotExEqCommonFactor_sound⟩

/-! ## Decider 49: `exNotEqForceTwoZeroUnsatDecider` (`∃y1.(∃y2.) ¬(a1=b1) ∧ a2=b2` forcing 2 vars to 0) -/

private def checkForceTwoZero2 (i j : Fin 3) (a1 b1 a2 b2 : Term 2) : Bool :=
  forcesVarZero (by omega) i a2 b2 &&
  forcesVarZero (by omega) j a2 b2 &&
  polyIdentEq (by omega) (substVar j .zero (substVar i .zero a1))
                         (substVar j .zero (substVar i .zero b1))

private theorem checkForceTwoZero2_sound (i j : Fin 3) (a1 b1 a2 b2 : Term 2)
    (h : checkForceTwoZero2 i j a1 b1 a2 b2 = true) (env : Fin 3 → Nat)
    (hne1 : a1.eval env ≠ b1.eval env) (heq2 : a2.eval env = b2.eval env) : False := by
  simp only [checkForceTwoZero2, Bool.and_eq_true] at h
  rcases h with ⟨⟨hi, hj⟩, hid⟩
  have hi0 : env i = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) i a2 b2 hi env heq2
  have hj0 : env j = (.zero : Term 2).eval env := forcesVarZero_sound (by omega) j a2 b2 hj env heq2
  have heq := polyIdentEq_sound (by omega) _ _ hid env
  rw [eval_substVar j .zero env hj0, eval_substVar j .zero env hj0,
      eval_substVar i .zero env hi0, eval_substVar i .zero env hi0] at heq
  exact hne1 heq

private def verdictExNotEqForceTwoZeroUnsat : Formula 0 → Verdict
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) =>
    if checkForceTwoZero2 0 1 a1 b1 a2 b2 || checkForceTwoZero2 0 2 a1 b1 a2 b2 ||
       checkForceTwoZero2 1 2 a1 b1 a2 b2 then .unsat
    else .unknown
  | .ex (.and (.not (.eq a1 b1)) (.ex (.eq a2 b2))) =>
    let a1' := lift1To2 a1; let b1' := lift1To2 b1
    if checkForceTwoZero2 0 1 a1' b1' a2 b2 || checkForceTwoZero2 0 2 a1' b1' a2 b2 ||
       checkForceTwoZero2 1 2 a1' b1' a2 b2 then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExNotEqForceTwoZeroUnsat_sound (φ : Formula 0) :
    (verdictExNotEqForceTwoZeroUnsat φ).Holds φ := by
  match φ with
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) =>
    simp only [verdictExNotEqForceTwoZeroUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, hne1, heq2⟩
      rcases h with (h01 | h02) | h12
      · exact checkForceTwoZero2_sound 0 1 a1 b1 a2 b2 h01 _ hne1 heq2
      · exact checkForceTwoZero2_sound 0 2 a1 b1 a2 b2 h02 _ hne1 heq2
      · exact checkForceTwoZero2_sound 1 2 a1 b1 a2 b2 h12 _ hne1 heq2
    · trivial
  | .ex (.and (.not (.eq a1 b1)) (.ex (.eq a2 b2))) =>
    simp only [verdictExNotEqForceTwoZeroUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, hne1, ⟨y2, heq2⟩⟩
      have hne1' : (lift1To2 a1).eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
                   (lift1To2 b1).eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
        rw [eval_lift1To2, eval_lift1To2]; exact hne1
      rcases h with (h01 | h02) | h12
      · exact checkForceTwoZero2_sound 0 1 _ _ a2 b2 h01 _ hne1' heq2
      · exact checkForceTwoZero2_sound 0 2 _ _ a2 b2 h02 _ hne1' heq2
      · exact checkForceTwoZero2_sound 1 2 _ _ a2 b2 h12 _ hne1' heq2
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.and (.eq _ _) _) | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.and (.not (.not _)) _) | .ex (.and (.not (.and _ _)) _) | .ex (.and (.not (.ex _)) _)
  | .ex (.and (.not (.eq _ _)) (.eq _ _)) | .ex (.and (.not (.eq _ _)) (.not _)) | .ex (.and (.not (.eq _ _)) (.and _ _))
  | .ex (.and (.not (.eq _ _)) (.ex (.not _))) | .ex (.and (.not (.eq _ _)) (.ex (.and _ _))) | .ex (.and (.not (.eq _ _)) (.ex (.ex _)))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.not (.not _)) _)) | .ex (.ex (.and (.not (.and _ _)) _)) | .ex (.ex (.and (.not (.ex _)) _))
  | .ex (.ex (.and (.not (.eq _ _)) (.not _))) | .ex (.ex (.and (.not (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.not (.eq _ _)) (.ex _))) =>
    trivial

def exNotEqForceTwoZeroUnsatDecider : Decider :=
  ⟨verdictExNotEqForceTwoZeroUnsat, verdictExNotEqForceTwoZeroUnsat_sound⟩

/-! ## Decider 50: `forall1Ex1NotEqEqUnsatDecider` (`∀y1. ∃y2. ¬(a1=b1) ∧ a2=b2` UNSAT) -/

private def y1AntiCands2 : List (Term 2) :=
  let x : Term 2 := .var 2
  [ .zero, .succ .zero, x, .succ x, .succ (.succ x), .add x x, .mul x x ]

private def verdictForall1Ex1NotEqEqUnsat : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
    if y1AntiCands2.any (fun t1 =>
         let a1' := substVar 1 t1 a1; let b1' := substVar 1 t1 b1
         let a2' := substVar 1 t1 a2; let b2' := substVar 1 t1 b2
         let checkIso (u v : Term 2) : Bool :=
           match u with
           | .var ⟨0, _⟩ => !mentionsVar 0 v && polyIdentEq (by omega) (substVar 0 v a1') (substVar 0 v b1')
           | _ => false
         checkIso a2' b2' || checkIso b2' a2') then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictForall1Ex1NotEqEqUnsat_sound (φ : Formula 0) :
    (verdictForall1Ex1NotEqEqUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
    simp only [verdictForall1Ex1NotEqEqUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.or_eq_true] at h
      obtain ⟨t1, ht1mem, hiso⟩ := h
      have hm1 : mentionsVar 0 t1 = false ∧ mentionsVar 1 t1 = false := by
        simp only [y1AntiCands2, List.mem_cons, List.not_mem_nil, or_false] at ht1mem
        rcases ht1mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      intro x hall
      let env0 : Fin 3 → Nat := extendEnv 0 (extendEnv 0 (fun _ => x))
      let y1v := t1.eval env0
      apply hall
      refine ⟨y1v, fun ⟨y2, hne1, heq2⟩ => ?_⟩
      let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1v (fun _ => x))
      have hrep1 : env 1 = t1.eval env := by
        simp only [env, extendEnv, y1v]
        have s1 := eval_indep_of_not_mentions 0 t1 hm1.1 env0 (extendEnv y2 (extendEnv 0 (fun _ => x)))
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
        have s2 := eval_indep_of_not_mentions 1 t1 hm1.2 (extendEnv y2 (extendEnv 0 (fun _ => x))) env
          (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl)
        exact s1.trans s2
      have hne1' : (substVar 1 t1 a1).eval env ≠ (substVar 1 t1 b1).eval env := by
        rw [eval_substVar 1 t1 env hrep1, eval_substVar 1 t1 env hrep1]; exact hne1
      have heq2' : (substVar 1 t1 a2).eval env = (substVar 1 t1 b2).eval env := by
        rw [eval_substVar 1 t1 env hrep1, eval_substVar 1 t1 env hrep1]; exact heq2
      have helper : ∀ u v : Term 2,
          (match u with
           | .var ⟨0, _⟩ => !mentionsVar 0 v &&
               polyIdentEq (by omega) (substVar 0 v (substVar 1 t1 a1)) (substVar 0 v (substVar 1 t1 b1))
           | _ => false) = true → u.eval env = v.eval env → False := by
        intro u v hm huv
        cases u with
        | var i =>
          rcases i with ⟨iv, _⟩
          match iv with
          | 0 =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
            have heq := polyIdentEq_sound (by omega) _ _ hm.2 env
            rw [eval_substVar 0 v env huv, eval_substVar 0 v env huv] at heq
            exact hne1' heq
          | 1 | 2 => simp at hm
        | zero | succ _ | add _ _ | mul _ _ => simp at hm
      rcases hiso with hl | hr
      · exact helper _ _ hl heq2'
      · exact helper _ _ hr heq2'.symm
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.and (.eq _ _) _)))) | .not (.ex (.not (.ex (.and (.and _ _) _)))) | .not (.ex (.not (.ex (.and (.ex _) _))))
  | .not (.ex (.not (.ex (.and (.not (.not _)) _)))) | .not (.ex (.not (.ex (.and (.not (.and _ _)) _)))) | .not (.ex (.not (.ex (.and (.not (.ex _)) _))))
  | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.not _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.ex _))))) =>
    trivial

def forall1Ex1NotEqEqUnsatDecider : Decider :=
  ⟨verdictForall1Ex1NotEqEqUnsat, verdictForall1Ex1NotEqEqUnsat_sound⟩

/-! ## Decider 51: `exForall2AndEqUnsatDecider` (`∃y1. ∀y2.∀y3. (e1 ∧ e2)` UNSAT via `(0,0)` & `(1,1)`) -/

private def substY2Y3To1 (cy2 cy3 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => constTerm cy3
  | .var ⟨1, _⟩ => constTerm cy2
  | .var ⟨2, _⟩ => .var 0
  | .var ⟨3, _⟩ => .var 1
  | .succ t => .succ (substY2Y3To1 cy2 cy3 t)
  | .add a b => .add (substY2Y3To1 cy2 cy3 a) (substY2Y3To1 cy2 cy3 b)
  | .mul a b => .mul (substY2Y3To1 cy2 cy3 a) (substY2Y3To1 cy2 cy3 b)

private theorem eval_substY2Y3To1 (cy2 cy3 : Nat) (t : Term 3) (y1 x : Nat) :
    (substY2Y3To1 cy2 cy3 t).eval (extendEnv y1 (fun _ => x)) =
    t.eval (extendEnv cy3 (extendEnv cy2 (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, _⟩
    match i with
    | 0 => simp [substY2Y3To1, eval_constTerm, Term.eval, extendEnv]
    | 1 => simp [substY2Y3To1, eval_constTerm, Term.eval, extendEnv]
    | 2 => rfl
    | 3 => rfl
  | succ t ih => simp [substY2Y3To1, Term.eval, ih]
  | add a b iha ihb => simp [substY2Y3To1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY2Y3To1, Term.eval, iha, ihb]

private def verdictExForall2AndEqUnsat : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.not (.and (.eq a1 b1) (.eq a2 b2)))))) =>
    let a1_0 := substY2Y3To1 0 0 a1; let b1_0 := substY2Y3To1 0 0 b1
    let a2_0 := substY2Y3To1 0 0 a2; let b2_0 := substY2Y3To1 0 0 b2
    let a1_1 := substY2Y3To1 1 1 a1; let b1_1 := substY2Y3To1 1 1 b1
    let a2_1 := substY2Y3To1 1 1 a2; let b2_1 := substY2Y3To1 1 1 b2
    if pairRefute1 a1_0 b1_0 a1_1 b1_1 || pairRefute1 a2_0 b2_0 a2_1 b2_1 ||
       pairRefute1 a1_0 b1_0 a2_0 b2_0 || pairRefute1 a1_1 b1_1 a2_1 b2_1 then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExForall2AndEqUnsat_sound (φ : Formula 0) :
    (verdictExForall2AndEqUnsat φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.not (.and (.eq a1 b1) (.eq a2 b2)))))) =>
    simp only [verdictExForall2AndEqUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, hall⟩
      have h00 : a1.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) =
                 b1.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) ∧
                 a2.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) =
                 b2.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))) :=
        Classical.byContradiction fun hne => hall ⟨0, 0, hne⟩
      have h11 : a1.eval (extendEnv 1 (extendEnv 1 (extendEnv y1 (fun _ => x)))) =
                 b1.eval (extendEnv 1 (extendEnv 1 (extendEnv y1 (fun _ => x)))) ∧
                 a2.eval (extendEnv 1 (extendEnv 1 (extendEnv y1 (fun _ => x)))) =
                 b2.eval (extendEnv 1 (extendEnv 1 (extendEnv y1 (fun _ => x)))) :=
        Classical.byContradiction fun hne => hall ⟨1, 1, hne⟩
      let env : Fin 2 → Nat := extendEnv y1 (fun _ => x)
      have e10 : (substY2Y3To1 0 0 a1).eval env = (substY2Y3To1 0 0 b1).eval env := by
        rw [eval_substY2Y3To1, eval_substY2Y3To1]; exact h00.1
      have e20 : (substY2Y3To1 0 0 a2).eval env = (substY2Y3To1 0 0 b2).eval env := by
        rw [eval_substY2Y3To1, eval_substY2Y3To1]; exact h00.2
      have e11 : (substY2Y3To1 1 1 a1).eval env = (substY2Y3To1 1 1 b1).eval env := by
        rw [eval_substY2Y3To1, eval_substY2Y3To1]; exact h11.1
      have e21 : (substY2Y3To1 1 1 a2).eval env = (substY2Y3To1 1 1 b2).eval env := by
        rw [eval_substY2Y3To1, eval_substY2Y3To1]; exact h11.2
      rcases h with ((p1 | p2) | p3) | p4
      · exact pairRefute1_sound _ _ _ _ p1 env e10 e11
      · exact pairRefute1_sound _ _ _ _ p2 env e20 e21
      · exact pairRefute1_sound _ _ _ _ p3 env e10 e20
      · exact pairRefute1_sound _ _ _ _ p4 env e11 e21
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.not (.eq _ _))))) | .ex (.not (.ex (.ex (.not (.not _))))) | .ex (.not (.ex (.ex (.not (.ex _)))))
  | .ex (.not (.ex (.ex (.not (.and (.not _) _))))) | .ex (.not (.ex (.ex (.not (.and (.and _ _) _))))) | .ex (.not (.ex (.ex (.not (.and (.ex _) _)))))
  | .ex (.not (.ex (.ex (.not (.and (.eq _ _) (.not _)))))) | .ex (.not (.ex (.ex (.not (.and (.eq _ _) (.and _ _)))))) | .ex (.not (.ex (.ex (.not (.and (.eq _ _) (.ex _)))))) =>
    trivial

def exForall2AndEqUnsatDecider : Decider :=
  ⟨verdictExForall2AndEqUnsat, verdictExForall2AndEqUnsat_sound⟩

/-! ## Decider 52: `exNotExExAndNotEqEqUnsatDecider` (`∃y1. ¬∃y2.∃y3. ¬(a1=b1) ∧ a2=b2` UNSAT) -/

private def tryIsoNotEqEq3 (a1 b1 u v : Term 3) : Bool :=
  match u with
  | .var i =>
    if (i == 0 || i == 1) && !mentionsVar i v then
      let other : Fin 4 := if i == 0 then 1 else 0
      let a1s := substVar i v a1; let b1s := substVar i v b1
      ([Term.zero, Term.succ .zero, Term.succ v] : List (Term 3)).any fun tOther =>
        !mentionsVar other tOther && !mentionsVar i tOther &&
        polyStrictNeq (by omega) (substVar other tOther a1s) (substVar other tOther b1s)
    else false
  | _ => false

private theorem tryIsoNotEqEq3_sound (a1 b1 u v : Term 3) (hm : tryIsoNotEqEq3 a1 b1 u v = true)
    (y1 x : Nat) :
    ∃ y2 y3, a1.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) ≠
             b1.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) ∧
             u.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
             v.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  cases u with
  | var i =>
    simp only [tryIsoNotEqEq3] at hm
    split at hm
    · rename_i hnv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnv
      rcases hnv with ⟨hi01, hnv⟩
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
      obtain ⟨tOther, _, ⟨hno, hni⟩, hne⟩ := hm
      rcases hi01 with rfl | rfl
      · let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))
        let y2v := tOther.eval env0
        let env1 : Fin 4 → Nat := extendEnv 0 (extendEnv y2v (extendEnv y1 (fun _ => x)))
        let y3v := v.eval env1
        let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
        have hrep3 : env 0 = v.eval env := by
          simp only [env, extendEnv, y3v]
          exact eval_indep_of_not_mentions 0 v hnv env1 env
            (fun ⟨k, _⟩ hk => by match k with | 0 => exact absurd rfl hk | 1 => rfl | 2 => rfl | 3 => rfl)
        have hrep2 : env 1 = tOther.eval env := by
          simp only [env, extendEnv, y2v]
          have s1 := eval_indep_of_not_mentions 0 tOther hni env0
            (extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x))))
            (fun ⟨k, _⟩ hk => by match k with | 0 => exact absurd rfl hk | 1 => rfl | 2 => rfl | 3 => rfl)
          have s2 := eval_indep_of_not_mentions 1 tOther hno
            (extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x)))) env
            (fun ⟨k, _⟩ hk => by match k with | 0 => rfl | 1 => exact absurd rfl hk | 2 => rfl | 3 => rfl)
          exact s1.trans s2
        refine ⟨y2v, y3v, ?_, hrep3⟩
        have hne' := polyStrictNeq_sound (by omega) _ _ hne env
        simp only [beq_self_eq_true, ↓reduceIte] at hne'
        rw [eval_substVar 1 tOther env hrep2, eval_substVar 1 tOther env hrep2,
            eval_substVar 0 v env hrep3, eval_substVar 0 v env hrep3] at hne'
        exact hne'
      · let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ => x)))
        let y3v := tOther.eval env0
        let env1 : Fin 4 → Nat := extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x)))
        let y2v := v.eval env1
        let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2v (extendEnv y1 (fun _ => x)))
        have hrep2 : env 1 = v.eval env := by
          simp only [env, extendEnv, y2v]
          exact eval_indep_of_not_mentions 1 v hnv env1 env
            (fun ⟨k, _⟩ hk => by match k with | 0 => rfl | 1 => exact absurd rfl hk | 2 => rfl | 3 => rfl)
        have hrep3 : env 0 = tOther.eval env := by
          simp only [env, extendEnv, y3v]
          have s1 := eval_indep_of_not_mentions 0 tOther hno env0
            (extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x))))
            (fun ⟨k, _⟩ hk => by match k with | 0 => exact absurd rfl hk | 1 => rfl | 2 => rfl | 3 => rfl)
          have s2 := eval_indep_of_not_mentions 1 tOther hni
            (extendEnv y3v (extendEnv 0 (extendEnv y1 (fun _ => x)))) env
            (fun ⟨k, _⟩ hk => by match k with | 0 => rfl | 1 => exact absurd rfl hk | 2 => rfl | 3 => rfl)
          exact s1.trans s2
        refine ⟨y2v, y3v, ?_, hrep2⟩
        have hne' := polyStrictNeq_sound (by omega) _ _ hne env
        have h10 : ((1 : Fin 4) == 0) = false := rfl
        simp only [h10, Bool.false_eq_true, ↓reduceIte] at hne'
        rw [eval_substVar 0 tOther env hrep3, eval_substVar 0 tOther env hrep3,
            eval_substVar 1 v env hrep2, eval_substVar 1 v env hrep2] at hne'
        exact hne'
    · cases hm
  | zero | succ _ | add _ _ | mul _ _ => simp [tryIsoNotEqEq3] at hm

private def verdictExNotExExAndNotEqEqUnsat : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
    if tryIsoNotEqEq3 a1 b1 a2 b2 || tryIsoNotEqEq3 a1 b1 b2 a2 then .unsat else .unknown
  | _ => .unknown

private theorem verdictExNotExExAndNotEqEqUnsat_sound (φ : Formula 0) :
    (verdictExNotExExAndNotEqEqUnsat φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
    simp only [verdictExNotExExAndNotEqEqUnsat]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y1, hnot⟩
      rcases h with hl | hr
      · exact hnot (tryIsoNotEqEq3_sound a1 b1 a2 b2 hl y1 x)
      · obtain ⟨y2, y3, hne, heq⟩ := tryIsoNotEqEq3_sound a1 b1 b2 a2 hr y1 x
        exact hnot ⟨y2, y3, hne, heq.symm⟩
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) _)))) | .ex (.not (.ex (.ex (.and (.and _ _) _)))) | .ex (.not (.ex (.ex (.and (.ex _) _))))
  | .ex (.not (.ex (.ex (.and (.not (.not _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.and _ _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.ex _)) _))))
  | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.not _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.ex _))))) =>
    trivial

def exNotExExAndNotEqEqUnsatDecider : Decider :=
  ⟨verdictExNotExExAndNotEqEqUnsat, verdictExNotExExAndNotEqEqUnsat_sound⟩

/-! ## Decider 53: `exForallExSplitUnsatDecider` (`∃y1. ∀y2. ∃y3. a=b` via `y2 = S(x)` + 2-var 0/S split) -/

private def substY2TermTo2 (rep : Term 2) : Term 3 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => rep
  | .var ⟨2, _⟩ => .var 1
  | .var ⟨3, _⟩ => .var 2
  | .succ t => .succ (substY2TermTo2 rep t)
  | .add a b => .add (substY2TermTo2 rep a) (substY2TermTo2 rep b)
  | .mul a b => .mul (substY2TermTo2 rep a) (substY2TermTo2 rep b)

private theorem eval_substY2TermTo2 (rep : Term 2) (t : Term 3) (y3 y1 x : Nat) :
    (substY2TermTo2 rep t).eval (extendEnv y3 (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv y3 (extendEnv (rep.eval (extendEnv y3 (extendEnv y1 (fun _ => x)))) (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨i, _⟩
    match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | succ t ih => simp [substY2TermTo2, Term.eval, ih]
  | add a b iha ihb => simp [substY2TermTo2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substY2TermTo2, Term.eval, iha, ihb]

private def verdictExForallExSplitUnsat : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    let reps : List (Term 2) := [.succ (.var 2), .succ (.succ (.var 2))]
    if reps.any (fun rep =>
         let a' := substY2TermTo2 rep a
         let b' := substY2TermTo2 rep b
         polyStrictNeq (by omega) a' b' ||
         isEqUnsat2Case a' b' ||
         isEqUnsat2Split2 0 1 a' b' || isEqUnsat2Split2 1 0 a' b') then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictExForallExSplitUnsat_sound (φ : Formula 0) :
    (verdictExForallExSplitUnsat φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictExForallExSplitUnsat]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.or_eq_true] at h
      obtain ⟨rep, hrmem, hdisj⟩ := h
      have hm0 : mentionsVar 0 rep = false ∧ mentionsVar 1 rep = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrmem
        rcases hrmem with rfl | rfl <;> decide
      intro x ⟨y1, hall⟩
      let y2v := rep.eval (extendEnv 0 (extendEnv 0 (fun _ => x)))
      have ⟨y3, heq⟩ := Classical.byContradiction fun hne => hall ⟨y2v, hne⟩
      let env : Fin 3 → Nat := extendEnv y3 (extendEnv y1 (fun _ => x))
      have hrep : rep.eval env = y2v := by
        have s1 := eval_indep_of_not_mentions 0 rep hm0.1 env (extendEnv 0 (extendEnv y1 (fun _ => x)))
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl)
        have s2 := eval_indep_of_not_mentions 1 rep hm0.2 (extendEnv 0 (extendEnv y1 (fun _ => x)))
          (extendEnv 0 (extendEnv 0 (fun _ => x)))
          (fun ⟨i, _⟩ hi => by match i with | 0 => rfl | 1 => exact absurd rfl hi | 2 => rfl)
        exact s1.trans s2
      have heq' : (substY2TermTo2 rep a).eval env = (substY2TermTo2 rep b).eval env := by
        rw [eval_substY2TermTo2, eval_substY2TermTo2, hrep]; exact heq
      rcases hdisj with ((hp | h2) | h01) | h10
      · exact polyStrictNeq_sound (by omega) _ _ hp env heq'
      · exact isEqUnsat2Case_sound _ _ h2 env heq'
      · exact isEqUnsat2Split2_sound 0 1 _ _ h01 env heq'
      · exact isEqUnsat2Split2_sound 1 0 _ _ h10 env heq'
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _))))) =>
    trivial

def exForallExSplitUnsatDecider : Decider :=
  ⟨verdictExForallExSplitUnsat, verdictExForallExSplitUnsat_sound⟩

/-! ## Decider 54: `forall1Ex1Forall1UnsatDecider` (`∀y1. ∃y2. ∀y3. a≠b` UNSAT via `y1=1`, `y3=t(y2,x)`) -/

private def y3OfY2XCands : List (Term 3) :=
  let y2 : Term 3 := .var 1
  let x : Term 3 := .var 3
  [ .zero, y2, x, .add y2 x, .mul y2 x, .succ y2, .succ x, .succ (.add y2 x) ]

private def verdictForall1Ex1Forall1Unsat : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    ([0, 1] : List Nat).any (fun cy1 =>
      let a1 := substVar 2 (constTerm cy1) a
      let b1 := substVar 2 (constTerm cy1) b
      y3OfY2XCands.any fun t3 =>
        polyIdentEq (by omega) (substVar 0 t3 a1) (substVar 0 t3 b1)) |> fun ok =>
      if ok then .unsat else .unknown
  | _ => .unknown

private theorem verdictForall1Ex1Forall1Unsat_sound (φ : Formula 0) :
    (verdictForall1Ex1Forall1Unsat φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    simp only [verdictForall1Ex1Forall1Unsat]
    split
    · rename_i h
      simp only [List.any_eq_true] at h
      obtain ⟨cy1, _, t3, ht3mem, hid⟩ := h
      have hm0 : mentionsVar 0 t3 = false := by
        simp only [y3OfY2XCands, List.mem_cons, List.not_mem_nil, or_false] at ht3mem
        rcases ht3mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      intro x hall
      apply hall
      refine ⟨cy1, fun ⟨y2, hnot3⟩ => ?_⟩
      let env0 : Fin 4 → Nat := extendEnv 0 (extendEnv y2 (extendEnv cy1 (fun _ => x)))
      let y3v := t3.eval env0
      let env : Fin 4 → Nat := extendEnv y3v (extendEnv y2 (extendEnv cy1 (fun _ => x)))
      have hrep3 : env 0 = t3.eval env := by
        simp only [env, extendEnv, y3v]
        exact eval_indep_of_not_mentions 0 t3 hm0 env0 env
          (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl | 2 => rfl | 3 => rfl)
      have hrep1 : env 2 = (constTerm cy1).eval env := by simp [env, extendEnv, eval_constTerm]
      have heq := polyIdentEq_sound (by omega) _ _ hid env
      rw [eval_substVar 0 t3 env hrep3, eval_substVar 0 t3 env hrep3,
          eval_substVar 2 (constTerm cy1) env hrep1, eval_substVar 2 (constTerm cy1) env hrep1] at heq
      exact hnot3 ⟨y3v, heq⟩
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.eq _ _))))) | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _)))))
  | .not (.ex (.not (.ex (.not (.ex (.not _)))))) | .not (.ex (.not (.ex (.not (.ex (.and _ _)))))) | .not (.ex (.not (.ex (.not (.ex (.ex _)))))) =>
    trivial

def forall1Ex1Forall1UnsatDecider : Decider :=
  ⟨verdictForall1Ex1Forall1Unsat, verdictForall1Ex1Forall1Unsat_sound⟩

/-! ## Decider 55: `notExEqFactorXUnsatDecider` (`¬∃y1. x*S(y1) = ...*x*...` UNSAT via `extractFactorVar`) -/

private def isNestedCommonXSat1 (a b : Term 1) : Bool :=
  let oneDir (u v : Term 1) : Bool :=
    match u with
    | .mul (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)) =>
      match extractFactorVar 1 v with
      | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
      | none => false
    | .mul (.succ (.var ⟨0, _⟩)) (.var ⟨1, _⟩) =>
      match extractFactorVar 1 v with
      | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
      | none => false
    | _ => false
  oneDir a b || oneDir b a

private theorem isNestedCommonXSat1_sound (a b : Term 1) (h : isNestedCommonXSat1 a b = true) (x : Nat) :
    ∃ y1, a.eval (extendEnv y1 (fun _ => x)) = b.eval (extendEnv y1 (fun _ => x)) := by
  have solve : ∀ rhs : Term 1, mentionsVar 0 rhs = false →
      polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs) = true →
      ∃ y1, x * (y1 + 1) = x * rhs.eval (extendEnv y1 (fun _ => x)) := by
    intro rhs hnm hpos
    cases x with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      let r := rhs.eval (extendEnv 0 (fun _ => k + 1))
      have hr_pos : 0 < r := by
        let env' : Fin 2 → Nat := extendEnv 0 (fun _ => k)
        have hne := polyStrictNeq_sound (by omega) _ _ hpos env'
        have hfun : (fun i => if i = 1 then (Term.succ (.var 1)).eval env' else env' i) =
                    extendEnv 0 (fun _ => k + 1) := by
          funext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
        rw [eval_substVar_upd 1 (Term.succ (.var 1)) env' rhs, hfun] at hne
        simp only [Term.eval] at hne; omega
      refine ⟨r - 1, ?_⟩
      have hind := eval_indep_of_not_mentions 0 rhs hnm
        (extendEnv (r - 1) (fun _ => k + 1)) (extendEnv 0 (fun _ => k + 1))
        (fun ⟨i, _⟩ hi => by match i with | 0 => exact absurd rfl hi | 1 => rfl)
      rw [hind]; change (k + 1) * (r - 1 + 1) = (k + 1) * r; congr 1; omega
  have oneDir_sound : ∀ u v : Term 1,
      (match u with
       | .mul (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)) =>
         match extractFactorVar 1 v with
         | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
         | none => false
       | .mul (.succ (.var ⟨0, _⟩)) (.var ⟨1, _⟩) =>
         match extractFactorVar 1 v with
         | some rhs => !mentionsVar 0 rhs && polyStrictNeq (by omega) .zero (substVar 1 (.succ (.var 1)) rhs)
         | none => false
       | _ => false) = true →
      ∃ y1, u.eval (extendEnv y1 (fun _ => x)) = v.eval (extendEnv y1 (fun _ => x)) := by
    intro u v hm
    cases u with
    | mul u1 u2 =>
      cases u1 with
      | var i1 =>
        rcases i1 with ⟨i1, _⟩
        match i1 with
        | 1 =>
          cases u2 with
          | succ u2' =>
            cases u2' with
            | var i2 =>
              rcases i2 with ⟨i2, _⟩
              match i2 with
              | 0 =>
                cases hq : extractFactorVar 1 v with
                | none => simp [hq] at hm
                | some rhs =>
                  simp only [hq, Bool.and_eq_true, Bool.not_eq_true'] at hm
                  obtain ⟨y1, hy1⟩ := solve rhs hm.1 hm.2
                  refine ⟨y1, ?_⟩
                  rw [extractFactorVar_sound 1 v rhs hq]
                  exact hy1
              | 1 => simp at hm
            | zero | succ _ | add _ _ | mul _ _ => simp at hm
          | zero | var _ | add _ _ | mul _ _ => simp at hm
        | 0 => simp at hm
      | succ u1' =>
        cases u1' with
        | var i1 =>
          rcases i1 with ⟨i1, _⟩
          match i1 with
          | 0 =>
            cases u2 with
            | var i2 =>
              rcases i2 with ⟨i2, _⟩
              match i2 with
              | 1 =>
                cases hq : extractFactorVar 1 v with
                | none => simp [hq] at hm
                | some rhs =>
                  simp only [hq, Bool.and_eq_true, Bool.not_eq_true'] at hm
                  obtain ⟨y1, hy1⟩ := solve rhs hm.1 hm.2
                  refine ⟨y1, ?_⟩
                  rw [extractFactorVar_sound 1 v rhs hq]
                  simp only [Term.eval, extendEnv]; rw [Nat.mul_comm]; exact hy1
              | 0 => simp at hm
            | zero | succ _ | add _ _ | mul _ _ => simp at hm
          | 1 => simp at hm
        | zero | succ _ | add _ _ | mul _ _ => simp at hm
      | zero | add _ _ | mul _ _ => simp at hm
    | zero | var _ | succ _ | add _ _ => simp at hm
  simp only [isNestedCommonXSat1, Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact oneDir_sound a b hl
  · obtain ⟨y1, hy1⟩ := oneDir_sound b a hr
    exact ⟨y1, hy1.symm⟩

private def verdictNotExEqFactorXUnsat : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    if isNestedCommonXSat1 a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictNotExEqFactorXUnsat_sound (φ : Formula 0) :
    (verdictNotExEqFactorXUnsat φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) =>
    simp only [verdictNotExEqFactorXUnsat]
    split
    · rename_i h; intro x hnot; exact hnot (isNestedCommonXSat1_sound a b h x)
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _)) => trivial

def notExEqFactorXUnsatDecider : Decider :=
  ⟨verdictNotExEqFactorXUnsat, verdictNotExEqFactorXUnsat_sound⟩

/-! ## Decider 56: `notExExMonoRhsWitnessDecider` (`¬∃y1.∃y2. x = rhs(y1,y2)` where `rhs ≥ y1, y2`) -/

private def termGeVar2 (i : Fin 3) : Term 2 → Bool
  | .var j => j == i
  | .mul (.var j1) (.var j2) => j1 == i && j2 == i
  | .succ t => termGeVar2 i t
  | .add a b => termGeVar2 i a || termGeVar2 i b
  | _ => false

private theorem termGeVar2_sound (i : Fin 3) (t : Term 2) (h : termGeVar2 i t = true)
    (env : Fin 3 → Nat) : env i ≤ t.eval env := by
  induction t with
  | var j =>
    simp only [termGeVar2, beq_iff_eq] at h; subst h; exact Nat.le_refl _
  | mul a b =>
    cases a with
    | var j1 =>
      cases b with
      | var j2 =>
        simp only [termGeVar2, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Term.eval]
        exact Nat.le_mul_self (env j2)
      | zero | succ _ | add _ _ | mul _ _ => simp [termGeVar2] at h
    | zero | succ _ | add _ _ | mul _ _ => simp [termGeVar2] at h
  | succ t ih =>
    simp only [termGeVar2] at h
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVar2, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | zero => simp [termGeVar2] at h

private def checkMonoRhsDir (lhs rhs : Term 2) (c : Nat) : Bool :=
  match lhs with
  | .var ⟨2, _⟩ =>
    termGeVar2 0 rhs && termGeVar2 1 rhs &&
    (List.range (c + 1)).all fun y1 =>
      (List.range (c + 1)).all fun y2 =>
        rhs.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) != c
  | _ => false

private theorem checkMonoRhsDir_sound (lhs rhs : Term 2) (c : Nat) (h : checkMonoRhsDir lhs rhs c = true)
    (y1 y2 : Nat) :
    lhs.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) ≠
    rhs.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) := by
  cases lhs with
  | var i =>
    rcases i with ⟨iv, _⟩
    match iv with
    | 2 =>
      simp only [checkMonoRhsDir, Bool.and_eq_true] at h
      rcases h with ⟨⟨hg0, hg1⟩, hall⟩
      intro heq
      have hy2 : y2 ≤ rhs.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) :=
        termGeVar2_sound 0 rhs hg0 (extendEnv y2 (extendEnv y1 (fun _ => c)))
      have hy1 : y1 ≤ rhs.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) :=
        termGeVar2_sound 1 rhs hg1 (extendEnv y2 (extendEnv y1 (fun _ => c)))
      simp only [Term.eval, extendEnv] at heq
      simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hall
      exact hall y1 (by omega) y2 (by omega) heq.symm
    | 0 | 1 => simp [checkMonoRhsDir] at h
  | zero | succ _ | add _ _ | mul _ _ => simp [checkMonoRhsDir] at h

private def verdictNotExExMonoRhsWitness : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    verdictOfFindNat 12 fun c => checkMonoRhsDir a b c || checkMonoRhsDir b a c
  | _ => .unknown

private theorem verdictNotExExMonoRhsWitness_sound (φ : Formula 0) :
    (verdictNotExExMonoRhsWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExExMonoRhsWitness]
    apply verdictOfFindNat_sound
    intro c hc ⟨y1, y2, heq⟩
    simp only [Bool.or_eq_true] at hc
    rcases hc with hl | hr
    · exact checkMonoRhsDir_sound a b c hl y1 y2 heq
    · exact checkMonoRhsDir_sound b a c hr y1 y2 heq.symm
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExExMonoRhsWitnessDecider : Decider :=
  ⟨verdictNotExExMonoRhsWitness, verdictNotExExMonoRhsWitness_sound⟩

/-! ## Size 14 Fast Pipeline (Round 13) -/

def ds14Fast (k : Nat) : List Decider :=
  [ pnfDecider, higherLinearElimDecider, notExParamExtDecider, notExAndWitnessDecider
  , notExExModAndOvershootDecider, topAndRefuteDecider, bivDivRefuteDecider
  , conjCancelSubstDecider, exLinY1WitnessDecider k, forallExOvershootAndModDecider
  , forallExNeqWitnessDecider
  -- Round 1–5 Size 14 deciders:
  , exForall2EqDecider k
  , forall2ExInstDecider k
  , exForallExInstDecider
  , forall1Ex2InstDecider
  , forall1Ex1GenInstDecider k
  , notExPolyIdentUnsatDecider
  , notExExWitnessDecider
  , exNotExWitnessDecider
  , notExAndFirstUnsatDecider
  , notExExAndWitnessDecider
  , notExAndNotNotOvershootDecider
  , forall2ExNeqDecider
  , exExNotExExTrivUnsatDecider
  , exExAndSubstDecider
  , exAndFlattenDecider
  , topAndSubRefuteDecider k
  , mulFactorDivDecider
  , bivModExtDecider
  , fastExWitnessDecider
  -- Core V4 fast deciders (omitting slow evalDecider 10 k):
  , freeVarDecider, evalDecider 2 3, polyQFDecider
  , univInstDecider, innerExTautDecider, conjDecider k, conjSubstDecider, conjSubst2Decider
  , diophDecider k, unitSuccDecider, bivModDecider, multiVarModDecider, notExAddBoundDecider k
  , exBivBoundDecider k, higherDecider, higherExtDecider, forallExUnsatDecider
  , forallExBoundDecider k, exNotExDecider, paramWitnessDecider, notExExParamWitnessDecider
  , notExNotExParamDecider, notExExDom2Decider, notExExGridDecider 3, forallExDom2Decider
  , forallExDiv2DomDecider, exForallEqBoundDecider k, exForallEq2Decider, exNotExExDomDecider
  , exNotExExGridDomDecider, exExPosDecider, exExPosXSplitDecider, polyPosDecider
  , evalExactDecider 3 12 k
  -- Round 6–13 late-stage deciders (only run on remaining holdouts!):
  , quadSandwichDecider
  , conicDiscDecider
  , notExAndExEqWitnessDecider
  , forall2ExSymInstDecider
  , exConjTripleAndMulSplitDecider
  , symPolyWitnessUnsatDecider
  , forall1AndFirstBoundDecider
  , forall1Ex1NotAndDecider
  , ex1Forall1AndUnsatDecider
  , exNotEqEqForceUnsatDecider
  , notEx3EqSplitWitnessDecider
  , notExExNotEqEqDecider
  , notExEqCommonXFactorDecider
  , succEqVarMulPairDecider
  , notExAndNotEqExEqUnsatDecider
  , forall1Ex1QuadUnsatDecider
  , forall1Ex1Forall1NeqDecider
  , notExExAndEqSymUnsatDecider
  , exNotEx3EqWitnessDecider
  , exNotExNotEqLinCombDecider
  , exExNotExEqDecider
  , exNotExExAndEqWitnessDecider
  , exConjForceZeroUnsatDecider
  , exSuccDivSelfDecider
  , forall1Ex1ConstWitnessDecider
  , exForallExModAndForceUnsatDecider
  , notExExQuadAndParityUnsatDecider
  , exNotExExEqSymUnsatDecider
  , exNotExEqCommonFactorDecider
  , exNotEqForceTwoZeroUnsatDecider
  , forall1Ex1NotEqEqUnsatDecider
  , exForall2AndEqUnsatDecider
  , exNotExExAndNotEqEqUnsatDecider
  , exForallExSplitUnsatDecider
  , forall1Ex1Forall1UnsatDecider
  , notExEqFactorXUnsatDecider
  , notExExMonoRhsWitnessDecider ]

end RayoFOA
