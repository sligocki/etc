import RayoFOA.Deciders.Size15Round2

/-!
# Size 15 Deciders — Round 3 (`RayoFOA.Deciders.Size15Round3`)

Modular continuation of `Size15Round2.lean` (Rounds 21–30), reusing `Size15New`
and `Size15Round2` polynomial/simplifier helpers while compiling independently in ~2-3s.
100% kernel-verified (`decide +kernel`, 0 `sorry`, 0 `WellFounded.fix`).
-/

namespace RayoFOA

namespace Size15Round3

open Size15New
open Size15Round2

/-! ## Round 21: `¬∃(¬EQ∧EQ)` Witness/Param, `∃¬∃∃EQ` Sign-Split, `∃∃EQ` 2×2 Split, `¬∃∃(EQ∧*)` Witness/Param -/

/-- Check if `∀ y : Nat, a(x, y) = b(x, y) ∨ c(x, y) ≠ d(x, y)` at fixed `x`. -/
private def r21FixedXNoSol (a b c d : Term 1) (x : Nat) : Bool :=
  let eqP := bivEvalX (x : Int) (BivPoly.sub c.toBivPoly d.toBivPoly)
  let neqP := bivEvalX (x : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)
  Poly.trim neqP == [] || polyNoNatRoot eqP || polyModUnsat eqP ||
  (findNatOpt 7 fun y0 =>
    (polyPosFrom y0 eqP || polyPosFrom y0 (Poly.neg eqP)) &&
    (List.range y0).all fun y =>
      a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x)) ||
      c.eval (extendEnv y (fun _ => x)) != d.eval (extendEnv y (fun _ => x))).isSome

private theorem r21FixedXNoSol_sound (a b c d : Term 1) (x : Nat)
    (h : r21FixedXNoSol a b c d x = true) (y : Nat) :
    ¬ (a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) ∧
       c.eval (extendEnv y (fun _ => x)) = d.eval (extendEnv y (fun _ => x))) := by
  intro ⟨hne, heq⟩
  unfold r21FixedXNoSol at h
  simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
  have hcz : Poly.eval (bivEvalX (x : Int) (BivPoly.sub c.toBivPoly d.toBivPoly)) (y : Int) = 0 := by
    rw [eval_bivEvalX, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
  rcases h with ((hneq0 | hnr) | hmod) | ⟨y0, hy0⟩
  · have hnz : Poly.eval (bivEvalX (x : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)) (y : Int) = 0 := by
      rw [← Poly.eval_trim, hneq0]; rfl
    rw [eval_bivEvalX, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hnz
    exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hnz))
  · exact polyNoNatRoot_sound _ hnr y hcz
  · exact polyModUnsat_sound _ hmod y hcz
  · have hcond := findNatOpt_sound _ _ hy0
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
    by_cases hlt : y < y0
    · rcases hcond.2 y hlt with hab | hcd
      · exact hne hab
      · exact hcd heq
    · have hge : y0 ≤ y := by omega
      rcases hcond.1 with hpos | hneg
      · have := polyPosFrom_sound y0 _ hpos y hge; omega
      · have := polyPosFrom_sound y0 _ hneg y hge; rw [Poly.eval_neg] at this; omega

/-- `¬∃y1. (¬(a = b) ∧ c = d)`: fixed `x ∈ 0..12` witness OR parametric `p(x) ∈ polyCandsR19` → `.unsat`. -/
private def r21NotExNotEqAndEq (a b c d : Term 1) : Verdict :=
  match findNatOpt 13 (r21FixedXNoSol a b c d) with
  | some x => .witness x
  | none =>
    let eqDiff := BivPoly.sub c.toBivPoly d.toBivPoly
    let neqDiff := BivPoly.sub a.toBivPoly b.toBivPoly
    if polyCandsR19.any (fun p =>
         polyNonNegNat p &&
         Poly.trim (bivEvalYPoly p eqDiff) == [] &&
         polyNoNatRoot (bivEvalYPoly p neqDiff))
    then .unsat else .unknown

private theorem r21NotExNotEqAndEq_sound (a b c d : Term 1) :
    (r21NotExNotEqAndEq a b c d).Holds (.not (.ex (.and (.not (.eq a b)) (.eq c d)))) := by
  unfold r21NotExNotEqAndEq
  cases hf : findNatOpt 13 (r21FixedXNoSol a b c d) with
  | some x =>
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y, hne, heq⟩
    exact r21FixedXNoSol_sound a b c d x hx y ⟨hne, heq⟩
  | none =>
    dsimp only
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨p, _, ⟨hnn, htr⟩, hnr⟩ := h
      intro x hsat
      have hpnn := polyNonNegNat_sound p hnn x
      set y := (Poly.eval p (x : Int)).toNat
      have hto : (y : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
      apply hsat
      refine ⟨y, ?_, ?_⟩
      · intro hab
        have hnz := polyNoNatRoot_sound _ hnr x
        rw [eval_bivEvalYPoly, BivPoly.eval_sub, ← hto, Term.eval_toBivPoly, Term.eval_toBivPoly, hab] at hnz
        exact hnz (Int.sub_self _)
      · have hz : Poly.eval (bivEvalYPoly p (BivPoly.sub c.toBivPoly d.toBivPoly)) (x : Int) = 0 := by
          rw [← Poly.eval_trim, htr]; rfl
        rw [eval_bivEvalYPoly, BivPoly.eval_sub, ← hto, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
        exact Int.ofNat.inj (Int.sub_eq_zero.mp hz)
    · trivial

/-- Extract linear solution `q(x, y1)` from `diff = c0 + c1*w = 0` when `c1 = ±1`. -/
private def triUnitLinSolBiv (diff : TriPoly) : Option BivPoly :=
  match diff with
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then none
    else match bivAsConst c1 with
      | some 1 => some (BivPoly.neg c0)
      | some (-1) => some c0
      | _ => none
  | _ => none

private theorem triUnitLinSolBiv_sound (diff : TriPoly) (q : BivPoly)
    (h : triUnitLinSolBiv diff = some q) (x y1 : Nat) (hnn : 0 ≤ BivPoly.eval q (x : Int) (y1 : Int)) :
    ∃ w : Nat, triEval diff (x : Int) (y1 : Int) (w : Int) = 0 := by
  cases diff with
  | nil => cases h
  | cons c0 r0 =>
    cases r0 with
    | nil => cases h
    | cons c1 rest =>
      simp only [triUnitLinSolBiv] at h
      split at h
      · cases h
      · rename_i hrest
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        have hrest0 : ∀ w : Int, triEval rest (x : Int) (y1 : Int) w = 0 :=
          fun w => triIsZero_sound rest hrest (x : Int) (y1 : Int) w
        cases hc : bivAsConst c1 with
        | none => rw [hc] at h; cases h
        | some s =>
          rw [hc] at h
          have hc1 := bivAsConst_sound c1 s hc (x : Int) (y1 : Int)
          match s with
          | 1 =>
            injection h with hq; rw [← hq, BivPoly.eval_neg] at hnn
            refine ⟨(-BivPoly.eval c0 (x : Int) (y1 : Int)).toNat, ?_⟩
            have hto : ((-BivPoly.eval c0 (x : Int) (y1 : Int)).toNat : Int) =
                -BivPoly.eval c0 (x : Int) (y1 : Int) := Int.toNat_of_nonneg hnn
            simp only [triEval, hrest0, mul_zero, add_zero, hto, hc1]; ring
          | -1 =>
            injection h with hq; rw [← hq] at hnn
            refine ⟨(BivPoly.eval c0 (x : Int) (y1 : Int)).toNat, ?_⟩
            have hto : ((BivPoly.eval c0 (x : Int) (y1 : Int)).toNat : Int) =
                BivPoly.eval c0 (x : Int) (y1 : Int) := Int.toNat_of_nonneg hnn
            simp only [triEval, hrest0, mul_zero, add_zero, hto, hc1]; ring
          | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases h

/-- Sign-split pair check: if `dA` has linear solution `qA` and `dB` has linear solution `qB`
    with `qA + qB ≥ 0` for all `x, y1 : Nat`, then `qA ≥ 0 ∨ qB ≥ 0` for all `x, y1 : Nat`! -/
private def triSignSplitPair (dA dB : TriPoly) : Bool :=
  match triUnitLinSolBiv dA, triUnitLinSolBiv dB with
  | some qA, some qB => bivNonNegNat (BivPoly.add qA qB)
  | _, _ => false

private theorem triSignSplitPair_sound (dA dB : TriPoly) (h : triSignSplitPair dA dB = true) (x y1 : Nat) :
    (∃ w : Nat, triEval dA (x : Int) (y1 : Int) (w : Int) = 0) ∨
    (∃ w : Nat, triEval dB (x : Int) (y1 : Int) (w : Int) = 0) := by
  unfold triSignSplitPair at h
  cases hA : triUnitLinSolBiv dA with
  | none => rw [hA] at h; cases h
  | some qA =>
    cases hB : triUnitLinSolBiv dB with
    | none => rw [hA, hB] at h; cases h
    | some qB =>
      rw [hA, hB] at h
      have hsum := bivNonNegNat_sound _ h x y1
      rw [BivPoly.eval_add] at hsum
      rcases le_or_gt 0 (BivPoly.eval qA (x : Int) (y1 : Int)) with h1 | h1
      · exact Or.inl (triUnitLinSolBiv_sound dA qA hA x y1 h1)
      · exact Or.inr (triUnitLinSolBiv_sound dB qB hB x y1 (by omega))

/-- `∃y1 ¬∃y2 ∃y3. a = b`: sign-split across candidate pairs `(cA, cB)` where `qA + qB ≥ 0` → `.unsat`. -/
private def r21ExNotExExSignSplit (a b : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let pairs : List (Term 2 × Term 2) :=
    [ (.zero, .succ (.succ .zero)),
      (.zero, .succ .zero),
      (.succ .zero, .succ (.succ .zero)),
      (v1, .succ v1), (v2, .succ v2) ]
  if pairs.any (fun (cA, cB) =>
       triSignSplitPair
         (triSub (termToTriPoly (substTermAt 1 (by decide) cA a)) (termToTriPoly (substTermAt 1 (by decide) cA b)))
         (triSub (termToTriPoly (substTermAt 1 (by decide) cB a)) (termToTriPoly (substTermAt 1 (by decide) cB b)))) ||
     pairs.any (fun (cA, cB) =>
       triSignSplitPair
         (triSub (termToTriPoly (subst0T cA a)) (termToTriPoly (subst0T cA b)))
         (triSub (termToTriPoly (subst0T cB a)) (termToTriPoly (subst0T cB b))))
  then .unsat else .unknown

private theorem r21ExNotExExSignSplit_sound (a b : Term 3) :
    (r21ExNotExExSignSplit a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  unfold r21ExNotExExSignSplit
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    intro x ⟨y1, hno⟩
    rcases h with ⟨⟨cA, cB⟩, _, hp⟩ | ⟨⟨cA, cB⟩, _, hp⟩
    · rcases triSignSplitPair_sound _ _ hp x y1 with ⟨y3, hy3⟩ | ⟨y3, hy3⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
        set y2 := cA.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
        have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
            extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
          funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
        rw [hinv] at hy3
        exact hno ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
        set y2 := cB.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
        have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
            extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
          funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
        rw [hinv] at hy3
        exact hno ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
    · rcases triSignSplitPair_sound _ _ hp x y1 with ⟨y2, hy2⟩ | ⟨y2, hy2⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
        exact hno ⟨y2, cA.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
          Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
        exact hno ⟨y2, cB.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
          Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

/-- Check if every coefficient of a `TriPoly` is `≥ 0` and the constant term is `> 0`. -/
private def triStrictlyPos (t : TriPoly) : Bool :=
  match t with
  | [] => false
  | b0 :: bs =>
    match b0 with
    | [] => false
    | p0 :: ps0 =>
      match p0 with
      | [] => false
      | c0 :: cs0 =>
        decide (0 < c0) && Poly.allNonNeg cs0 &&
        ps0.all Poly.allNonNeg && bs.all (fun b => b.all Poly.allNonNeg)

private theorem triEval_nonneg_of_all (t : TriPoly) (h : t.all (fun b => b.all Poly.allNonNeg) = true)
    (x y1 y2 : Nat) : 0 ≤ triEval t (x : Int) (y1 : Int) (y2 : Int) := by
  induction t with
  | nil => simp [triEval]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hb := biv_eval_nonneg_of_all b h.1 x y1
    have hbs := ih h.2
    simp only [triEval]
    have hy2 : (0 : Int) ≤ (y2 : Int) := Int.natCast_nonneg y2
    nlinarith

private theorem triStrictlyPos_sound (t : TriPoly) (h : triStrictlyPos t = true) (x y1 y2 : Nat) :
    0 < triEval t (x : Int) (y1 : Int) (y2 : Int) := by
  cases t with
  | nil => cases h
  | cons b0 bs =>
    cases b0 with
    | nil => cases h
    | cons p0 ps0 =>
      cases p0 with
      | nil => cases h
      | cons c0 cs0 =>
        simp only [triStrictlyPos, Bool.and_eq_true, decide_eq_true_eq] at h
        have hc0 : 0 < c0 := h.1.1.1
        have hcs0 : 0 ≤ Poly.eval cs0 (x : Int) := Poly.eval_nonneg_of_allNonNeg cs0 h.1.1.2 x
        have hps0 : 0 ≤ BivPoly.eval ps0 (x : Int) (y1 : Int) := biv_eval_nonneg_of_all ps0 h.1.2 x y1
        have hbs : 0 ≤ triEval bs (x : Int) (y1 : Int) (y2 : Int) := triEval_nonneg_of_all bs h.2 x y1 y2
        simp only [triEval, BivPoly.eval, Poly.eval]
        have hx : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
        have hy1 : (0 : Int) ≤ (y1 : Int) := Int.natCast_nonneg y1
        have hy2 : (0 : Int) ≤ (y2 : Int) := Int.natCast_nonneg y2
        nlinarith

private def triNeg (t : TriPoly) : TriPoly := t.map BivPoly.neg

private theorem triEval_neg (t : TriPoly) (x y1 y2 : Int) :
    triEval (triNeg t) x y1 y2 = -triEval t x y1 y2 := by
  induction t with
  | nil => simp [triNeg, triEval]
  | cons b bs ih =>
    change BivPoly.eval (BivPoly.neg b) x y1 + y2 * triEval (triNeg bs) x y1 y2 = -(BivPoly.eval b x y1 + y2 * triEval bs x y1 y2)
    rw [BivPoly.eval_neg, ih]; ring

private def triNoZeroSign (t : TriPoly) : Bool :=
  triStrictlyPos t || triStrictlyPos (triNeg t) || triStrongUnsatR20 t

private theorem triNoZeroSign_sound (t : TriPoly) (h : triNoZeroSign t = true) (x y1 y2 : Nat) :
    triEval t (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
  unfold triNoZeroSign at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hp | hn) | hs
  · have := triStrictlyPos_sound t hp x y1 y2; omega
  · have := triStrictlyPos_sound (triNeg t) hn x y1 y2; rw [triEval_neg] at this; omega
  · exact triStrongUnsatR20_sound t hs x y1 y2

private def triShiftX1 (t : TriPoly) : TriPoly := t.map bivShiftX1
private def triShiftY1 (t : TriPoly) : TriPoly := t.map bivShiftY1

private theorem eval_triShiftX1 (t : TriPoly) (x y1 y2 : Int) :
    triEval (triShiftX1 t) x y1 y2 = triEval t (x + 1) y1 y2 := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [triShiftX1, List.map, triEval, eval_bivShiftX1]
    exact congrArg (fun v => BivPoly.eval b (x + 1) y1 + y2 * v) ih

private theorem eval_triShiftY1 (t : TriPoly) (x y1 y2 : Int) :
    triEval (triShiftY1 t) x y1 y2 = triEval t x (y1 + 1) y2 := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [triShiftY1, List.map, triEval, eval_bivShiftY1]
    exact congrArg (fun v => BivPoly.eval b x (y1 + 1) + y2 * v) ih

private def triEvalXConst (x0 : Int) : TriPoly → BivPoly
  | [] => []
  | b :: bs => bivEvalX x0 b :: triEvalXConst x0 bs

private theorem eval_triEvalXConst (x0 : Int) (t : TriPoly) (y1 y2 : Int) :
    BivPoly.eval (triEvalXConst x0 t) y1 y2 = triEval t x0 y1 y2 := by
  induction t with
  | nil => rfl
  | cons b bs ih => simp only [triEvalXConst, BivPoly.eval, eval_bivEvalX, triEval, ih]

private def triEvalY1Const (y1 : Int) : TriPoly → BivPoly
  | [] => []
  | b :: bs => bivEvalY y1 b :: triEvalY1Const y1 bs

private theorem eval_triEvalY1Const (y1 : Int) (t : TriPoly) (x y2 : Int) :
    BivPoly.eval (triEvalY1Const y1 t) x y2 = triEval t x y1 y2 := by
  induction t with
  | nil => rfl
  | cons b bs ih => simp only [triEvalY1Const, BivPoly.eval, eval_bivEvalY, triEval, ih]

private def bivUnsatAll (b : BivPoly) : Bool := bivStrongUnsat b || bivQuadUnsat b

private theorem bivUnsatAll_sound (b : BivPoly) (h : bivUnsatAll b = true) (u v : Nat) :
    BivPoly.eval b (u : Int) (v : Int) ≠ 0 := by
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact bivStrongUnsat_sound b h1 u v
  · exact bivQuadUnsat_sound b h2 u v

/-- `∃y1 ∃y2. a = b`: split `(x = 0 / x = 1 / x ≥ 2)`, `(y1 = 0 / y1 = 1 / y1 ≥ 2)`,
    or 2×2 `(x=0 ∨ y1=0, x=1∧y1=1, x≥1∧y1≥2, x≥2∧y1≥1)` → `.unsat`. -/
private def r21ExExEqSplit (a b : Term 2) : Verdict :=
  let d := triSub (termToTriPoly a) (termToTriPoly b)
  let dx0 := bivUnsatAll (triEvalXConst 0 d)
  let dx1 := bivUnsatAll (triEvalXConst 1 d)
  let dy0 := bivUnsatAll (triEvalY1Const 0 d)
  let dy1 := bivUnsatAll (triEvalY1Const 1 d)
  let d11 := polyNoNatRoot (bivEvalX 1 (triEvalXConst 1 d))
  if (dx0 && dx1 && triNoZeroSign (triShiftX1 (triShiftX1 d))) ||
     (dy0 && dy1 && triNoZeroSign (triShiftY1 (triShiftY1 d))) ||
     (dx0 && dy0 && d11 &&
      triNoZeroSign (triShiftX1 (triShiftY1 (triShiftY1 d))) &&
      triNoZeroSign (triShiftX1 (triShiftX1 (triShiftY1 d))))
  then .unsat else .unknown

private theorem r21ExExEqSplit_sound (a b : Term 2) :
    (r21ExExEqSplit a b).Holds (.ex (.ex (.eq a b))) := by
  unfold r21ExExEqSplit
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y1, y2, heq⟩
    set d := triSub (termToTriPoly a) (termToTriPoly b)
    have hz : triEval d (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _
    rcases h with (⟨⟨hx0, hx1⟩, hx2⟩ | ⟨⟨hy0, hy1⟩, hy2⟩) | ⟨⟨⟨⟨hx0, hy0⟩, h11⟩, h12⟩, h21⟩
    · cases x with
      | zero => exact bivUnsatAll_sound _ hx0 y1 y2 (by rw [eval_triEvalXConst]; exact hz)
      | succ x' => cases x' with
        | zero => exact bivUnsatAll_sound _ hx1 y1 y2 (by rw [eval_triEvalXConst]; exact hz)
        | succ x'' =>
          have hne := triNoZeroSign_sound _ hx2 x'' y1 y2
          rw [eval_triShiftX1, eval_triShiftX1] at hne
          have hc : ((x'' + 2 : Nat) : Int) = (x'' : Int) + 1 + 1 := by push_cast; ring
          rw [hc] at hz; exact hne hz
    · cases y1 with
      | zero => exact bivUnsatAll_sound _ hy0 x y2 (by rw [eval_triEvalY1Const]; exact hz)
      | succ y1' => cases y1' with
        | zero => exact bivUnsatAll_sound _ hy1 x y2 (by rw [eval_triEvalY1Const]; exact hz)
        | succ y1'' =>
          have hne := triNoZeroSign_sound _ hy2 x y1'' y2
          rw [eval_triShiftY1, eval_triShiftY1] at hne
          have hc : ((y1'' + 2 : Nat) : Int) = (y1'' : Int) + 1 + 1 := by push_cast; ring
          rw [hc] at hz; exact hne hz
    · cases x with
      | zero => exact bivUnsatAll_sound _ hx0 y1 y2 (by rw [eval_triEvalXConst]; exact hz)
      | succ x' => cases y1 with
        | zero => exact bivUnsatAll_sound _ hy0 (x' + 1) y2 (by rw [eval_triEvalY1Const]; exact hz)
        | succ y1' => cases x' with
          | zero => cases y1' with
            | zero => exact polyNoNatRoot_sound _ h11 y2 (by rw [eval_bivEvalX, eval_triEvalXConst]; exact hz)
            | succ y1'' =>
              have hne := triNoZeroSign_sound _ h12 0 y1'' y2
              rw [eval_triShiftX1, eval_triShiftY1, eval_triShiftY1] at hne
              have hc : ((y1'' + 2 : Nat) : Int) = (y1'' : Int) + 1 + 1 := by push_cast; ring
              rw [hc] at hz; exact hne hz
          | succ x'' =>
            have hne := triNoZeroSign_sound _ h21 x'' y1' y2
            rw [eval_triShiftX1, eval_triShiftX1, eval_triShiftY1] at hne
            have hc1 : ((x'' + 2 : Nat) : Int) = (x'' : Int) + 1 + 1 := by push_cast; ring
            have hc2 : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
            rw [hc1, hc2] at hz; exact hne hz
  · trivial

/-- `¬∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`: fixed `x ∈ 0..6` where `a1 = b1` or `a2 = b2` is `bivUnsatAll` → `.witness x`. -/
private def r21NotExExEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  match findNatOpt 7 (fun x =>
    bivUnsatAll (triEvalXConst (x : Int) d1) || bivUnsatAll (triEvalXConst (x : Int) d2)) with
  | some x => .witness x
  | none => .unknown

private theorem r21NotExExEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r21NotExExEqAndEq a1 b1 a2 b2).Holds (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) := by
  unfold r21NotExExEqAndEq
  dsimp only
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, h1, h2⟩
    rcases (Bool.or_eq_true _ _).mp hx with hu1 | hu2
    · exact bivUnsatAll_sound _ hu1 y1 y2 (by
        rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h1]; exact Int.sub_self _)
    · exact bivUnsatAll_sound _ hu2 y1 y2 (by
        rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h2]; exact Int.sub_self _)
  · trivial

/-- `¬∃y1 ∃y2. (¬(a1 = b1) ∧ a2 = b2)`: fixed `x ∈ 0..6` `bivUnsatAll` on `a2 - b2` → `.witness x`,
    OR parametric `(p1(x), p2(x))` solving `a2 = b2` with `a1 ≠ b1` → `.unsat`. -/
private def r21NotExExNotEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  match findNatOpt 7 (fun x => bivUnsatAll (triEvalXConst (x : Int) d2)) with
  | some x => .witness x
  | none =>
    if polyCandsR19.any (fun p2 =>
         if !polyNonNegNat p2 then false
         else match triEvalY2Poly p2 d2 with
           | c0 :: c1 :: rest =>
             if !bivIsZero rest then false
             else match polyDivNegExact c0 c1 with
               | some p1 =>
                 polyNonNegNat p1 && polyNoNatRoot (bivEvalYPoly p1 (triEvalY2Poly p2 d1))
               | none => false
           | _ => false) ||
       polyCandsR19.any (fun p1 =>
         if !polyNonNegNat p1 then false
         else match triEvalY1Poly p1 d2 with
           | c0 :: c1 :: rest =>
             if !bivIsZero rest then false
             else match polyDivNegExact c0 c1 with
               | some p2 =>
                 polyNonNegNat p2 && polyNoNatRoot (bivEvalYPoly p2 (triEvalY1Poly p1 d1))
               | none => false
           | _ => false)
    then .unsat else .unknown

private theorem r21NotExExNotEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r21NotExExNotEqAndEq a1 b1 a2 b2).Holds (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) := by
  unfold r21NotExExNotEqAndEq
  dsimp only
  cases hf : findNatOpt 7 (fun x => bivUnsatAll (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2)))) with
  | some x =>
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, _, h2⟩
    exact bivUnsatAll_sound _ hx y1 y2 (by
      rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h2]; exact Int.sub_self _)
  | none =>
    dsimp only
    split
    · rename_i h
      intro x hsat
      rcases (Bool.or_eq_true _ _).mp h with h2 | h1
      · simp only [List.any_eq_true] at h2
        obtain ⟨p2, _, hp2⟩ := h2
        split at hp2
        · cases hp2
        · rename_i hnn2; simp only [Bool.not_eq_true', Bool.not_eq_false] at hnn2
          cases he2 : triEvalY2Poly p2 (triSub (termToTriPoly a2) (termToTriPoly b2)) with
          | nil => rw [he2] at hp2; cases hp2
          | cons c0 r0 =>
            rw [he2] at hp2
            cases r0 with
            | nil => cases hp2
            | cons c1 rest =>
              dsimp only at hp2
              split at hp2
              · cases hp2
              · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
                cases hd : polyDivNegExact c0 c1 with
                | none => rw [hd] at hp2; cases hp2
                | some p1 =>
                  rw [hd] at hp2; simp only [Bool.and_eq_true] at hp2
                  have h1nn := polyNonNegNat_sound p1 hp2.1 x
                  have h2nn := polyNonNegNat_sound p2 hnn2 x
                  set y1 := (Poly.eval p1 (x : Int)).toNat
                  set y2 := (Poly.eval p2 (x : Int)).toNat
                  have hto1 : (y1 : Int) = Poly.eval p1 (x : Int) := Int.toNat_of_nonneg h1nn
                  have hto2 : (y2 : Int) = Poly.eval p2 (x : Int) := Int.toNat_of_nonneg h2nn
                  apply hsat
                  refine ⟨y1, y2, ?_, ?_⟩
                  · intro hab
                    have hnz := polyNoNatRoot_sound _ hp2.2 x
                    rw [eval_bivEvalYPoly, eval_triEvalY2Poly, ← hto1, ← hto2,
                        triEval_sub, eval_termToTriPoly, eval_termToTriPoly, hab] at hnz
                    exact hnz (Int.sub_self _)
                  · have hlin := polyDivNegExact_sound c0 c1 p1 hd (x : Int)
                    have hrest0 := bivIsZero_sound rest hrest (x : Int) (Poly.eval p1 (x : Int))
                    have htz : triEval (triSub (termToTriPoly a2) (termToTriPoly b2)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
                      rw [hto2, ← eval_triEvalY2Poly, he2]
                      simp only [BivPoly.eval, hto1, hrest0, mul_zero, add_zero]
                      linarith
                    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at htz
                    exact Int.ofNat.inj (Int.sub_eq_zero.mp htz)
      · simp only [List.any_eq_true] at h1
        obtain ⟨p1, _, hp1⟩ := h1
        split at hp1
        · cases hp1
        · rename_i hnn1; simp only [Bool.not_eq_true', Bool.not_eq_false] at hnn1
          cases he1 : triEvalY1Poly p1 (triSub (termToTriPoly a2) (termToTriPoly b2)) with
          | nil => rw [he1] at hp1; cases hp1
          | cons c0 r0 =>
            rw [he1] at hp1
            cases r0 with
            | nil => cases hp1
            | cons c1 rest =>
              dsimp only at hp1
              split at hp1
              · cases hp1
              · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
                cases hd : polyDivNegExact c0 c1 with
                | none => rw [hd] at hp1; cases hp1
                | some p2 =>
                  rw [hd] at hp1; simp only [Bool.and_eq_true] at hp1
                  have h1nn := polyNonNegNat_sound p1 hnn1 x
                  have h2nn := polyNonNegNat_sound p2 hp1.1 x
                  set y1 := (Poly.eval p1 (x : Int)).toNat
                  set y2 := (Poly.eval p2 (x : Int)).toNat
                  have hto1 : (y1 : Int) = Poly.eval p1 (x : Int) := Int.toNat_of_nonneg h1nn
                  have hto2 : (y2 : Int) = Poly.eval p2 (x : Int) := Int.toNat_of_nonneg h2nn
                  apply hsat
                  refine ⟨y1, y2, ?_, ?_⟩
                  · intro hab
                    have hnz := polyNoNatRoot_sound _ hp1.2 x
                    rw [eval_bivEvalYPoly, eval_triEvalY1Poly, ← hto1, ← hto2,
                        triEval_sub, eval_termToTriPoly, eval_termToTriPoly, hab] at hnz
                    exact hnz (Int.sub_self _)
                  · have hlin := polyDivNegExact_sound c0 c1 p2 hd (x : Int)
                    have hrest0 := bivIsZero_sound rest hrest (x : Int) (Poly.eval p2 (x : Int))
                    have htz : triEval (triSub (termToTriPoly a2) (termToTriPoly b2)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
                      rw [hto1, ← eval_triEvalY1Poly, he1]
                      simp only [BivPoly.eval, hto2, hrest0, mul_zero, add_zero]
                      linarith
                    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at htz
                    exact Int.ofNat.inj (Int.sub_eq_zero.mp htz)
    · trivial

private def verdictRound21 : Formula 0 → Verdict
  | .not (.ex (.and (.not (.eq a b)) (.eq c d))) => r21NotExNotEqAndEq a b c d
  | .not (.ex (.and (.eq c d) (.not (.eq a b)))) => r21NotExNotEqAndEq a b c d
  | .ex (.not (.ex (.ex (.eq a b)))) => r21ExNotExExSignSplit a b
  | .ex (.ex (.eq a b)) => r21ExExEqSplit a b
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) => r21NotExExEqAndEq a1 b1 a2 b2
  | .not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) => r21NotExExNotEqAndEq a1 b1 a2 b2
  | .not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) => r21NotExExNotEqAndEq a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound21_sound (φ : Formula 0) : (verdictRound21 φ).Holds φ := by
  match φ with
  | .not (.ex (.and (.not (.eq a b)) (.eq c d))) => exact r21NotExNotEqAndEq_sound a b c d
  | .not (.ex (.and (.eq c d) (.not (.eq a b)))) =>
    have h := r21NotExNotEqAndEq_sound a b c d
    simp only [verdictRound21]
    cases hv : r21NotExNotEqAndEq a b c d with
    | witness x => rw [hv] at h; intro ⟨y, h1, h2⟩; exact h ⟨y, h2, h1⟩
    | unsat => rw [hv] at h; intro x hsat; exact h x (fun ⟨y, h1, h2⟩ => hsat ⟨y, h2, h1⟩)
    | unknown => trivial
    | constSat | allLe _ | notUnique _ =>
      unfold r21NotExNotEqAndEq at hv; split at hv
      · cases hv
      · dsimp only at hv; split at hv <;> cases hv
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r21ExNotExExSignSplit_sound a b
  | .ex (.ex (.eq a b)) => exact r21ExExEqSplit_sound a b
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) => exact r21NotExExEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) => exact r21NotExExNotEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) =>
    have h := r21NotExExNotEqAndEq_sound a1 b1 a2 b2
    simp only [verdictRound21]
    cases hv : r21NotExExNotEqAndEq a1 b1 a2 b2 with
    | witness x => rw [hv] at h; intro ⟨y1, y2, h1, h2⟩; exact h ⟨y1, y2, h2, h1⟩
    | unsat => rw [hv] at h; intro x hsat; exact h x (fun ⟨y1, y2, h1, h2⟩ => hsat ⟨y1, y2, h2, h1⟩)
    | unknown => trivial
    | constSat | allLe _ | notUnique _ =>
      unfold r21NotExExNotEqAndEq at hv; dsimp only at hv; split at hv
      · cases hv
      · split at hv <;> cases hv
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _))
  | .not (.ex (.and (.eq _ _) (.eq _ _))) | .not (.ex (.and (.eq _ _) (.and _ _))) | .not (.ex (.and (.eq _ _) (.ex _)))
  | .not (.ex (.and (.eq _ _) (.not (.not _)))) | .not (.ex (.and (.eq _ _) (.not (.and _ _)))) | .not (.ex (.and (.eq _ _) (.not (.ex _))))
  | .not (.ex (.and (.not (.eq _ _)) (.not _))) | .not (.ex (.and (.not (.eq _ _)) (.and _ _))) | .not (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .not (.ex (.and (.not (.not _)) _)) | .not (.ex (.and (.not (.and _ _)) _)) | .not (.ex (.and (.not (.ex _)) _))
  | .not (.ex (.and (.and _ _) _)) | .not (.ex (.and (.ex _) _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.and (.eq _ _) (.and _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.ex _))))
  | .not (.ex (.ex (.and (.eq _ _) (.not (.not _))))) | .not (.ex (.ex (.and (.eq _ _) (.not (.and _ _))))) | .not (.ex (.ex (.and (.eq _ _) (.not (.ex _)))))
  | .not (.ex (.ex (.and (.not (.eq _ _)) (.not _)))) | .not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _)))) | .not (.ex (.ex (.and (.not (.eq _ _)) (.ex _))))
  | .not (.ex (.ex (.and (.not (.not _)) _))) | .not (.ex (.ex (.and (.not (.and _ _)) _))) | .not (.ex (.ex (.and (.not (.ex _)) _)))
  | .not (.ex (.ex (.and (.and _ _) _))) | .not (.ex (.ex (.and (.ex _) _))) =>
    trivial

/-! ## Round 22: `∃¬∃¬∃EQ` Overshoot, `¬∃¬∃¬∃EQ` Witness/Identity, `¬∃¬∃EQ` Fixed-`x` Witness, `∃¬∃∃¬∃EQ` Instantiation -/

private def triAddR3 : TriPoly → TriPoly → TriPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => BivPoly.add a b :: triAddR3 as bs

private theorem triEval_addR3 (p q : TriPoly) (x y z : Int) :
    triEval (triAddR3 p q) x y z = triEval p x y z + triEval q x y z := by
  induction p generalizing q with
  | nil => simp [triAddR3, triEval]
  | cons a as ih =>
    cases q with
    | nil => simp [triAddR3, triEval]
    | cons b bs => simp only [triAddR3, triEval, BivPoly.eval_add, ih]; ring

/-- Shift the outermost (`y2`) variable of a `TriPoly` by `+1`: `triEval (triShiftZ1 t) x y z = triEval t x y (z + 1)`. -/
private def triShiftZ1 : TriPoly → TriPoly
  | [] => []
  | b :: bs =>
    let s := triShiftZ1 bs
    triAddR3 [b] (triAddR3 s ([] :: s))

private theorem eval_triShiftZ1 (t : TriPoly) (x y z : Int) :
    triEval (triShiftZ1 t) x y z = triEval t x y (z + 1) := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [triShiftZ1, triEval_addR3, triEval, BivPoly.eval, ih]
    ring

private def triNoZeroZSplit (d : TriPoly) : Bool :=
  triNoZeroSign d ||
  match d with
  | [] => false
  | c0 :: _ => bivUnsatAll c0 && triNoZeroSign (triShiftZ1 d)

private theorem triNoZeroZSplit_sound (d : TriPoly) (h : triNoZeroZSplit d = true) (x y1 y2 : Nat) :
    triEval d (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
  unfold triNoZeroZSplit at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact triNoZeroSign_sound d h1 x y1 y2
  · cases d with
    | nil => cases h2
    | cons c0 bs =>
      simp only [Bool.and_eq_true] at h2
      cases y2 with
      | zero =>
        simp only [triEval, Int.ofNat_zero, zero_mul, add_zero]
        exact bivUnsatAll_sound c0 h2.1 x y1
      | succ y2' =>
        have hne := triNoZeroSign_sound _ h2.2 x y1 y2'
        rw [eval_triShiftZ1] at hne
        have hc : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
        rwa [hc]

private def termNoVarsBelowR3 (k : Nat) {d : Nat} : Term d → Bool
  | .zero => true
  | .var i => decide (k ≤ i.val)
  | .succ t => termNoVarsBelowR3 k t
  | .add a b => termNoVarsBelowR3 k a && termNoVarsBelowR3 k b
  | .mul a b => termNoVarsBelowR3 k a && termNoVarsBelowR3 k b

private theorem termNoVarsBelowR3_indep (k : Nat) {d : Nat} (t : Term d) (h : termNoVarsBelowR3 k t = true)
    (env1 env2 : Fin (d + 1) → Nat) (heq : ∀ i : Fin (d + 1), k ≤ i.val → env1 i = env2 i) :
    t.eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i => simp only [termNoVarsBelowR3, decide_eq_true_eq] at h; exact heq i h
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termNoVarsBelowR3, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termNoVarsBelowR3, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

/-- `∃y1 ¬∃y2 ¬∃y3. a = b` (`∃y1 ∀y2 ∃y3. a = b`): instantiate `y2 := c(x, y1)` (independent of `y3`)
    and check `triNoZeroZSplit` → `.unsat`. -/
private def r22ExNotExNotEx (a b : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩ -- y1
  let v2 : Term 2 := .var ⟨2, by decide⟩ -- x
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero),
      v1, v2, .succ v1, .succ v2,
      .succ (.add v1 v2),
      .succ (.succ (.add v1 v2)),
      .succ (.succ (.mul v1 v2)),
      .succ (.add (.mul v1 v2) (.add v1 v2)),
      .succ (.add (.mul v1 v1) (.mul v2 v2)) ]
  if cands.any (fun c =>
       termNoVarsBelowR3 1 c &&
       triNoZeroZSplit (triSub (termToTriPoly (substTermAt 1 (by decide) c a))
                               (termToTriPoly (substTermAt 1 (by decide) c b))))
  then .unsat else .unknown

private theorem r22ExNotExNotEx_sound (a b : Term 3) :
    (r22ExNotExNotEx a b).Holds (.ex (.not (.ex (.not (.ex (.eq a b)))))) := by
  unfold r22ExNotExNotEx
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨c, _, hno0, hc⟩ := h
    intro x ⟨y1, hno⟩
    set y2 := c.eval (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x)))
    apply hno
    refine ⟨y2, fun ⟨y3, heq⟩ => ?_⟩
    have hc_eq : c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) = y2 :=
      termNoVarsBelowR3_indep 1 c hno0 _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
    have hne := triNoZeroZSplit_sound _ hc x y1 y3
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt, hc_eq] at hne
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv, heq] at hne
    exact hne (Int.sub_self _)
  · trivial

/-- Check `bivUnsatAll` on `triEvalXConst x d`, OR `y3 = 0 / y3 ≥ 1` split on `BivPoly` in `(y1, y3)`. -/
private def bivNoZeroY3Split (b : BivPoly) : Bool :=
  bivUnsatAll b ||
  match b with
  | [] => false
  | p0 :: _ => polyNoNatRoot p0 && bivUnsatAll (bivShiftY1 b)

private theorem bivNoZeroY3Split_sound (b : BivPoly) (h : bivNoZeroY3Split b = true) (y1 y3 : Nat) :
    BivPoly.eval b (y1 : Int) (y3 : Int) ≠ 0 := by
  unfold bivNoZeroY3Split at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact bivUnsatAll_sound b h1 y1 y3
  · cases b with
    | nil => cases h2
    | cons p0 ps =>
      simp only [Bool.and_eq_true] at h2
      cases y3 with
      | zero =>
        simp only [BivPoly.eval, Int.ofNat_zero, zero_mul, add_zero]
        exact polyNoNatRoot_sound p0 h2.1 y1
      | succ y3' =>
        have hne := bivUnsatAll_sound _ h2.2 y1 y3'
        rw [eval_bivShiftY1] at hne
        have hc : ((y3' + 1 : Nat) : Int) = (y3' : Int) + 1 := by push_cast; ring
        rwa [hc]

private def r22NotExNotExNotExV2 (a b : Term 3) : Verdict :=
  let v2 : Term 2 := .var ⟨2, by decide⟩ -- x
  let c1s : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero), v2, .succ v2, .add v2 v2, .mul v2 v2, .succ (.mul v2 v2) ]
  if c1s.any (fun c1 =>
       termNoVarsBelowR3 2 c1 &&
       triMonomLinSolExists (triSub (termToTriPoly (substTermAt 2 (by decide) c1 a))
                                    (termToTriPoly (substTermAt 2 (by decide) c1 b))))
  then .unsat
  else
    let v1 : Term 2 := .var ⟨1, by decide⟩ -- y1
    let c2s : List (Term 2) :=
      [ .zero, .succ .zero, .succ (.succ .zero),
        .succ v1, .succ (.add v1 v1), .succ (.mul v1 v1), .succ (.succ (.mul v1 v1)) ]
    match findNatOpt 5 (fun x =>
      c2s.any (fun c2 =>
        termNoVarsBelowR3 1 c2 &&
        bivNoZeroY3Split (triEvalXConst (x : Int)
          (triSub (termToTriPoly (substTermAt 1 (by decide) c2 a))
                  (termToTriPoly (substTermAt 1 (by decide) c2 b)))))) with
    | some x => .witness x
    | none => .unknown

private theorem r22NotExNotExNotExV2_sound (a b : Term 3) :
    (r22NotExNotExNotExV2 a b).Holds (.not (.ex (.not (.ex (.not (.ex (.eq a b))))))) := by
  unfold r22NotExNotExNotExV2
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨c1, _, hno2, hlin⟩ := h
    intro x hsat
    set y1 := c1.eval (extendEnv 0 (extendEnv 0 (fun _ : Fin 1 => x)))
    apply hsat
    refine ⟨y1, fun ⟨y2, hno3⟩ => ?_⟩
    obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hlin x y2
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
    have hc1 : c1.eval (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x))) = y1 :=
      termNoVarsBelowR3_indep 2 c1 hno2 _ _ (fun ⟨iv, hi⟩ h2 => by
        match iv with | 0 | 1 => simp at h2 | 2 => rfl)
    rw [hc1] at hy3
    have hinv : Size15New.insEnv (d := 2) 2 (by decide) y1 (extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv] at hy3
    exact hno3 ⟨y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · cases hf : findNatOpt 5 _ with
    | none => trivial
    | some x =>
      have hx := findNatOpt_sound _ _ hf
      simp only [List.any_eq_true, Bool.and_eq_true] at hx
      obtain ⟨c2, _, hno1, hnz⟩ := hx
      intro ⟨y1, hno2⟩
      set y2 := c2.eval (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x)))
      apply hno2
      refine ⟨y2, fun ⟨y3, heq⟩ => ?_⟩
      have hc2 : c2.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) = y2 :=
        termNoVarsBelowR3_indep 1 c2 hno1 _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
      have hne := bivNoZeroY3Split_sound _ hnz y1 y3
      rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_substTermAt, eval_substTermAt, hc2] at hne
      have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
          extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
      rw [hinv, heq] at hne
      exact hne (Int.sub_self _)

private def bivDivSolAllX (diff : BivPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => Poly.trim c0 == []
  | c0 :: c1 :: rest =>
    if !bivIsZero rest then false
    else if Poly.trim c0 == [] then true
    else match polyDivNegExact c0 c1 with
      | some q => polyNonNegNat q
      | none => false

private theorem bivDivSolAllX_sound (diff : BivPoly) (h : bivDivSolAllX diff = true) (x : Nat) :
    ∃ y : Nat, BivPoly.eval diff (x : Int) (y : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [bivDivSolAllX, beq_iff_eq] at h
    have hc0z : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, h]; rfl
    exact ⟨0, by simp [BivPoly.eval, hc0z]⟩
  | c0 :: c1 :: rest =>
    simp only [bivDivSolAllX] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ y : Int, BivPoly.eval rest (x : Int) y = 0 :=
        fun y => bivIsZero_sound rest hrest (x : Int) y
      split at h
      · rename_i hc0; simp only [beq_iff_eq] at hc0
        have hc0z : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, hc0]; rfl
        exact ⟨0, by simp [BivPoly.eval, hc0z]⟩
      · cases hd : polyDivNegExact c0 c1 with
        | none => rw [hd] at h; cases h
        | some q =>
          rw [hd] at h
          have hnn := polyNonNegNat_sound q h x
          have heq := polyDivNegExact_sound c0 c1 q hd (x : Int)
          refine ⟨(Poly.eval q (x : Int)).toNat, ?_⟩
          have hto : ((Poly.eval q (x : Int)).toNat : Int) = Poly.eval q (x : Int) := Int.toNat_of_nonneg hnn
          simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hto]
          linarith

/-- Check if `∃ y2, BivPoly.eval b y1 y2 = 0` for all `y1 : Nat` by checking `y1 = 0` (small root)
    and `y1 ≥ 1` via `bivDivSolAllX` on `bivShiftX1 b`. -/
private def bivAllY1ExY2 (b : BivPoly) : Bool :=
  bivDivSolAllX b ||
  ((findNatOpt 9 (fun y2 => Poly.eval (bivEvalX 0 b) (y2 : Int) == 0)).isSome &&
   bivDivSolAllX (bivShiftX1 b))

private theorem bivAllY1ExY2_sound (b : BivPoly) (h : bivAllY1ExY2 b = true) (y1 : Nat) :
    ∃ y2 : Nat, BivPoly.eval b (y1 : Int) (y2 : Int) = 0 := by
  unfold bivAllY1ExY2 at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact bivDivSolAllX_sound b h1 y1
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h2
    obtain ⟨⟨y20, hy20⟩, hsh⟩ := h2
    cases y1 with
    | zero =>
      have hc := findNatOpt_sound _ _ hy20
      simp only [beq_iff_eq, eval_bivEvalX] at hc
      exact ⟨y20, hc⟩
    | succ y1' =>
      obtain ⟨y2, hy2⟩ := bivDivSolAllX_sound _ hsh y1'
      rw [eval_bivShiftX1] at hy2
      have hcast : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
      exact ⟨y2, by rw [hcast]; exact hy2⟩

/-- `¬∃y1 ¬∃y2. a = b` (`∀y1 ∃y2. a = b`): fixed `x ∈ 0..6` `bivAllY1ExY2` → `.witness x`. -/
private def r22NotExNotEx (a b : Term 2) : Verdict :=
  let diff := triSub (termToTriPoly a) (termToTriPoly b)
  match findNatOpt 7 (fun x => bivAllY1ExY2 (triEvalXConst (x : Int) diff)) with
  | some x => .witness x
  | none => .unknown

private theorem r22NotExNotEx_sound (a b : Term 2) :
    (r22NotExNotEx a b).Holds (.not (.ex (.not (.ex (.eq a b))))) := by
  unfold r22NotExNotEx
  dsimp only
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, hno⟩
    obtain ⟨y2, hy2⟩ := bivAllY1ExY2_sound _ hx y1
    rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
    exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

/-- `∃y1 ¬∃y2 ∃y3 ¬∃y4. a = b` (`∃y1 ∀y2 y3 ∃y4. a = b`): instantiate `(y2, y3)` with small `(x, y1)`-terms
    and check `triNoZeroZSplit` in `(x, y1, y4)` → `.unsat`. -/
private def r22ExNotExExNotEx (a b : Term 4) : Verdict :=
  let v1_3 : Term 3 := .var ⟨2, by decide⟩ -- y1 in Term 3 (after subst y2)
  let v2_3 : Term 3 := .var ⟨3, by decide⟩ -- x in Term 3
  let v1_2 : Term 2 := .var ⟨1, by decide⟩ -- y1 in Term 2 (after subst y2, y3)
  let v2_2 : Term 2 := .var ⟨2, by decide⟩ -- x in Term 2
  let pairs : List (Term 3 × Term 2) :=
    [ (.zero, .zero), (.zero, .succ .zero), (.succ .zero, .zero),
      (.succ (.succ .zero), .succ .zero), (.succ .zero, .succ (.succ .zero)),
      (.succ v1_3, .zero), (.zero, .succ v1_2),
      (.succ (.add v1_3 v2_3), .zero), (.zero, .succ (.add v1_2 v2_2)) ]
  if pairs.any (fun (c2, c3) =>
       termNoVarsBelowR3 2 c2 && termNoVarsBelowR3 1 c3 &&
       let a1 := substTermAt 2 (by decide) c2 a
       let b1 := substTermAt 2 (by decide) c2 b
       let a2 := substTermAt 1 (by decide) c3 a1
       let b2 := substTermAt 1 (by decide) c3 b1
       triNoZeroZSplit (triSub (termToTriPoly a2) (termToTriPoly b2)))
  then .unsat else .unknown

private theorem r22ExNotExExNotEx_sound (a b : Term 4) :
    (r22ExNotExExNotEx a b).Holds (.ex (.not (.ex (.ex (.not (.ex (.eq a b))))))) := by
  unfold r22ExNotExExNotEx
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨c2, c3⟩, _, ⟨hno2, hno3⟩, hnz⟩ := h
    intro x ⟨y1, hno⟩
    set y2 := c2.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x))))
    set y3 := c3.eval (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x)))
    apply hno
    refine ⟨y2, y3, fun ⟨y4, heq⟩ => ?_⟩
    have hc3 : c3.eval (extendEnv y4 (extendEnv y1 (fun _ : Fin 1 => x))) = y3 :=
      termNoVarsBelowR3_indep 1 c3 hno3 _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
    have hc2 : c2.eval (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) = y2 :=
      termNoVarsBelowR3_indep 2 c2 hno2 _ _ (fun ⟨iv, hi⟩ h2 => by match iv with | 0 | 1 => simp at h2 | 2 | 3 => rfl)
    have hinv1 : Size15New.insEnv (d := 2) 1 (by decide) y3 (extendEnv y4 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    have hinv2 : Size15New.insEnv (d := 3) 2 (by decide) y2
        (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) =
        extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl
    have hne := triNoZeroZSplit_sound _ hnz x y1 y4
    simp only [triEval_sub, eval_termToTriPoly, eval_substTermAt, hc3, hinv1, hc2, hinv2] at hne
    rw [heq] at hne
    exact hne (Int.sub_self _)
  · trivial

private def verdictRound22 : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => r22ExNotExNotEx a b
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) => r22NotExNotExNotExV2 a b
  | .not (.ex (.not (.ex (.eq a b)))) => r22NotExNotEx a b
  | .ex (.not (.ex (.ex (.not (.ex (.eq a b)))))) => r22ExNotExExNotEx a b
  | _ => .unknown

private theorem verdictRound22_sound (φ : Formula 0) : (verdictRound22 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => exact r22ExNotExNotEx_sound a b
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) => exact r22NotExNotExNotExV2_sound a b
  | .not (.ex (.not (.ex (.eq a b)))) => exact r22NotExNotEx_sound a b
  | .ex (.not (.ex (.ex (.not (.ex (.eq a b)))))) => exact r22ExNotExExNotEx_sound a b
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _)))))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.not (.eq _ _))))) | .ex (.not (.ex (.ex (.not (.not _))))) | .ex (.not (.ex (.ex (.not (.and _ _)))))
  | .ex (.not (.ex (.ex (.not (.ex (.not _)))))) | .ex (.not (.ex (.ex (.not (.ex (.and _ _)))))) | .ex (.not (.ex (.ex (.not (.ex (.ex _))))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.eq _ _))))) | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _)))))
  | .not (.ex (.not (.ex (.not (.ex (.not _)))))) | .not (.ex (.not (.ex (.not (.ex (.and _ _)))))) | .not (.ex (.not (.ex (.not (.ex (.ex _)))))) =>
    trivial

/-! ## Round 23: `QuadPoly` for `∃∃¬∃∃EQ`/`∃¬∃∃∃EQ`/`∃¬∃¬∃∃EQ`, `¬∃¬∃¬EQ` Identity, `∃∃¬∃¬EQ` 2-Point, `∃∃(¬EQ∧EQ)` Mod/ForceZero -/

/-- 4-variable polynomial: list of `TriPoly` coefficients in `var 0` (outermost variable). -/
abbrev QuadPoly := List TriPoly

private def quadEval (p : QuadPoly) (x y1 y2 z : Int) : Int :=
  match p with
  | [] => 0
  | t :: ts => triEval t x y1 y2 + z * quadEval ts x y1 y2 z

private def quadAdd : QuadPoly → QuadPoly → QuadPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => triAddR3 a b :: quadAdd as bs

private def quadSub : QuadPoly → QuadPoly → QuadPoly
  | [], q => q.map triNeg
  | p, [] => p
  | a :: as, b :: bs => triSub a b :: quadSub as bs

private def triMulR3 : TriPoly → TriPoly → TriPoly
  | [], _ => []
  | a :: as, q => triAddR3 (q.map (BivPoly.mul a)) ([] :: triMulR3 as q)

private theorem triEval_mulR3 (p q : TriPoly) (x y z : Int) :
    triEval (triMulR3 p q) x y z = triEval p x y z * triEval q x y z := by
  induction p with
  | nil => simp [triMulR3, triEval]
  | cons a as ih =>
    have hmap : ∀ (r : TriPoly), triEval (r.map (BivPoly.mul a)) x y z = BivPoly.eval a x y * triEval r x y z := by
      intro r; induction r with
      | nil => simp [triEval]
      | cons b bs ihr => simp only [List.map, triEval, BivPoly.eval_mul, ihr]; ring
    simp only [triMulR3, triEval_addR3, hmap, triEval, BivPoly.eval, ih]
    ring

private def quadMul : QuadPoly → QuadPoly → QuadPoly
  | [], _ => []
  | a :: as, q => quadAdd (q.map (triMulR3 a)) ([] :: quadMul as q)

private theorem quadEval_add (p q : QuadPoly) (x y1 y2 z : Int) :
    quadEval (quadAdd p q) x y1 y2 z = quadEval p x y1 y2 z + quadEval q x y1 y2 z := by
  induction p generalizing q with
  | nil => simp [quadAdd, quadEval]
  | cons a as ih =>
    cases q with
    | nil => simp [quadAdd, quadEval]
    | cons b bs => simp only [quadAdd, quadEval, triEval_addR3, ih]; ring

private theorem quadEval_sub (p q : QuadPoly) (x y1 y2 z : Int) :
    quadEval (quadSub p q) x y1 y2 z = quadEval p x y1 y2 z - quadEval q x y1 y2 z := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [quadSub, quadEval]
    | cons b bs ihq =>
      change triEval (triNeg b) x y1 y2 + z * quadEval (quadSub [] bs) x y1 y2 z =
        0 - (triEval b x y1 y2 + z * quadEval bs x y1 y2 z)
      simp only [quadEval] at ihq
      rw [triEval_neg, ihq]; ring
  | cons a as ih =>
    cases q with
    | nil => simp [quadSub, quadEval]
    | cons b bs => simp only [quadSub, quadEval, triEval_sub, ih]; ring

private theorem quadEval_mul (p q : QuadPoly) (x y1 y2 z : Int) :
    quadEval (quadMul p q) x y1 y2 z = quadEval p x y1 y2 z * quadEval q x y1 y2 z := by
  induction p with
  | nil => simp [quadMul, quadEval]
  | cons a as ih =>
    have hmap : ∀ (r : QuadPoly), quadEval (r.map (triMulR3 a)) x y1 y2 z = triEval a x y1 y2 * quadEval r x y1 y2 z := by
      intro r; induction r with
      | nil => simp [quadEval]
      | cons b bs ihr => simp only [List.map, quadEval, triEval_mulR3, ihr]; ring
    simp only [quadMul, quadEval_add, hmap, quadEval, triEval, ih]
    ring

/-- Convert `Term 3` (`var 3 = x, var 2 = y1, var 1 = y2, var 0 = z`) to a `QuadPoly`. -/
private def term3ToQuadPoly : Term 3 → QuadPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [[[1]]]]
  | .var ⟨1, _⟩ => [[[], [[1]]]]
  | .var ⟨2, _⟩ => [[[[], [1]]]]
  | .var ⟨3, _⟩ => [[[[0, 1]]]]
  | .succ t => quadAdd (term3ToQuadPoly t) [[[[1]]]]
  | .add a b => quadAdd (term3ToQuadPoly a) (term3ToQuadPoly b)
  | .mul a b => quadMul (term3ToQuadPoly a) (term3ToQuadPoly b)

private theorem eval_term3ToQuadPoly (t : Term 3) (x y1 y2 z : Nat) :
    quadEval (term3ToQuadPoly t) (x : Int) (y1 : Int) (y2 : Int) (z : Int) =
    (t.eval (extendEnv z (extendEnv y2 (extendEnv y1 (fun _ => x)))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 | 3 => simp [term3ToQuadPoly, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [term3ToQuadPoly, quadEval_add, ih, quadEval, triEval, BivPoly.eval, Poly.eval, Term.eval]
  | add a b iha ihb => simp [term3ToQuadPoly, quadEval_add, iha, ihb, Term.eval]
  | mul a b iha ihb => simp [term3ToQuadPoly, quadEval_mul, iha, ihb, Term.eval]

private def quadStrictlyPos (p : QuadPoly) : Bool :=
  match p with
  | [] => false
  | t0 :: ts =>
    triStrictlyPos t0 && ts.all (fun t => t.all (fun b => b.all Poly.allNonNeg))

private theorem quadEval_nonneg_of_all (p : QuadPoly)
    (h : p.all (fun t => t.all (fun b => b.all Poly.allNonNeg)) = true) (x y1 y2 z : Nat) :
    0 ≤ quadEval p (x : Int) (y1 : Int) (y2 : Int) (z : Int) := by
  induction p with
  | nil => simp [quadEval]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ht := triEval_nonneg_of_all t h.1 x y1 y2
    have hts := ih h.2
    simp only [quadEval]
    have hz : (0 : Int) ≤ (z : Int) := Int.natCast_nonneg z
    nlinarith

private theorem quadStrictlyPos_sound (p : QuadPoly) (h : quadStrictlyPos p = true) (x y1 y2 z : Nat) :
    0 < quadEval p (x : Int) (y1 : Int) (y2 : Int) (z : Int) := by
  cases p with
  | nil => cases h
  | cons t0 ts =>
    simp only [quadStrictlyPos, Bool.and_eq_true] at h
    have ht0 := triStrictlyPos_sound t0 h.1 x y1 y2
    have hts := quadEval_nonneg_of_all ts h.2 x y1 y2 z
    simp only [quadEval]
    have hz : (0 : Int) ≤ (z : Int) := Int.natCast_nonneg z
    nlinarith

private def quadNeg (p : QuadPoly) : QuadPoly := p.map triNeg

private theorem quadEval_neg (p : QuadPoly) (x y1 y2 z : Int) :
    quadEval (quadNeg p) x y1 y2 z = -quadEval p x y1 y2 z := by
  induction p with
  | nil => simp [quadNeg, quadEval]
  | cons t ts ih =>
    change triEval (triNeg t) x y1 y2 + z * quadEval (quadNeg ts) x y1 y2 z =
      -(triEval t x y1 y2 + z * quadEval ts x y1 y2 z)
    rw [triEval_neg, ih]; ring

private def quadIsZero (p : QuadPoly) : Bool := p.all (fun t => t.all bivIsZero)

private theorem quadIsZero_sound (p : QuadPoly) (h : quadIsZero p = true) (x y1 y2 z : Int) :
    quadEval p x y1 y2 z = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [quadIsZero, List.all_cons, Bool.and_eq_true] at h
    simp only [quadEval, triIsZero_sound t h.1, ih h.2, mul_zero, add_zero]

private def triAsConst (t : TriPoly) : Option Int :=
  match t with
  | [] => some 0
  | b :: bs => if bs.all bivIsZero then bivAsConst b else none

private theorem triAsConst_sound (t : TriPoly) (c : Int) (h : triAsConst t = some c) (x y1 y2 : Int) :
    triEval t x y1 y2 = c := by
  cases t with
  | nil => cases h; rfl
  | cons b bs =>
    simp only [triAsConst] at h
    split at h
    · rename_i hbs
      simp only [triEval, bivAsConst_sound b c h x y1, triIsZero_sound bs hbs, mul_zero, add_zero]
    · cases h

private def triDivY2Pow : Nat → TriPoly → Option TriPoly
  | 0, t => some t
  | _ + 1, [] => some []
  | k + 1, b :: bs => if bivIsZero b then triDivY2Pow k bs else none

private theorem eval_triDivY2Pow (k : Nat) (t q : TriPoly) (h : triDivY2Pow k t = some q) (x y1 y2 : Int) :
    triEval t x y1 y2 = y2 ^ k * triEval q x y1 y2 := by
  induction k generalizing t q with
  | zero => cases h; simp
  | succ k ih =>
    cases t with
    | nil => cases h; simp [triEval]
    | cons b bs =>
      simp only [triDivY2Pow] at h
      split at h
      · rename_i hb
        have hq := ih bs q h
        simp only [triEval, bivIsZero_sound b hb, zero_add, hq, pow_succ]; ring
      · cases h

private def triExtractUnitY2 : TriPoly → Option (Nat × Int)
  | [] => none
  | b :: bs =>
    if bivIsZero b then (triExtractUnitY2 bs).map (fun (k, s) => (k + 1, s))
    else if bs.all bivIsZero then
      match bivAsConst b with
      | some 1 => some (0, 1)
      | some (-1) => some (0, -1)
      | _ => none
    else none

private theorem eval_triExtractUnitY2 (t : TriPoly) (k : Nat) (s : Int)
    (h : triExtractUnitY2 t = some (k, s)) (x y1 y2 : Int) :
    (s = 1 ∨ s = -1) ∧ triEval t x y1 y2 = s * y2 ^ k := by
  induction t generalizing k s with
  | nil => cases h
  | cons b bs ih =>
    simp only [triExtractUnitY2] at h
    split at h
    · rename_i hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨k', s'⟩, h', heq⟩ := h
      injection heq with hk hs; subst hk; subst hs
      have ⟨hs1, hbs⟩ := ih k' s' h'
      exact ⟨hs1, by simp only [triEval, bivIsZero_sound b hb, zero_add, hbs, pow_succ]; ring⟩
    · split at h
      · rename_i _ hbs
        cases hc : bivAsConst b with
        | none => rw [hc] at h; cases h
        | some v =>
          rw [hc] at h
          have hb := bivAsConst_sound b v hc x y1
          have hbs0 := triIsZero_sound bs hbs x y1 y2
          match v with
          | 1 => cases h; exact ⟨Or.inl rfl, by simp [triEval, hb, hbs0]⟩
          | -1 => cases h; exact ⟨Or.inr rfl, by simp [triEval, hb, hbs0]⟩
          | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases h
      · cases h

/-- Check if `∃ z : Nat, quadEval diff x y1 y2 z = 0` for all `x, y1, y2 : Nat`
    when `diff = c0 + (±y2^k) * z` with `y2^k ∣ c0` and nonneg quotient! -/
private def quadUnitLinSolExists (diff : QuadPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => c0.all bivIsZero
  | c0 :: c1 :: rest =>
    if !quadIsZero rest then false
    else if c0.all bivIsZero then true
    else match triExtractUnitY2 c1 with
      | none => false
      | some (k, s) =>
        match triDivY2Pow k c0 with
        | none => false
        | some q =>
          let r := if s == 1 then triNeg q else q
          r.all (fun b => b.all Poly.allNonNeg)

private theorem quadUnitLinSolExists_sound (diff : QuadPoly) (h : quadUnitLinSolExists diff = true)
    (x y1 y2 : Nat) : ∃ z : Nat, quadEval diff (x : Int) (y1 : Int) (y2 : Int) (z : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] => simp only [quadUnitLinSolExists] at h; exact ⟨0, by simp [quadEval, triIsZero_sound c0 h]⟩
  | c0 :: c1 :: rest =>
    simp only [quadUnitLinSolExists] at h
    split at h
    · cases h
    · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ z : Int, quadEval rest (x : Int) (y1 : Int) (y2 : Int) z = 0 :=
        fun z => quadIsZero_sound rest hrest (x : Int) (y1 : Int) (y2 : Int) z
      split at h
      · rename_i hc0; exact ⟨0, by simp [quadEval, triIsZero_sound c0 hc0]⟩
      · cases hm : triExtractUnitY2 c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨k, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : triDivY2Pow k c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_triExtractUnitY2 c1 k s hm (x : Int) (y1 : Int) (y2 : Int)
            have hc0 := eval_triDivY2Pow k c0 q hd (x : Int) (y1 : Int) (y2 : Int)
            set r := if s == 1 then triNeg q else q
            have hrnn := triEval_nonneg_of_all r h x y1 y2
            refine ⟨(triEval r (x : Int) (y1 : Int) (y2 : Int)).toNat, ?_⟩
            have hto : ((triEval r (x : Int) (y1 : Int) (y2 : Int)).toNat : Int) =
                triEval r (x : Int) (y1 : Int) (y2 : Int) := Int.toNat_of_nonneg hrnn
            simp only [quadEval, hrest0, mul_zero, add_zero, hto, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr : triEval r (x : Int) (y1 : Int) (y2 : Int) = -triEval q (x : Int) (y1 : Int) (y2 : Int) := by
                simp [r, triEval_neg]
              rw [hr]; ring
            · have hr : triEval r (x : Int) (y1 : Int) (y2 : Int) = triEval q (x : Int) (y1 : Int) (y2 : Int) := by simp [r]
              rw [hr]; ring

/-- `∃y1 ∃y2 ¬∃y3 ∃y4. a = b`: substitute `y3` or `y4` with small `(x, y1, y2)` terms and solve linearly → `.unsat`. -/
private def r23ExExNotExEx (a b : Term 4) : Verdict :=
  let v1 : Term 3 := .var ⟨1, by decide⟩ -- y2
  let v2 : Term 3 := .var ⟨2, by decide⟩ -- y1
  let v3 : Term 3 := .var ⟨3, by decide⟩ -- x
  let cands : List (Term 3) :=
    [ .zero, .succ .zero, v1, v2, v3,
      .add v1 v2, .add v1 v3, .add v2 v3,
      .mul v1 v2, .mul v1 (.succ v2), .mul v2 (.succ v1),
      .add (.add v1 v2) v3 ]
  if cands.any (fun c =>
       quadUnitLinSolExists (quadSub (term3ToQuadPoly (substTermAt 1 (by decide) c a))
                                     (term3ToQuadPoly (substTermAt 1 (by decide) c b)))) ||
     cands.any (fun c =>
       quadUnitLinSolExists (quadSub (term3ToQuadPoly (subst0T c a))
                                     (term3ToQuadPoly (subst0T c b))))
  then .unsat else .unknown

private theorem r23ExExNotExEx_sound (a b : Term 4) :
    (r23ExExNotExEx a b).Holds (.ex (.ex (.not (.ex (.ex (.eq a b)))))) := by
  unfold r23ExExNotExEx
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    intro x ⟨y1, y2, hno⟩
    rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · obtain ⟨y4, hy4⟩ := quadUnitLinSolExists_sound _ hc x y1 y2
      rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, eval_substTermAt, eval_substTermAt] at hy4
      set y3 := c.eval (extendEnv y4 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))))
      have hinv : Size15New.insEnv (d := 3) 1 (by decide) y3
          (extendEnv y4 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) =
          extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl
      rw [hinv] at hy4
      exact hno ⟨y3, y4, Int.ofNat.inj (Int.sub_eq_zero.mp hy4)⟩
    · obtain ⟨y3, hy3⟩ := quadUnitLinSolExists_sound _ hc x y1 y2
      rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, eval_subst0T, eval_subst0T] at hy3
      exact hno ⟨y3, c.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))),
        Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · trivial

/-- `∃y1 ¬∃y2 ∃y3 ∃y4. a = b`: instantiate `y2 := 0` or `1` and run `r23ExExNotExEx`'s linear solver → `.unsat`. -/
private def r23ExNotExExEx (a b : Term 4) : Verdict :=
  let v2 : Term 3 := .var ⟨2, by decide⟩ -- y1
  let v3 : Term 3 := .var ⟨3, by decide⟩ -- x
  let c2s : List (Term 3) := [ .zero, .succ .zero, v2, v3 ]
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .var ⟨1, by decide⟩, .var ⟨2, by decide⟩,
      .add (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩),
      .mul (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩) ]
  if c2s.any (fun c2 =>
       let a1 := substTermAt 2 (by decide) c2 a
       let b1 := substTermAt 2 (by decide) c2 b
       cands.any (fun c =>
         triMonomLinSolExists (triSub (termToTriPoly (substTermAt 1 (by decide) c a1))
                                      (termToTriPoly (substTermAt 1 (by decide) c b1)))) ||
       cands.any (fun c =>
         triMonomLinSolExists (triSub (termToTriPoly (subst0T c a1))
                                      (termToTriPoly (subst0T c b1)))))
  then .unsat else .unknown

private theorem r23ExNotExExEx_sound (a b : Term 4) :
    (r23ExNotExExEx a b).Holds (.ex (.not (.ex (.ex (.ex (.eq a b)))))) := by
  unfold r23ExNotExExEx
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨c2, _, hinner⟩ := h
    intro x ⟨y1, hno⟩
    rcases hinner with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · obtain ⟨y4, hy4⟩ := triMonomLinSolExists_sound _ hc x y1
      set y3 := c.eval (extendEnv y4 (extendEnv y1 (fun _ : Fin 1 => x))) with hy3_def
      have hinv1 : Size15New.insEnv (d := 2) 1 (by decide) y3 (extendEnv y4 (extendEnv y1 (fun _ : Fin 1 => x))) =
          extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
      set y2 := c2.eval (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) with hy2_def
      have hinv2 : Size15New.insEnv (d := 3) 2 (by decide) y2
          (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) =
          extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl
      simp only [triEval_sub, eval_termToTriPoly, eval_substTermAt] at hy4
      simp only [← hy3_def, hinv1, ← hy2_def, hinv2] at hy4
      exact hno ⟨y2, y3, y4, Int.ofNat.inj (Int.sub_eq_zero.mp hy4)⟩
    · obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hc x y1
      set y4 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) with hy4_def
      set y2 := c2.eval (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) with hy2_def
      have hinv2 : Size15New.insEnv (d := 3) 2 (by decide) y2
          (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) =
          extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl
      simp only [triEval_sub, eval_termToTriPoly, eval_subst0T, eval_substTermAt] at hy3
      simp only [← hy4_def, ← hy2_def, hinv2] at hy3
      exact hno ⟨y2, y3, y4, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · trivial

/-- `∃y1 ¬∃y2 ¬∃y3 ∃y4. a = b` (`∃y1 ∀y2 ∃y3 ∃y4. a = b`): overshoot in `y2` via `quadStrictlyPos` → `.unsat`. -/
private def r23ExNotExNotExEx (a b : Term 4) : Verdict :=
  let v2 : Term 3 := .var ⟨2, by decide⟩ -- y1
  let v3 : Term 3 := .var ⟨3, by decide⟩ -- x
  let cands : List (Term 3) :=
    [ .zero, .succ .zero, .succ v2, .succ v3,
      .succ (.add v2 v3), .succ (.mul v2 v3),
      .succ (.add (.mul v2 v3) (.add v2 v3)) ]
  if cands.any (fun c2 =>
       termNoVarsBelowR3 2 c2 &&
       let d := quadSub (term3ToQuadPoly (substTermAt 2 (by decide) c2 a))
                        (term3ToQuadPoly (substTermAt 2 (by decide) c2 b))
       quadStrictlyPos d || quadStrictlyPos (quadNeg d))
  then .unsat else .unknown

private theorem r23ExNotExNotExEx_sound (a b : Term 4) :
    (r23ExNotExNotExEx a b).Holds (.ex (.not (.ex (.not (.ex (.ex (.eq a b))))))) := by
  unfold r23ExNotExNotExEx
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨c2, _, hno2, hpos⟩ := h
    intro x ⟨y1, hno⟩
    set y2 := c2.eval (extendEnv 0 (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x))))
    apply hno
    refine ⟨y2, fun ⟨y3, y4, heq⟩ => ?_⟩
    have hc2 : c2.eval (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) = y2 :=
      termNoVarsBelowR3_indep 2 c2 hno2 _ _ (fun ⟨iv, hi⟩ h2 => by match iv with | 0 | 1 => simp at h2 | 2 | 3 => rfl)
    have hinv : Size15New.insEnv (d := 3) 2 (by decide) y2
        (extendEnv y4 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))) =
        extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl
    have hz : quadEval (quadSub (term3ToQuadPoly (substTermAt 2 (by decide) c2 a))
                                (term3ToQuadPoly (substTermAt 2 (by decide) c2 b)))
        (x : Int) (y1 : Int) (y3 : Int) (y4 : Int) = 0 := by
      simp only [quadEval_sub, eval_term3ToQuadPoly, eval_substTermAt, hc2, hinv]
      rw [heq]; exact Int.sub_self _
    rcases hpos with hp | hn
    · have := quadStrictlyPos_sound _ hp x y1 y3 y4; omega
    · have := quadStrictlyPos_sound _ hn x y1 y3 y4; rw [quadEval_neg] at this; omega
  · trivial

/-- `¬∃y1 ¬∃y2 ¬(a = b)` (`∀y1 ∃y2. a ≠ b`): if `y1 = p(x)` makes `a = b` an identity in `(x, y2)` → `.unsat`. -/
private def r23NotExNotExNot (a b : Term 2) : Verdict :=
  let diff := triSub (termToTriPoly a) (termToTriPoly b)
  let ps : List Poly := [ [], [1], [2], [0, 1], [1, 1], [0, 2], [0, 0, 1] ]
  if ps.any (fun p => polyNonNegNat p && bivIsZero (triEvalY1Poly p diff))
  then .unsat else .unknown

private theorem r23NotExNotExNot_sound (a b : Term 2) :
    (r23NotExNotExNot a b).Holds (.not (.ex (.not (.ex (.not (.eq a b)))))) := by
  unfold r23NotExNotExNot
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨p, _, hnn, hz⟩ := h
    intro x hsat
    have hpnn := polyNonNegNat_sound p hnn x
    set y1 := (Poly.eval p (x : Int)).toNat
    have hto : (y1 : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
    apply hsat
    refine ⟨y1, fun ⟨y2, hne⟩ => ?_⟩
    have h0 := bivIsZero_sound _ hz (x : Int) (y2 : Int)
    rw [eval_triEvalY1Poly, ← hto, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at h0
    exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp h0))
  · trivial

/-- Modular obstruction for `TriPoly` (`m ∈ [2, 3, 4, 5, 8]`). -/
private def triModUnsatR3 (t : TriPoly) : Bool :=
  ([2, 3, 4, 5, 8] : List Nat).any fun m =>
    (List.range m).all fun rx =>
      (List.range m).all fun r1 =>
        (List.range m).all fun r2 =>
          triEval t (rx : Int) (r1 : Int) (r2 : Int) % (m : Int) != 0

private theorem polyEval_mod_congrR3 (p : Poly) (m x1 x2 : Int) (hx : x1 % m = x2 % m) :
    Poly.eval p x1 % m = Poly.eval p x2 % m := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly.eval]
    calc (c + x1 * Poly.eval cs x1) % m
        = (c % m + (x1 % m * (Poly.eval cs x1 % m)) % m) % m := by rw [Int.add_emod, Int.mul_emod]
      _ = (c % m + (x2 % m * (Poly.eval cs x2 % m)) % m) % m := by rw [hx, ih]
      _ = (c + x2 * Poly.eval cs x2) % m := by rw [← Int.mul_emod, ← Int.add_emod]

private theorem triEval_mod_congr (t : TriPoly) (m x1 x2 y1 y2 z1 z2 : Int)
    (hx : x1 % m = x2 % m) (hy : y1 % m = y2 % m) (hz : z1 % m = z2 % m) :
    triEval t x1 y1 z1 % m = triEval t x2 y2 z2 % m := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [triEval]
    have hb : BivPoly.eval b x1 y1 % m = BivPoly.eval b x2 y2 % m := by
      induction b with
      | nil => rfl
      | cons p ps ihb =>
        simp only [BivPoly.eval]
        have hp := polyEval_mod_congrR3 p m x1 x2 hx
        calc (Poly.eval p x1 + y1 * BivPoly.eval ps x1 y1) % m
            = (Poly.eval p x1 % m + (y1 % m * (BivPoly.eval ps x1 y1 % m)) % m) % m := by rw [Int.add_emod, Int.mul_emod]
          _ = (Poly.eval p x2 % m + (y2 % m * (BivPoly.eval ps x2 y2 % m)) % m) % m := by rw [hp, hy, ihb]
          _ = (Poly.eval p x2 + y2 * BivPoly.eval ps x2 y2) % m := by rw [← Int.mul_emod, ← Int.add_emod]
    calc (BivPoly.eval b x1 y1 + z1 * triEval bs x1 y1 z1) % m
        = (BivPoly.eval b x1 y1 % m + (z1 % m * (triEval bs x1 y1 z1 % m)) % m) % m := by rw [Int.add_emod, Int.mul_emod]
      _ = (BivPoly.eval b x2 y2 % m + (z2 % m * (triEval bs x2 y2 z2 % m)) % m) % m := by rw [hb, hz, ih]
      _ = (BivPoly.eval b x2 y2 + z2 * triEval bs x2 y2 z2) % m := by rw [← Int.mul_emod, ← Int.add_emod]

private theorem triModUnsatR3_sound (t : TriPoly) (h : triModUnsatR3 t = true) (x y1 y2 : Nat) :
    triEval t (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
  unfold triModUnsatR3 at h
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨m, hm_mem, hall⟩ := h
  have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
  have hne := hall (x % m) (Nat.mod_lt x hm) (y1 % m) (Nat.mod_lt y1 hm) (y2 % m) (Nat.mod_lt y2 hm)
  have hc := triEval_mod_congr t (m : Int) (x : Int) ((x % m : Nat) : Int)
    (y1 : Int) ((y1 % m : Nat) : Int) (y2 : Int) ((y2 % m : Nat) : Int)
    (by push_cast; exact (Int.emod_emod (x : Int) (m : Int)).symm)
    (by push_cast; exact (Int.emod_emod (y1 : Int) (m : Int)).symm)
    (by push_cast; exact (Int.emod_emod (y2 : Int) (m : Int)).symm)
  intro hz; rw [hz] at hc; exact hne (by simpa using hc.symm)

private def triHeadBiv : TriPoly → BivPoly
  | b0 :: _ => b0
  | [] => []

private theorem eval_triHeadBiv (t : TriPoly) (x y : Int) :
    BivPoly.eval (triHeadBiv t) x y = triEval t x y 0 := by
  cases t with
  | nil => rfl
  | cons b0 bs => simp [triHeadBiv, triEval]

/-- `∃y1 ∃y2 ¬∃y3 ¬(a = b)` (`∃y1 y2 ∀y3. a = b`): 2-point check at `y3 = 0` and `y3 = 1` → `.unsat`. -/
private def r23ExExNotExNot (a b : Term 3) : Verdict :=
  let d0 := triSub (termToTriPoly (subst0T .zero a)) (termToTriPoly (subst0T .zero b))
  let d1 := triSub (termToTriPoly (subst0T (.succ .zero) a)) (termToTriPoly (subst0T (.succ .zero) b))
  let diff := triSub d1 d0
  if triNoZeroSign d0 || triModUnsatR3 d0 || triNoZeroSign d1 || triModUnsatR3 d1 ||
     triNoZeroSign diff ||
     (bivUnsatAll (triHeadBiv d0) && triNoZeroSign (triShiftZ1 diff)) ||
     (bivUnsatAll (triEvalY1Const 0 d0) && triNoZeroSign (triShiftY1 diff)) ||
     (bivUnsatAll (triEvalXConst 0 d0) && triNoZeroSign (triShiftX1 diff))
  then .unsat else .unknown

private theorem r23ExExNotExNot_sound (a b : Term 3) :
    (r23ExExNotExNot a b).Holds (.ex (.ex (.not (.ex (.not (.eq a b)))))) := by
  unfold r23ExExNotExNot
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y1, y2, hno⟩
    have h0 : a.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
              b.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      by_contra hne; exact hno ⟨0, hne⟩
    have h1 : a.eval (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
              b.eval (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      by_contra hne; exact hno ⟨1, hne⟩
    set d0 := triSub (termToTriPoly (subst0T .zero a)) (termToTriPoly (subst0T .zero b))
    set d1 := triSub (termToTriPoly (subst0T (.succ .zero) a)) (termToTriPoly (subst0T (.succ .zero) b))
    have hz0 : triEval d0 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d0, triEval_sub, eval_termToTriPoly, eval_subst0T, Term.eval, h0]; exact Int.sub_self _
    have hz1 : triEval d1 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d1, triEval_sub, eval_termToTriPoly, eval_subst0T, Term.eval, h1]; exact Int.sub_self _
    have hzd : triEval (triSub d1 d0) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, hz1, hz0]; ring
    rcases h with ((((((hc | hc) | hc) | hc) | hc) | ⟨hb0, hsh⟩) | ⟨hb0, hsh⟩) | ⟨hb0, hsh⟩
    · exact triNoZeroSign_sound d0 hc x y1 y2 hz0
    · exact triModUnsatR3_sound d0 hc x y1 y2 hz0
    · exact triNoZeroSign_sound d1 hc x y1 y2 hz1
    · exact triModUnsatR3_sound d1 hc x y1 y2 hz1
    · exact triNoZeroSign_sound _ hc x y1 y2 hzd
    · cases y2 with
      | zero =>
        exact bivUnsatAll_sound (triHeadBiv d0) hb0 x y1 (by rw [eval_triHeadBiv]; exact hz0)
      | succ y2' =>
        have hne := triNoZeroSign_sound _ hsh x y1 y2'
        rw [eval_triShiftZ1] at hne
        have hc : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
        rw [hc] at hzd; exact hne hzd
    · cases y1 with
      | zero => exact bivUnsatAll_sound _ hb0 x y2 (by rw [eval_triEvalY1Const]; exact hz0)
      | succ y1' =>
        have hne := triNoZeroSign_sound _ hsh x y1' y2
        rw [eval_triShiftY1] at hne
        have hc : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
        rw [hc] at hzd; exact hne hzd
    · cases x with
      | zero => exact bivUnsatAll_sound _ hb0 y1 y2 (by rw [eval_triEvalXConst]; exact hz0)
      | succ x' =>
        have hne := triNoZeroSign_sound _ hsh x' y1 y2
        rw [eval_triShiftX1] at hne
        have hc : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
        rw [hc] at hzd; exact hne hzd
  · trivial

/-- `∃y1 ∃y2. (¬(a1 = b1) ∧ a2 = b2)`: mod unsat, 2×2 split unsat, OR forced `(y1 = 0, y2 = 0)` contradiction → `.unsat`. -/
private def r23ExExNotEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  if triModUnsatR3 d2 || (r21ExExEqSplit a2 b2 == .unsat) ||
     (triNoZeroSign (triShiftY1 d2) && triNoZeroSign (triShiftZ1 d2) &&
      (let p2 := bivEvalY 0 (triHeadBiv d2)
       let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
       let p1 := bivEvalY 0 (triHeadBiv d1)
       Poly.trim p1 == [] ||
       ((polyPosFrom 1 p2 || polyPosFrom 1 (Poly.neg p2)) &&
        a1.eval (extendEnv 0 (extendEnv 0 (fun _ => 0))) == b1.eval (extendEnv 0 (extendEnv 0 (fun _ => 0))))))
  then .unsat else .unknown

private theorem r23ExExNotEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r23ExExNotEqAndEq a1 b1 a2 b2).Holds (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) := by
  unfold r23ExExNotEqAndEq
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    intro x ⟨y1, y2, hne, heq⟩
    set d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
    have hz2 : triEval d2 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _
    rcases h with (hm | hsp) | ⟨⟨hy1, hy2⟩, h00⟩
    · exact triModUnsatR3_sound d2 hm x y1 y2 hz2
    · have hs := r21ExExEqSplit_sound a2 b2
      rw [hsp] at hs; exact hs x ⟨y1, y2, heq⟩
    · cases y1 with
      | succ y1' =>
        have h := triNoZeroSign_sound _ hy1 x y1' y2
        rw [eval_triShiftY1] at h
        have hc : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
        rw [hc] at hz2; exact h hz2
      | zero =>
        cases y2 with
        | succ y2' =>
          have h := triNoZeroSign_sound _ hy2 x 0 y2'
          rw [eval_triShiftZ1] at h
          have hc : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
          rw [hc] at hz2; exact h hz2
        | zero =>
          rcases h00 with hp1z | ⟨hxpos, h0eq⟩
          · set d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
            have hpe : Poly.eval (bivEvalY 0 (triHeadBiv d1)) (x : Int) = 0 := by rw [← Poly.eval_trim, hp1z]; rfl
            rw [eval_bivEvalY, eval_triHeadBiv, triEval_sub] at hpe
            change triEval (termToTriPoly a1) (x : Int) ((0 : Nat) : Int) ((0 : Nat) : Int) -
                   triEval (termToTriPoly b1) (x : Int) ((0 : Nat) : Int) ((0 : Nat) : Int) = 0 at hpe
            rw [eval_termToTriPoly, eval_termToTriPoly] at hpe
            exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hpe))
          · cases x with
            | zero => exact hne h0eq
            | succ x' =>
              have hpe : Poly.eval (bivEvalY 0 (triHeadBiv d2)) ((x' + 1 : Nat) : Int) = 0 := by
                rw [eval_bivEvalY, eval_triHeadBiv]; exact hz2
              rcases hxpos with hp | hn
              · have := polyPosFrom_sound 1 _ hp (x' + 1) (by omega); omega
              · have := polyPosFrom_sound 1 _ hn (x' + 1) (by omega); rw [Poly.eval_neg] at this; omega
  · trivial

private def verdictRound23 : Formula 0 → Verdict
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) => r23ExExNotExEx a b
  | .ex (.not (.ex (.ex (.ex (.eq a b))))) => r23ExNotExExEx a b
  | .ex (.not (.ex (.not (.ex (.ex (.eq a b)))))) => r23ExNotExNotExEx a b
  | .not (.ex (.not (.ex (.not (.eq a b))))) => r23NotExNotExNot a b
  | .ex (.ex (.not (.ex (.not (.eq a b))))) => r23ExExNotExNot a b
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) => r23ExExNotEqAndEq a1 b1 a2 b2
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) => r23ExExNotEqAndEq a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound23_sound (φ : Formula 0) : (verdictRound23 φ).Holds φ := by
  match φ with
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) => exact r23ExExNotExEx_sound a b
  | .ex (.not (.ex (.ex (.ex (.eq a b))))) => exact r23ExNotExExEx_sound a b
  | .ex (.not (.ex (.not (.ex (.ex (.eq a b)))))) => exact r23ExNotExNotExEx_sound a b
  | .not (.ex (.not (.ex (.not (.eq a b))))) => exact r23NotExNotExNot_sound a b
  | .ex (.ex (.not (.ex (.not (.eq a b))))) => exact r23ExExNotExNot_sound a b
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) => exact r23ExExNotEqAndEq_sound a1 b1 a2 b2
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) =>
    have h := r23ExExNotEqAndEq_sound a1 b1 a2 b2
    simp only [verdictRound23]
    cases hv : r23ExExNotEqAndEq a1 b1 a2 b2 with
    | unsat => rw [hv] at h; intro x ⟨y1, y2, h1, h2⟩; exact h x ⟨y1, y2, h2, h1⟩
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r23ExExNotEqAndEq at hv; dsimp only at hv; split at hv <;> cases hv
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.eq _ _))))) | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _)))))
  | .ex (.not (.ex (.not (.ex (.ex (.not _)))))) | .ex (.not (.ex (.not (.ex (.ex (.and _ _)))))) | .ex (.not (.ex (.not (.ex (.ex (.ex _))))))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _))))
  | .ex (.not (.ex (.ex (.ex (.not _))))) | .ex (.not (.ex (.ex (.ex (.and _ _))))) | .ex (.not (.ex (.ex (.ex (.ex _)))))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.eq _ _)))) | .ex (.ex (.not (.ex (.and _ _))))
  | .ex (.ex (.not (.ex (.not (.not _))))) | .ex (.ex (.not (.ex (.not (.and _ _))))) | .ex (.ex (.not (.ex (.not (.ex _)))))
  | .ex (.ex (.not (.ex (.ex (.not _))))) | .ex (.ex (.not (.ex (.ex (.and _ _))))) | .ex (.ex (.not (.ex (.ex (.ex _)))))
  | .ex (.ex (.and (.eq _ _) (.eq _ _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.not (.not _)))) | .ex (.ex (.and (.eq _ _) (.not (.and _ _)))) | .ex (.ex (.and (.eq _ _) (.not (.ex _))))
  | .ex (.ex (.and (.not (.eq _ _)) (.not _))) | .ex (.ex (.and (.not (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .ex (.ex (.and (.not (.not _)) _)) | .ex (.ex (.and (.not (.and _ _)) _)) | .ex (.ex (.and (.not (.ex _)) _))
  | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _))))) | .not (.ex (.not (.ex (.not (.ex _))))) =>
    trivial

/-! ## Round 24: `¬∃∃EQ` `x≥2` Param, `∃(¬EQ∧EQ)` 0/1/≥2 Split, `¬∃¬∃EQ` `x`-Elimination, `∃∃(EQ∧EQ)` `y2`-Elimination -/

/-- Check if `∃ y1 y2, a(x, y1, y2) = b(x, y1, y2)` at fixed `x` via `(y1, y2) ∈ (0..8)×(0..8)`. -/
private def hasSmallSol2AtX (a b : Term 2) (x : Nat) : Bool :=
  (findNatOpt 9 (fun y1 =>
    (findNatOpt 9 (fun y2 =>
      let env := extendEnv y2 (extendEnv y1 (fun _ => x))
      a.eval env == b.eval env)).isSome)).isSome

private theorem hasSmallSol2AtX_sound (a b : Term 2) (x : Nat) (h : hasSmallSol2AtX a b x = true) :
    ∃ y1 y2 : Nat,
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  unfold hasSmallSol2AtX at h
  simp only [Option.isSome_iff_exists] at h
  obtain ⟨y1, hy1⟩ := h
  have h1 := findNatOpt_sound _ _ hy1
  simp only [Option.isSome_iff_exists] at h1
  obtain ⟨y2, hy2⟩ := h1
  have h2 := findNatOpt_sound _ _ hy2
  simp only [beq_iff_eq] at h2
  exact ⟨y1, y2, h2⟩

/-- Check if `∀ x ≥ 2, ∃ y : Nat, BivPoly.eval diff x y = 0` via exact poly division with `polyNonNegFrom 2 q`. -/
private def bivDivSolFrom2 (diff : BivPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => Poly.trim c0 == []
  | c0 :: c1 :: rest =>
    if !bivIsZero rest then false
    else if Poly.trim c0 == [] then true
    else match polyDivNegExact c0 c1 with
      | some q => polyNonNegFrom 2 q
      | none => false

private theorem bivDivSolFrom2_sound (diff : BivPoly) (h : bivDivSolFrom2 diff = true) (x : Nat) (hx : 2 ≤ x) :
    ∃ y : Nat, BivPoly.eval diff (x : Int) (y : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [bivDivSolFrom2, beq_iff_eq] at h
    have hc0z : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, h]; rfl
    exact ⟨0, by simp [BivPoly.eval, hc0z]⟩
  | c0 :: c1 :: rest =>
    simp only [bivDivSolFrom2] at h
    split at h
    · cases h
    · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ y : Int, BivPoly.eval rest (x : Int) y = 0 :=
        fun y => bivIsZero_sound rest hrest (x : Int) y
      split at h
      · rename_i hc0; simp only [beq_iff_eq] at hc0
        have hc0z : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, hc0]; rfl
        exact ⟨0, by simp [BivPoly.eval, hc0z]⟩
      · cases hd : polyDivNegExact c0 c1 with
        | none => rw [hd] at h; cases h
        | some q =>
          rw [hd] at h
          have hnn := polyNonNegFrom_sound 2 q h x hx
          have heq := polyDivNegExact_sound c0 c1 q hd (x : Int)
          refine ⟨(Poly.eval q (x : Int)).toNat, ?_⟩
          have hto : ((Poly.eval q (x : Int)).toNat : Int) = Poly.eval q (x : Int) := Int.toNat_of_nonneg hnn
          simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hto]
          linarith

/-- `¬∃y1 ∃y2. a = b`: check `x = 0, 1` via small witness AND `x ≥ 2` via `polyCandsR19` + `bivDivSolFrom2` → `.unsat`. -/
private def r24NotExEx (a b : Term 2) : Verdict :=
  if !(hasSmallSol2AtX a b 0 && hasSmallSol2AtX a b 1) then .unknown
  else
    let diff := triSub (termToTriPoly a) (termToTriPoly b)
    if polyCandsR19.any (fun p => polyNonNegFrom 2 p && bivDivSolFrom2 (triEvalY2Poly p diff)) ||
       polyCandsR19.any (fun p => polyNonNegFrom 2 p && bivDivSolFrom2 (triEvalY1Poly p diff))
    then .unsat else .unknown

private theorem r24NotExEx_sound (a b : Term 2) :
    (r24NotExEx a b).Holds (.not (.ex (.ex (.eq a b)))) := by
  unfold r24NotExEx
  split
  · trivial
  · rename_i h01
    have h01' : hasSmallSol2AtX a b 0 = true ∧ hasSmallSol2AtX a b 1 = true := by
      cases h0 : hasSmallSol2AtX a b 0 <;> cases h1 : hasSmallSol2AtX a b 1 <;> simp_all
    dsimp only
    split
    · rename_i h
      intro x hno
      cases x with
      | zero => exact hno (hasSmallSol2AtX_sound a b 0 h01'.1)
      | succ x' =>
        cases x' with
        | zero => exact hno (hasSmallSol2AtX_sound a b 1 h01'.2)
        | succ x'' =>
          have hge : 2 ≤ x'' + 2 := by omega
          rcases (Bool.or_eq_true _ _).mp h with h2 | h1
          · simp only [List.any_eq_true, Bool.and_eq_true] at h2
            obtain ⟨p, _, hnn, hsol⟩ := h2
            have hpnn := polyNonNegFrom_sound 2 p hnn (x'' + 2) hge
            obtain ⟨y1, hy1⟩ := bivDivSolFrom2_sound _ hsol (x'' + 2) hge
            rw [eval_triEvalY2Poly, triEval_sub] at hy1
            set y2 := (Poly.eval p ((x'' + 2 : Nat) : Int)).toNat
            have hto : (y2 : Int) = Poly.eval p ((x'' + 2 : Nat) : Int) := Int.toNat_of_nonneg hpnn
            rw [← hto, eval_termToTriPoly, eval_termToTriPoly] at hy1
            exact hno ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy1)⟩
          · simp only [List.any_eq_true, Bool.and_eq_true] at h1
            obtain ⟨p, _, hnn, hsol⟩ := h1
            have hpnn := polyNonNegFrom_sound 2 p hnn (x'' + 2) hge
            obtain ⟨y2, hy2⟩ := bivDivSolFrom2_sound _ hsol (x'' + 2) hge
            rw [eval_triEvalY1Poly, triEval_sub] at hy2
            set y1 := (Poly.eval p ((x'' + 2 : Nat) : Int)).toNat
            have hto : (y1 : Int) = Poly.eval p ((x'' + 2 : Nat) : Int) := Int.toNat_of_nonneg hpnn
            rw [← hto, eval_termToTriPoly, eval_termToTriPoly] at hy2
            exact hno ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
    · trivial

/-- Check if `∀ x : Nat, a(x, y) = b(x, y) ∨ c(x, y) ≠ d(x, y)` at fixed `y`. -/
private def r24FixedYNoSol (a b c d : Term 1) (y : Nat) : Bool :=
  let eqP := bivEvalY (y : Int) (BivPoly.sub c.toBivPoly d.toBivPoly)
  let neqP := bivEvalY (y : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)
  Poly.trim neqP == [] || polyNoNatRoot eqP || polyModUnsat eqP ||
  (findNatOpt 6 fun x0 =>
    (polyPosFrom x0 eqP || polyPosFrom x0 (Poly.neg eqP)) &&
    (List.range x0).all fun x =>
      a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x)) ||
      c.eval (extendEnv y (fun _ => x)) != d.eval (extendEnv y (fun _ => x))).isSome

private theorem r24FixedYNoSol_sound (a b c d : Term 1) (y : Nat)
    (h : r24FixedYNoSol a b c d y = true) (x : Nat) :
    ¬ (a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) ∧
       c.eval (extendEnv y (fun _ => x)) = d.eval (extendEnv y (fun _ => x))) := by
  intro ⟨hne, heq⟩
  unfold r24FixedYNoSol at h
  simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
  have hcz : Poly.eval (bivEvalY (y : Int) (BivPoly.sub c.toBivPoly d.toBivPoly)) (x : Int) = 0 := by
    rw [eval_bivEvalY, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
  rcases h with ((hneq0 | hnr) | hmod) | ⟨x0, hx0⟩
  · have hnz : Poly.eval (bivEvalY (y : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)) (x : Int) = 0 := by
      rw [← Poly.eval_trim, hneq0]; rfl
    rw [eval_bivEvalY, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hnz
    exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hnz))
  · exact polyNoNatRoot_sound _ hnr x hcz
  · exact polyModUnsat_sound _ hmod x hcz
  · have hcond := findNatOpt_sound _ _ hx0
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
    by_cases hlt : x < x0
    · rcases hcond.2 x hlt with hab | hcd
      · exact hne hab
      · exact hcd heq
    · have hge : x0 ≤ x := by omega
      rcases hcond.1 with hpos | hneg
      · have := polyPosFrom_sound x0 _ hpos x hge; omega
      · have := polyPosFrom_sound x0 _ hneg x hge; rw [Poly.eval_neg] at this; omega

/-- `∃y1. (¬(a = b) ∧ c = d)`: split `y1 ∈ {0, 1, ≥2}` or `x ∈ {0, 1, ≥2}` (with `x=0`/`y1=0` sub-split!) → `.unsat`. -/
private def r24ExNotEqAndEqSplit (a b c d : Term 1) : Verdict :=
  let diff := BivPoly.sub c.toBivPoly d.toBivPoly
  let fy0 := r24FixedYNoSol a b c d 0
  let fy1 := r24FixedYNoSol a b c d 1
  let fx0 := r21FixedXNoSol a b c d 0
  let fx1 := r21FixedXNoSol a b c d 1
  if (fy0 && (bivUnsatAll (bivShiftY1 diff) || (fx0 && bivUnsatAll (bivShiftX1 (bivShiftY1 diff))))) ||
     (fy0 && fy1 && (bivUnsatAll (bivShiftY1 (bivShiftY1 diff)) ||
                     (fx0 && bivUnsatAll (bivShiftX1 (bivShiftY1 (bivShiftY1 diff)))))) ||
     (fx0 && fx1 && (bivUnsatAll (bivShiftX1 (bivShiftX1 diff)) ||
                     (fy0 && bivUnsatAll (bivShiftY1 (bivShiftX1 (bivShiftX1 diff))))))
  then .unsat else .unknown

private theorem r24ExNotEqAndEqSplit_sound (a b c d : Term 1) :
    (r24ExNotEqAndEqSplit a b c d).Holds (.ex (.and (.not (.eq a b)) (.eq c d))) := by
  unfold r24ExNotEqAndEqSplit
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y, hne, heq⟩
    set diff := BivPoly.sub c.toBivPoly d.toBivPoly
    have hz : BivPoly.eval diff (x : Int) (y : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
    rcases h with (⟨hy0, hy1⟩ | ⟨⟨hy0, hy1⟩, hy2⟩) | ⟨⟨hx0, hx1⟩, hx2⟩
    · cases y with
      | zero => exact r24FixedYNoSol_sound a b c d 0 hy0 x ⟨hne, heq⟩
      | succ y' =>
        rcases hy1 with hall | ⟨hx0, hsh⟩
        · have h := bivUnsatAll_sound _ hall x y'
          rw [eval_bivShiftY1] at h
          have hc : ((y' + 1 : Nat) : Int) = (y' : Int) + 1 := by push_cast; ring
          rw [hc] at hz; exact h hz
        · cases x with
          | zero => exact r21FixedXNoSol_sound a b c d 0 hx0 (y' + 1) ⟨hne, heq⟩
          | succ x' =>
            have h := bivUnsatAll_sound _ hsh x' y'
            rw [eval_bivShiftX1, eval_bivShiftY1] at h
            have hc1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
            have hc2 : ((y' + 1 : Nat) : Int) = (y' : Int) + 1 := by push_cast; ring
            rw [hc1, hc2] at hz; exact h hz
    · cases y with
      | zero => exact r24FixedYNoSol_sound a b c d 0 hy0 x ⟨hne, heq⟩
      | succ y' => cases y' with
        | zero => exact r24FixedYNoSol_sound a b c d 1 hy1 x ⟨hne, heq⟩
        | succ y'' =>
          rcases hy2 with hall | ⟨hx0, hsh⟩
          · have h := bivUnsatAll_sound _ hall x y''
            rw [eval_bivShiftY1, eval_bivShiftY1] at h
            have hc : ((y'' + 2 : Nat) : Int) = (y'' : Int) + 1 + 1 := by push_cast; ring
            rw [hc] at hz; exact h hz
          · cases x with
            | zero => exact r21FixedXNoSol_sound a b c d 0 hx0 (y'' + 2) ⟨hne, heq⟩
            | succ x' =>
              have h := bivUnsatAll_sound _ hsh x' y''
              rw [eval_bivShiftX1, eval_bivShiftY1, eval_bivShiftY1] at h
              have hc1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
              have hc2 : ((y'' + 2 : Nat) : Int) = (y'' : Int) + 1 + 1 := by push_cast; ring
              rw [hc1, hc2] at hz; exact h hz
    · cases x with
      | zero => exact r21FixedXNoSol_sound a b c d 0 hx0 y ⟨hne, heq⟩
      | succ x' => cases x' with
        | zero => exact r21FixedXNoSol_sound a b c d 1 hx1 y ⟨hne, heq⟩
        | succ x'' =>
          rcases hx2 with hall | ⟨hy0, hsh⟩
          · have h := bivUnsatAll_sound _ hall x'' y
            rw [eval_bivShiftX1, eval_bivShiftX1] at h
            have hc : ((x'' + 2 : Nat) : Int) = (x'' : Int) + 1 + 1 := by push_cast; ring
            rw [hc] at hz; exact h hz
          · cases y with
            | zero => exact r24FixedYNoSol_sound a b c d 0 hy0 (x'' + 2) ⟨hne, heq⟩
            | succ y' =>
              have h := bivUnsatAll_sound _ hsh x'' y'
              rw [eval_bivShiftY1, eval_bivShiftX1, eval_bivShiftX1] at h
              have hc1 : ((x'' + 2 : Nat) : Int) = (x'' : Int) + 1 + 1 := by push_cast; ring
              have hc2 : ((y' + 1 : Nat) : Int) = (y' : Int) + 1 := by push_cast; ring
              rw [hc1, hc2] at hz; exact h hz
  · trivial

/-- Convert `Term 2` at fixed `y1 = c` into `(A, B)` where `t(x, c, y2) = A(y2) * x + B(y2)` if linear in `x`
    with `A` a constant! Returns `some (A, B)` (`A : Int, B : Poly` in `y2`). -/
private def polyC0 : Poly → Int | c :: _ => c | [] => 0
private def polyC1 : Poly → Int | _ :: c :: _ => c | _ => 0

private def bivExtractLinearXConst (b : BivPoly) : Option (Int × Poly) :=
  let ok := b.all (fun p => match p with | [] => true | [_] => true | [_, _] => true | _ :: _ :: rest => Poly.trim rest == [])
  if !ok then none
  else
    let b0 : Poly := b.map polyC0
    let b1 : Poly := b.map polyC1
    match Poly.trim b1 with
    | [] => some (0, b0)
    | [a] => some (a, b0)
    | _ => none

private theorem bivExtractLinearXConst_sound (b : BivPoly) (a : Int) (b0 : Poly)
    (h : bivExtractLinearXConst b = some (a, b0)) (x y2 : Int) :
    BivPoly.eval b x y2 = a * x + Poly.eval b0 y2 := by
  unfold bivExtractLinearXConst at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hok; simp only [Bool.not_eq_true', Bool.not_eq_false] at hok
    have hlin : ∀ (l : BivPoly),
        l.all (fun p => match p with | [] => true | [_] => true | [_, _] => true | _ :: _ :: rest => Poly.trim rest == []) = true →
        BivPoly.eval l x y2 = Poly.eval (l.map polyC1) y2 * x + Poly.eval (l.map polyC0) y2 := by
      intro l hl
      induction l with
      | nil => simp [BivPoly.eval, Poly.eval]
      | cons p ps ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hl
        have ih' := ih hl.2
        have hp : Poly.eval p x = polyC1 p * x + polyC0 p := by
          cases p with
          | nil => simp [Poly.eval, polyC0, polyC1]
          | cons c0 r0 => cases r0 with
            | nil => simp [Poly.eval, polyC0, polyC1]
            | cons c1 rest =>
              have hrest : Poly.eval rest x = 0 := by
                cases rest with
                | nil => rfl
                | cons _ _ =>
                  have h1 := hl.1; simp only [beq_iff_eq] at h1
                  rw [← Poly.eval_trim, h1]; rfl
              simp only [Poly.eval, polyC0, polyC1, hrest, mul_zero, add_zero]; ring
        simp only [List.map, BivPoly.eval, Poly.eval, hp, ih']; ring
    have hev := hlin b hok
    cases ht : Poly.trim (b.map polyC1) with
    | nil =>
      rw [ht] at h; cases h
      have hz : Poly.eval (b.map polyC1) y2 = 0 := by rw [← Poly.eval_trim, ht]; rfl
      rw [hz] at hev; simpa using hev
    | cons a' r' =>
      rw [ht] at h
      cases r' with
      | cons _ _ => cases h
      | nil =>
        cases h
        have ha : Poly.eval (b.map polyC1) y2 = a := by rw [← Poly.eval_trim, ht]; simp [Poly.eval]
        rw [ha] at hev; exact hev

/-- Build a `BivPoly` representing `a2 * B1(y2) - a1 * B2(y2')` in `(u = y2, v = y2')`. -/
private def elimXBivPoly (a1 a2 : Int) (b1 b2 : Poly) : BivPoly :=
  let t1 : BivPoly := [Poly.scale a2 b1] -- `a2 * B1(u)` (const in `v`)
  let t2 : BivPoly := b2.map (fun c => [a1 * c]) -- `a1 * B2(v)` (const in `u`)
  BivPoly.sub t1 t2

private theorem eval_elimXBivPoly (a1 a2 : Int) (b1 b2 : Poly) (u v : Int) :
    BivPoly.eval (elimXBivPoly a1 a2 b1 b2) u v = a2 * Poly.eval b1 u - a1 * Poly.eval b2 v := by
  unfold elimXBivPoly
  rw [BivPoly.eval_sub]
  have h1 : BivPoly.eval [Poly.scale a2 b1] u v = a2 * Poly.eval b1 u := by
    simp [BivPoly.eval, Poly.eval_scale]
  have h2 : ∀ (p : Poly), BivPoly.eval (p.map (fun c => [a1 * c])) u v = a1 * Poly.eval p v := by
    intro p; induction p with
    | nil => simp [BivPoly.eval, Poly.eval]
    | cons c cs ih => simp only [List.map, BivPoly.eval, Poly.eval, ih]; ring
  rw [h1, h2]

/-- `¬∃y1 ¬∃y2. a = b` (`∀y1 ∃y2. a = b`): eliminate `x` linearly between `y1 = c1` and `y1 = c2` (`c1 < c2 ∈ 0..3`)
    and check `bivUnsatAll` (or `y2 = 0` impossible + `bivShiftX1`) on the resulting `(y2, y2')` `BivPoly` → `.unsat`. -/
private def r24NotExNotExElimX (a b : Term 2) : Verdict :=
  let diff := triSub (termToTriPoly a) (termToTriPoly b)
  let pairs : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2), (0, 3)]
  if pairs.any (fun (c1, c2) =>
       match bivExtractLinearXConst (triEvalY1Const (c1 : Int) diff),
             bivExtractLinearXConst (triEvalY1Const (c2 : Int) diff) with
       | some (a1, b1), some (a2, b2) =>
         if a1 == 0 && a2 == 0 then false
         else
           let e := elimXBivPoly a1 a2 b1 b2
           bivUnsatAll e ||
           (polyNoNatRoot (bivEvalY 0 (triEvalY1Const (c1 : Int) diff)) && bivUnsatAll (bivShiftX1 e)) ||
           (polyNoNatRoot (bivEvalY 0 (triEvalY1Const (c2 : Int) diff)) && bivUnsatAll (bivShiftY1 e))
       | _, _ => false)
  then .unsat else .unknown

private theorem r24NotExNotExElimX_sound (a b : Term 2) :
    (r24NotExNotExElimX a b).Holds (.not (.ex (.not (.ex (.eq a b))))) := by
  unfold r24NotExNotExElimX
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true] at h
    obtain ⟨⟨c1, c2⟩, _, hp⟩ := h
    cases h1 : bivExtractLinearXConst (triEvalY1Const (c1 : Int) (triSub (termToTriPoly a) (termToTriPoly b))) with
    | none => rw [h1] at hp; cases hp
    | some v1 =>
      rcases v1 with ⟨a1, b1⟩
      cases h2 : bivExtractLinearXConst (triEvalY1Const (c2 : Int) (triSub (termToTriPoly a) (termToTriPoly b))) with
      | none => rw [h1, h2] at hp; cases hp
      | some v2 =>
        rcases v2 with ⟨a2, b2⟩
        rw [h1, h2] at hp; dsimp only at hp
        split at hp
        · cases hp
        · intro x hsat
          have ex1 : ∃ y2, a.eval (extendEnv y2 (extendEnv c1 (fun _ => x))) =
                           b.eval (extendEnv y2 (extendEnv c1 (fun _ => x))) := by
            by_contra hno; exact hsat ⟨c1, hno⟩
          have ex2 : ∃ y2', a.eval (extendEnv y2' (extendEnv c2 (fun _ => x))) =
                            b.eval (extendEnv y2' (extendEnv c2 (fun _ => x))) := by
            by_contra hno; exact hsat ⟨c2, hno⟩
          obtain ⟨y2, hy2⟩ := ex1
          obtain ⟨y2', hy2'⟩ := ex2
          have hz1 : BivPoly.eval (triEvalY1Const (c1 : Int) (triSub (termToTriPoly a) (termToTriPoly b))) (x : Int) (y2 : Int) = 0 := by
            rw [eval_triEvalY1Const, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, hy2]; exact Int.sub_self _
          have hz2 : BivPoly.eval (triEvalY1Const (c2 : Int) (triSub (termToTriPoly a) (termToTriPoly b))) (x : Int) (y2' : Int) = 0 := by
            rw [eval_triEvalY1Const, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, hy2']; exact Int.sub_self _
          have hl1 := bivExtractLinearXConst_sound _ a1 b1 h1 (x : Int) (y2 : Int)
          have hl2 := bivExtractLinearXConst_sound _ a2 b2 h2 (x : Int) (y2' : Int)
          rw [hz1] at hl1; rw [hz2] at hl2
          have hze : BivPoly.eval (elimXBivPoly a1 a2 b1 b2) (y2 : Int) (y2' : Int) = 0 := by
            rw [eval_elimXBivPoly]
            have h1' : a1 * (x : Int) + Poly.eval b1 (y2 : Int) = 0 := hl1.symm
            have h2' : a2 * (x : Int) + Poly.eval b2 (y2' : Int) = 0 := hl2.symm
            calc a2 * Poly.eval b1 (y2 : Int) - a1 * Poly.eval b2 (y2' : Int)
                = a2 * (a1 * (x : Int) + Poly.eval b1 (y2 : Int)) -
                  a1 * (a2 * (x : Int) + Poly.eval b2 (y2' : Int)) := by ring
              _ = 0 := by rw [h1', h2']; ring
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
          rcases hp with (hu | ⟨hnr1, hsh1⟩) | ⟨hnr2, hsh2⟩
          · exact bivUnsatAll_sound _ hu y2 y2' hze
          · cases y2 with
            | zero => exact polyNoNatRoot_sound _ hnr1 x (by rw [eval_bivEvalY]; exact hz1)
            | succ u' =>
              have hne := bivUnsatAll_sound _ hsh1 u' y2'
              rw [eval_bivShiftX1] at hne
              have hc : ((u' + 1 : Nat) : Int) = (u' : Int) + 1 := by push_cast; ring
              rw [hc] at hze; exact hne hze
          · cases y2' with
            | zero => exact polyNoNatRoot_sound _ hnr2 x (by rw [eval_bivEvalY]; exact hz2)
            | succ v' =>
              have hne := bivUnsatAll_sound _ hsh2 y2 v'
              rw [eval_bivShiftY1] at hne
              have hc : ((v' + 1 : Nat) : Int) = (v' : Int) + 1 := by push_cast; ring
              rw [hc] at hze; exact hne hze
  · trivial

/-- Evaluate a `TriPoly` `t(x, y1, y2)` at `y2 = q(x, y1)` (`q : BivPoly`), returning a `BivPoly` in `(x, y1)`. -/
private def triEvalZ_Biv (q : BivPoly) : TriPoly → BivPoly
  | [] => []
  | b :: bs => BivPoly.add b (BivPoly.mul q (triEvalZ_Biv q bs))

private theorem eval_triEvalZ_Biv (q : BivPoly) (t : TriPoly) (x y1 : Int) :
    BivPoly.eval (triEvalZ_Biv q t) x y1 = triEval t x y1 (BivPoly.eval q x y1) := by
  induction t with
  | nil => rfl
  | cons b bs ih => simp only [triEvalZ_Biv, BivPoly.eval_add, BivPoly.eval_mul, triEval, ih]

/-- `∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`: run `r21ExExEqSplit` on either conjunct, OR eliminate `y2` linearly
    (`c1 = ±1`) from one conjunct into the other and check `bivUnsatAll` → `.unsat`. -/
private def r24ExExEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  if (r21ExExEqSplit a1 b1 == .unsat) || (r21ExExEqSplit a2 b2 == .unsat) then .unsat
  else
    let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
    let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
    let elimOk := fun (src dst : TriPoly) =>
      match triUnitLinSolBiv src with
      | some q => bivUnsatAll (triEvalZ_Biv q dst)
      | none => false
    if elimOk d1 d2 || elimOk d2 d1 then .unsat else .unknown

private theorem r24ExExEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r24ExExEqAndEq a1 b1 a2 b2).Holds (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) := by
  have lin_eq : ∀ (src : TriPoly) (q : BivPoly) (x y1 y2 : Int),
      triUnitLinSolBiv src = some q → triEval src x y1 y2 = 0 → y2 = BivPoly.eval q x y1 := by
    intro src q x y1 y2 hq hz
    cases src with
    | nil => cases hq
    | cons c0 r0 => cases r0 with
      | nil => cases hq
      | cons c1 rest =>
        simp only [triUnitLinSolBiv] at hq
        split at hq
        · cases hq
        · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
          have hrest0 := triIsZero_sound rest hrest x y1 y2
          simp only [triEval, hrest0, mul_zero, add_zero] at hz
          cases hc : bivAsConst c1 with
          | none => rw [hc] at hq; cases hq
          | some s =>
            rw [hc] at hq
            have hc1 := bivAsConst_sound c1 s hc x y1
            rw [hc1] at hz
            match s with
            | 1 => cases hq; rw [BivPoly.eval_neg]; linarith
            | -1 => cases hq; linarith
            | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases hq
  unfold r24ExExEqAndEq
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    intro x ⟨y1, y2, h1, h2⟩
    rcases h with hs1 | hs2
    · have hs := r21ExExEqSplit_sound a1 b1; rw [hs1] at hs; exact hs x ⟨y1, y2, h1⟩
    · have hs := r21ExExEqSplit_sound a2 b2; rw [hs2] at hs; exact hs x ⟨y1, y2, h2⟩
  · dsimp only
    split
    · rename_i h
      intro x ⟨y1, y2, h1, h2⟩
      set d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
      set d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
      have hz1 : triEval d1 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h1]; exact Int.sub_self _
      have hz2 : triEval d2 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h2]; exact Int.sub_self _
      rcases (Bool.or_eq_true _ _).mp h with he1 | he2
      · cases hq : triUnitLinSolBiv d1 with
        | none => rw [hq] at he1; cases he1
        | some q =>
          rw [hq] at he1
          have hy2 := lin_eq d1 q (x : Int) (y1 : Int) (y2 : Int) hq hz1
          exact bivUnsatAll_sound _ he1 x y1 (by rw [eval_triEvalZ_Biv, ← hy2]; exact hz2)
      · cases hq : triUnitLinSolBiv d2 with
        | none => rw [hq] at he2; cases he2
        | some q =>
          rw [hq] at he2
          have hy2 := lin_eq d2 q (x : Int) (y1 : Int) (y2 : Int) hq hz2
          exact bivUnsatAll_sound _ he2 x y1 (by rw [eval_triEvalZ_Biv, ← hy2]; exact hz1)
    · trivial

private def verdictRound24 : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) => r24NotExEx a b
  | .ex (.and (.not (.eq a b)) (.eq c d)) => r24ExNotEqAndEqSplit a b c d
  | .ex (.and (.eq c d) (.not (.eq a b))) => r24ExNotEqAndEqSplit a b c d
  | .not (.ex (.not (.ex (.eq a b)))) => r24NotExNotExElimX a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => r24ExExEqAndEq a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound24_sound (φ : Formula 0) : (verdictRound24 φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) => exact r24NotExEx_sound a b
  | .ex (.and (.not (.eq a b)) (.eq c d)) => exact r24ExNotEqAndEqSplit_sound a b c d
  | .ex (.and (.eq c d) (.not (.eq a b))) =>
    have h := r24ExNotEqAndEqSplit_sound a b c d
    simp only [verdictRound24]
    cases hv : r24ExNotEqAndEqSplit a b c d with
    | unsat => rw [hv] at h; intro x ⟨y, h1, h2⟩; exact h x ⟨y, h2, h1⟩
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r24ExNotEqAndEqSplit at hv; dsimp only at hv; split at hv <;> cases hv
  | .not (.ex (.not (.ex (.eq a b)))) => exact r24NotExNotExElimX_sound a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => exact r24ExExEqAndEq_sound a1 b1 a2 b2
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.and (.eq _ _) (.not (.not _))) | .ex (.and (.eq _ _) (.not (.and _ _))) | .ex (.and (.eq _ _) (.not (.ex _)))
  | .ex (.and (.not (.eq _ _)) (.not _)) | .ex (.and (.not (.eq _ _)) (.and _ _)) | .ex (.and (.not (.eq _ _)) (.ex _))
  | .ex (.and (.not (.not _)) _) | .ex (.and (.not (.and _ _)) _) | .ex (.and (.not (.ex _)) _)
  | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

/-! ## Round 25: Post-`simplifyF2` Prenexing + `var 1` Elim, Quadratic-Root Witness Search (`∃EQ` & `∃∃EQ`), Prenexed `¬∃EQ`/`∃EQ`/`∃∃(EQ∧EQ)` -/

private def liftTermAtR3 (k : Nat) {d : Nat} : Term d → Term (d + 1)
  | .zero => .zero
  | .var i => if i.val < k then .var ⟨i.val, by omega⟩ else .var ⟨i.val + 1, by omega⟩
  | .succ t => .succ (liftTermAtR3 k t)
  | .add a b => .add (liftTermAtR3 k a) (liftTermAtR3 k b)
  | .mul a b => .mul (liftTermAtR3 k a) (liftTermAtR3 k b)

private theorem eval_liftTermAtR3 (k : Nat) {d : Nat} (t : Term d)
    (env1 : Fin (d + 2) → Nat) (env2 : Fin (d + 1) → Nat)
    (h1 : ∀ i : Fin (d + 1), i.val < k → env1 ⟨i.val, by omega⟩ = env2 i)
    (h2 : ∀ i : Fin (d + 1), ¬ (i.val < k) → env1 ⟨i.val + 1, by omega⟩ = env2 i) :
    (liftTermAtR3 k t).eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [liftTermAtR3]; split
    · rename_i hlt; exact h1 i hlt
    · rename_i hge; exact h2 i hge
  | succ t ih => simp [liftTermAtR3, Term.eval, ih]
  | add a b iha ihb => simp [liftTermAtR3, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [liftTermAtR3, Term.eval, iha, ihb]

private def liftFormAtR3 (k : Nat) {d : Nat} : Formula d → Formula (d + 1)
  | .eq a b => .eq (liftTermAtR3 k a) (liftTermAtR3 k b)
  | .not f => .not (liftFormAtR3 k f)
  | .and f g => .and (liftFormAtR3 k f) (liftFormAtR3 k g)
  | .ex f => .ex (liftFormAtR3 (k + 1) f)

private theorem eval_liftFormAtR3 (k : Nat) {d : Nat} (φ : Formula d)
    (env1 : Fin (d + 2) → Nat) (env2 : Fin (d + 1) → Nat)
    (h1 : ∀ i : Fin (d + 1), i.val < k → env1 ⟨i.val, by omega⟩ = env2 i)
    (h2 : ∀ i : Fin (d + 1), ¬ (i.val < k) → env1 ⟨i.val + 1, by omega⟩ = env2 i) :
    (liftFormAtR3 k φ).eval env1 ↔ φ.eval env2 := by
  induction φ generalizing k with
  | eq a b => simp only [liftFormAtR3, Formula.eval, eval_liftTermAtR3 k a env1 env2 h1 h2, eval_liftTermAtR3 k b env1 env2 h1 h2]
  | not f ih => simp only [liftFormAtR3, Formula.eval]; exact not_congr (ih k env1 env2 h1 h2)
  | and f g ihf ihg => simp only [liftFormAtR3, Formula.eval]; exact and_congr (ihf k env1 env2 h1 h2) (ihg k env1 env2 h1 h2)
  | ex f ih =>
    simp only [liftFormAtR3, Formula.eval]
    refine exists_congr fun w => ih (k + 1) (extendEnv w env1) (extendEnv w env2) ?_ ?_
    · intro ⟨iv, hi⟩ hlt; dsimp only at hlt; cases iv with | zero => rfl | succ iv' => exact h1 ⟨iv', by omega⟩ (by dsimp only; omega)
    · intro ⟨iv, hi⟩ hge; dsimp only at hge; cases iv with | zero => omega | succ iv' => exact h2 ⟨iv', by omega⟩ (by dsimp only; omega)

private theorem eval_liftFormAt0R3 {d : Nat} (φ : Formula d) (y : Nat) (env : Fin (d + 1) → Nat) :
    (liftFormAtR3 0 φ).eval (extendEnv y env) ↔ φ.eval env :=
  eval_liftFormAtR3 0 φ (extendEnv y env) env (fun _ h => by omega) (fun _ _ => rfl)

private def lowerVar1TermR3 {d : Nat} : Term (d + 2) → Option (Term (d + 1))
  | .zero => some .zero
  | .var ⟨0, _⟩ => some (.var ⟨0, by omega⟩)
  | .var ⟨1, _⟩ => none
  | .var ⟨i + 2, hi⟩ => some (.var ⟨i + 1, by omega⟩)
  | .succ t => (lowerVar1TermR3 t).map .succ
  | .add a b => match lowerVar1TermR3 a, lowerVar1TermR3 b with | some a', some b' => some (.add a' b') | _, _ => none
  | .mul a b => match lowerVar1TermR3 a, lowerVar1TermR3 b with | some a', some b' => some (.mul a' b') | _, _ => none

private theorem eval_lowerVar1TermR3 {d : Nat} (t : Term (d + 2)) (t' : Term (d + 1))
    (h : lowerVar1TermR3 t = some t') (y2 y1 : Nat) (env : Fin (d + 1) → Nat) :
    t'.eval (extendEnv y2 env) = t.eval (extendEnv y2 (extendEnv y1 env)) := by
  induction t generalizing t' with
  | zero => cases h; rfl
  | var i => rcases i with ⟨iv, hi⟩; match iv with | 0 => cases h; rfl | 1 => cases h | _ + 2 => cases h; rfl
  | succ a ih => simp only [lowerVar1TermR3, Option.map_eq_some_iff] at h; obtain ⟨a', ha', rfl⟩ := h; simp [Term.eval, ih a' ha']
  | add a b iha ihb =>
    simp only [lowerVar1TermR3] at h
    cases ha' : lowerVar1TermR3 a with
    | none => rw [ha'] at h; cases h
    | some a' => cases hb' : lowerVar1TermR3 b with
      | none => rw [ha', hb'] at h; cases h
      | some b' => rw [ha', hb'] at h; cases h; simp [Term.eval, iha a' ha', ihb b' hb']
  | mul a b iha ihb =>
    simp only [lowerVar1TermR3] at h
    cases ha' : lowerVar1TermR3 a with
    | none => rw [ha'] at h; cases h
    | some a' => cases hb' : lowerVar1TermR3 b with
      | none => rw [ha', hb'] at h; cases h
      | some b' => rw [ha', hb'] at h; cases h; simp [Term.eval, iha a' ha', ihb b' hb']

private def substVarAtTermR3 (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) : Term (d + 2) → Term (d + 1)
  | .zero => .zero
  | .var ⟨i, hi⟩ => if h1 : i < k then .var ⟨i, by omega⟩ else if h2 : i = k then t else .var ⟨i - 1, by omega⟩
  | .succ a => .succ (substVarAtTermR3 k hk t a)
  | .add a b => .add (substVarAtTermR3 k hk t a) (substVarAtTermR3 k hk t b)
  | .mul a b => .mul (substVarAtTermR3 k hk t a) (substVarAtTermR3 k hk t b)

private theorem eval_substVarAtTermR3 (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) (a : Term (d + 2))
    (env1 : Fin (d + 3) → Nat) (env2 : Fin (d + 2) → Nat)
    (hlt : ∀ i : Fin (d + 3), (h : i.val < k) → env1 i = env2 ⟨i.val, by omega⟩)
    (heq : env1 ⟨k, by omega⟩ = t.eval env2)
    (hgt : ∀ i : Fin (d + 3), (h : k < i.val) → env1 i = env2 ⟨i.val - 1, by have := i.isLt; omega⟩) :
    (substVarAtTermR3 k hk t a).eval env2 = a.eval env1 := by
  induction a with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩; simp only [substVarAtTermR3]; split
    · rename_i h1; exact (hlt ⟨iv, hi⟩ h1).symm
    · rename_i h1; split
      · rename_i h2; subst h2; exact heq.symm
      · rename_i h2; exact (hgt ⟨iv, hi⟩ (by dsimp only; omega)).symm
  | succ a ih => simp [substVarAtTermR3, Term.eval, ih]
  | add a b iha ihb => simp [substVarAtTermR3, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substVarAtTermR3, Term.eval, iha, ihb]

private def substVarAtFormR3 (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) : Formula (d + 2) → Formula (d + 1)
  | .eq a b => .eq (substVarAtTermR3 k hk t a) (substVarAtTermR3 k hk t b)
  | .not f => .not (substVarAtFormR3 k hk t f)
  | .and f g => .and (substVarAtFormR3 k hk t f) (substVarAtFormR3 k hk t g)
  | .ex f => .ex (substVarAtFormR3 (k + 1) (by omega) (liftTermAtR3 0 t) f)

private theorem eval_substVarAtFormR3 (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) (φ : Formula (d + 2))
    (env1 : Fin (d + 3) → Nat) (env2 : Fin (d + 2) → Nat)
    (hlt : ∀ i : Fin (d + 3), (h : i.val < k) → env1 i = env2 ⟨i.val, by omega⟩)
    (heq : env1 ⟨k, by omega⟩ = t.eval env2)
    (hgt : ∀ i : Fin (d + 3), (h : k < i.val) → env1 i = env2 ⟨i.val - 1, by have := i.isLt; omega⟩) :
    (substVarAtFormR3 k hk t φ).eval env2 ↔ φ.eval env1 := by
  match φ with
  | .eq a b => simp only [substVarAtFormR3, Formula.eval, eval_substVarAtTermR3 k hk t a env1 env2 hlt heq hgt, eval_substVarAtTermR3 k hk t b env1 env2 hlt heq hgt]
  | .not f => simp only [substVarAtFormR3, Formula.eval]; exact not_congr (eval_substVarAtFormR3 k hk t f env1 env2 hlt heq hgt)
  | .and f g => simp only [substVarAtFormR3, Formula.eval]; exact and_congr (eval_substVarAtFormR3 k hk t f env1 env2 hlt heq hgt) (eval_substVarAtFormR3 k hk t g env1 env2 hlt heq hgt)
  | .ex f =>
    simp only [substVarAtFormR3, Formula.eval]
    refine exists_congr fun w => eval_substVarAtFormR3 (k + 1) (by omega) (liftTermAtR3 0 t) f (extendEnv w env1) (extendEnv w env2) ?_ ?_ ?_
    · intro ⟨iv, hi⟩ h1; dsimp only at h1; cases iv with | zero => rfl | succ iv' => exact hlt ⟨iv', by omega⟩ (by dsimp only; omega)
    · have hl : (liftTermAtR3 0 t).eval (extendEnv w env2) = t.eval env2 :=
        eval_liftTermAtR3 0 t (extendEnv w env2) env2 (fun _ h0 => by omega) (fun _ _ => rfl)
      rw [hl]; exact heq
    · intro ⟨iv, hi⟩ h1; dsimp only at h1; cases iv with
      | zero => omega
      | succ iv' =>
        have hgt' := hgt ⟨iv', by omega⟩ (by dsimp only; omega)
        have hidx : iv' + 1 - 1 = (iv' - 1) + 1 := by omega
        change env1 ⟨iv', by omega⟩ = extendEnv w env2 ⟨iv' + 1 - 1, by omega⟩
        rw [hgt']; have : (⟨iv' + 1 - 1, by omega⟩ : Fin (d + 3)) = ⟨(iv' - 1) + 1, by omega⟩ := Fin.ext hidx; rw [this]; rfl

private def matchVar1EqR3 {d : Nat} : Formula (d + 2) → Option (Term (d + 1))
  | .eq (.var ⟨1, _⟩) b => lowerVar1TermR3 b
  | .eq b (.var ⟨1, _⟩) => lowerVar1TermR3 b
  | _ => none

private theorem matchVar1EqR3_sound {d : Nat} (f : Formula (d + 2)) (b' : Term (d + 1))
    (h : matchVar1EqR3 f = some b') (y2 y1 : Nat) (env : Fin (d + 1) → Nat) :
    f.eval (extendEnv y2 (extendEnv y1 env)) ↔ y1 = b'.eval (extendEnv y2 env) := by
  cases f with
  | not _ | and _ _ | ex _ => cases h
  | eq a b =>
    cases a with
    | var i => rcases i with ⟨iv, hi⟩; match iv with
      | 1 => simp only [matchVar1EqR3] at h; simp only [Formula.eval, Term.eval, extendEnv]; rw [eval_lowerVar1TermR3 b b' h y2 y1 env]
      | 0 | _ + 2 => cases b with
        | var j => rcases j with ⟨jv, hj⟩; match jv with
          | 1 => simp only [matchVar1EqR3] at h; simp only [Formula.eval, Term.eval, extendEnv]; rw [eval_lowerVar1TermR3 _ b' h y2 y1 env, eq_comm]; rfl
          | 0 | _ + 2 => cases h
        | _ => cases h
    | _ => cases b with
      | var j => rcases j with ⟨jv, hj⟩; match jv with
        | 1 => simp only [matchVar1EqR3] at h; simp only [Formula.eval, Term.eval, extendEnv]; rw [eval_lowerVar1TermR3 _ b' h y2 y1 env, eq_comm]; rfl
        | 0 | _ + 2 => cases h
      | _ => cases h

private def elimVar1AndR3 {d : Nat} (f g : Formula (d + 2)) : Option (Formula (d + 1)) :=
  match matchVar1EqR3 f with
  | some b' => some (substVarAtFormR3 1 (by omega) b' g)
  | none => match matchVar1EqR3 g with
    | some b' => some (substVarAtFormR3 1 (by omega) b' f)
    | none => none

private theorem elimVar1AndR3_sound {d : Nat} (f g : Formula (d + 2)) (res : Formula (d + 1))
    (h : elimVar1AndR3 f g = some res) (env : Fin (d + 1) → Nat) :
    (Formula.ex res).eval env ↔ (Formula.ex (.ex (.and f g))).eval env := by
  have hsub1 : ∀ (b' : Term (d + 1)) (body : Formula (d + 2)) (y2 : Nat),
      (substVarAtFormR3 1 (by omega) b' body).eval (extendEnv y2 env) ↔
      body.eval (extendEnv y2 (extendEnv (b'.eval (extendEnv y2 env)) env)) := fun b' body y2 =>
    eval_substVarAtFormR3 1 (by omega) b' body (extendEnv y2 (extendEnv (b'.eval (extendEnv y2 env)) env)) (extendEnv y2 env)
      (fun ⟨iv, hi⟩ hlt => by dsimp only at hlt; cases iv with | zero => rfl | succ _ => omega)
      rfl (fun ⟨iv, hi⟩ hgt => by dsimp only at hgt; match iv with | 0 | 1 => omega | _ + 2 => rfl)
  unfold elimVar1AndR3 at h
  cases hf : matchVar1EqR3 f with
  | some b' =>
    rw [hf] at h; cases h; simp only [Formula.eval]; constructor
    · rintro ⟨y2, hs⟩; set y1 := b'.eval (extendEnv y2 env)
      exact ⟨y1, y2, (matchVar1EqR3_sound f b' hf y2 y1 env).mpr rfl, (hsub1 b' g y2).mp hs⟩
    · rintro ⟨y1, y2, hf', hg'⟩; have hy1 := (matchVar1EqR3_sound f b' hf y2 y1 env).mp hf'
      exact ⟨y2, (hsub1 b' g y2).mpr (by rw [← hy1]; exact hg')⟩
  | none =>
    rw [hf] at h; cases hg : matchVar1EqR3 g with
    | none => rw [hg] at h; cases h
    | some b' =>
      rw [hg] at h; cases h; simp only [Formula.eval]; constructor
      · rintro ⟨y2, hs⟩; set y1 := b'.eval (extendEnv y2 env)
        exact ⟨y1, y2, (hsub1 b' f y2).mp hs, (matchVar1EqR3_sound g b' hg y2 y1 env).mpr rfl⟩
      · rintro ⟨y1, y2, hf', hg'⟩; have hy1 := (matchVar1EqR3_sound g b' hg y2 y1 env).mp hg'
        exact ⟨y2, (hsub1 b' f y2).mpr (by rw [← hy1]; exact hf')⟩

/-- Pure prenexing + `var 1` elimination (run AFTER `simplifyF2` so `simplifyF` cannot undo it!). -/
private def prenexAndR3 : Nat → {d : Nat} → Formula d → Formula d
  | 0, _, φ => φ
  | _ + 1, _, .eq a b => .eq a b
  | fuel + 1, _, .not f => .not (prenexAndR3 fuel f)
  | fuel + 1, _, .and f g =>
    match prenexAndR3 fuel f, prenexAndR3 fuel g with
    | .ex f', g' => .ex (prenexAndR3 fuel (.and f' (liftFormAtR3 0 g')))
    | f', .ex g' => .ex (prenexAndR3 fuel (.and (liftFormAtR3 0 f') g'))
    | f', g' => .and f' g'
  | fuel + 1, _, .ex f =>
    match prenexAndR3 fuel f with
    | .ex (.and g h) =>
      match elimVar1AndR3 g h with
      | some res => .ex (prenexAndR3 fuel res)
      | none => .ex (.ex (.and g h))
    | f' => .ex f'

private theorem eval_prenexAndR3 (fuel : Nat) {d : Nat} (φ : Formula d) (env : Fin (d + 1) → Nat) :
    (prenexAndR3 fuel φ).eval env ↔ φ.eval env := by
  induction fuel generalizing d φ with
  | zero => rfl
  | succ fuel ih =>
    match φ with
    | .eq a b => rfl
    | .not f => exact not_congr (ih f env)
    | .and f g =>
      simp only [prenexAndR3]
      have ihf := ih f env; have ihg := ih g env
      cases hf : prenexAndR3 fuel f <;> cases hg : prenexAndR3 fuel g <;>
        rw [hf] at ihf <;> rw [hg] at ihg <;> simp only [Formula.eval] at ihf ihg ⊢
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ((eval_liftFormAt0R3 _ y env).mp h1), ihg.mp ⟨y, h2⟩⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihg.mpr h2
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨(eval_liftFormAt0R3 _ y env).mpr (ihf.mpr h1), hy⟩⟩
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ((eval_liftFormAt0R3 _ y env).mp h1), ihg.mp ⟨y, h2⟩⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihg.mpr h2
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨(eval_liftFormAt0R3 _ y env).mpr (ihf.mpr h1), hy⟩⟩
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ((eval_liftFormAt0R3 _ y env).mp h1), ihg.mp ⟨y, h2⟩⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihg.mpr h2
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨(eval_liftFormAt0R3 _ y env).mpr (ihf.mpr h1), hy⟩⟩
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0R3 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨hy, (eval_liftFormAt0R3 _ y env).mpr (ihg.mpr h2)⟩⟩
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0R3 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨hy, (eval_liftFormAt0R3 _ y env).mpr (ihg.mpr h2)⟩⟩
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0R3 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨hy, (eval_liftFormAt0R3 _ y env).mpr (ihg.mpr h2)⟩⟩
      · constructor
        · rintro ⟨y, hy⟩; have ⟨h1, h2⟩ := (ih _ (extendEnv y env)).mp hy
          exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0R3 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, (ih _ (extendEnv y env)).mpr ⟨hy, (eval_liftFormAt0R3 _ y env).mpr (ihg.mpr h2)⟩⟩
    | .ex f =>
      simp only [prenexAndR3]
      have ihf : ∀ y, (prenexAndR3 fuel f).eval (extendEnv y env) ↔ f.eval (extendEnv y env) :=
        fun y => ih f (extendEnv y env)
      cases hf : prenexAndR3 fuel f with
      | eq _ _ | not _ | and _ _ =>
        exact exists_congr fun y => by have := ihf y; rw [hf] at this; exact this
      | ex inner =>
        cases inner with
        | eq _ _ | not _ | ex _ =>
          exact exists_congr fun y => by have := ihf y; rw [hf] at this; exact this
        | and g h =>
          dsimp only
          cases he : elimVar1AndR3 g h with
          | none =>
            exact exists_congr fun y => by have := ihf y; rw [hf] at this; exact this
          | some res =>
            have h1 : (Formula.ex (prenexAndR3 fuel res)).eval env ↔ (Formula.ex res).eval env :=
              exists_congr (fun y => ih res (extendEnv y env))
            have h2 := elimVar1AndR3_sound g h res he env
            have h3 : (Formula.ex (.ex (.and g h))).eval env ↔ (Formula.ex f).eval env :=
              exists_congr fun y => by have := ihf y; rw [hf] at this; exact this
            exact h1.trans (h2.trans h3)

/-- Given `f0, f1, f2 : Int` for a quadratic `f(t) = a*t^2 + b*t + c`, return candidate Nat roots `≤ bound`. -/
private def quadCandRoots (f0 f1 f2 : Int) (bound : Nat) : List Nat :=
  let a2 := f2 - 2 * f1 + f0
  if a2 % 2 != 0 then []
  else
    let a := a2 / 2
    let b := f1 - f0 - a
    if a == 0 then
      if b != 0 && (-f0) % b == 0 then
        let r := (-f0) / b
        if 0 ≤ r && r ≤ (bound : Int) then [r.toNat] else []
      else []
    else
      let disc := b * b - 4 * a * f0
      if disc < 0 then []
      else
        let rD : Int := (Nat.sqrt disc.toNat : Int)
        if rD * rD != disc then []
        else
          let check := fun (num : Int) =>
            if num % (2 * a) == 0 then
              let r := num / (2 * a)
              if 0 ≤ r && r ≤ (bound : Int) then [r.toNat] else []
            else []
          check (-b + rD) ++ check (-b - rD)

/-- `∃y1. a = b`:
    1. `bivQuadUpperBoundU` in `x` (catches newly simplified `∃(∃EQ∧EQ)`!),
    2. Quadratic-in-`x` witness search for `y1 ∈ 0..80` (`x ≤ 2978`),
    3. Quadratic-in-`y1` witness search for `x ∈ 0..80` (`y1 ≤ 2978`). -/
private def r25ExEq (a b : Term 1) : Verdict :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  match bivQuadUpperBoundU diff with
  | some 0 => .unsat
  | some u0 => .allLe u0
  | none =>
    let findX := fun (y1 : Nat) =>
      let f := fun (x : Nat) => (a.eval (extendEnv y1 (fun _ => x)) : Int) - (b.eval (extendEnv y1 (fun _ => x)) : Int)
      (quadCandRoots (f 0) (f 1) (f 2) 2978).find? (fun x =>
        a.eval (extendEnv y1 (fun _ => x)) == b.eval (extendEnv y1 (fun _ => x)))
    match (List.range 81).findSome? findX with
    | some x => .witness x
    | none =>
      match findNatOpt 81 (fun x =>
        let f := fun (y1 : Nat) => (a.eval (extendEnv y1 (fun _ => x)) : Int) - (b.eval (extendEnv y1 (fun _ => x)) : Int)
        (quadCandRoots (f 0) (f 1) (f 2) 2978).any (fun y1 =>
          a.eval (extendEnv y1 (fun _ => x)) == b.eval (extendEnv y1 (fun _ => x)))) with
      | some x => .witness x
      | none => .unknown

private theorem r25ExEq_sound (a b : Term 1) :
    (r25ExEq a b).Holds (.ex (.eq a b)) := by
  unfold r25ExEq
  dsimp only
  cases hq : bivQuadUpperBoundU (BivPoly.sub a.toBivPoly b.toBivPoly) with
  | some u0 =>
    cases u0 with
    | zero =>
      intro x ⟨y, heq⟩
      have hz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) = 0 := by
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
      exact bivQuadUpperBoundU_sound _ 0 hq x y (Nat.zero_le x) hz
    | succ u0' =>
      intro x ⟨y, heq⟩; by_contra hgt
      have hz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) = 0 := by
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
      exact bivQuadUpperBoundU_sound _ (u0' + 1) hq x y (by omega) hz
  | none =>
    cases hf1 : (List.range 81).findSome? _ with
    | some x =>
      rw [List.findSome?_eq_some_iff] at hf1
      obtain ⟨l1, y1, l2, _, hfx, _⟩ := hf1
      have hpred := List.find?_some hfx
      simp only [beq_iff_eq] at hpred
      exact ⟨y1, hpred⟩
    | none =>
      cases hf2 : findNatOpt 81 _ with
      | none => trivial
      | some x =>
        have hx := findNatOpt_sound _ _ hf2
        simp only [List.any_eq_true, beq_iff_eq] at hx
        obtain ⟨y1, _, heq⟩ := hx
        exact ⟨y1, heq⟩

/-- `¬∃y1. a = b`: fixed `x ∈ 0..12` `polyNoNatRoot || polyModUnsat` → `.witness x` (for newly prenexed `¬∃(∃EQ∧EQ)`). -/
private def r25NotEx (a b : Term 1) : Verdict :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  match findNatOpt 13 (fun x =>
    let p := bivEvalX (x : Int) diff
    polyNoNatRoot p || polyModUnsat p) with
  | some x => .witness x
  | none => .unknown

private theorem r25NotEx_sound (a b : Term 1) :
    (r25NotEx a b).Holds (.not (.ex (.eq a b))) := by
  unfold r25NotEx; dsimp only
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y, heq⟩
    have hz : Poly.eval (bivEvalX (x : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)) (y : Int) = 0 := by
      rw [eval_bivEvalX, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp hx with hnr | hmod
    · exact polyNoNatRoot_sound _ hnr y hz
    · exact polyModUnsat_sound _ hmod y hz
  · trivial

/-- Small witness search `(x, y1, y2) ∈ (0..25)×(0..6)×(0..6)` for newly prenexed `∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`. -/
private def r25ExExAndWitness (a1 b1 a2 b2 : Term 2) : Verdict :=
  match findNatOpt 26 (fun x =>
    (findNatOpt 7 (fun y1 =>
      (findNatOpt 7 (fun y2 =>
        let env := extendEnv y2 (extendEnv y1 (fun _ => x))
        a1.eval env == b1.eval env && a2.eval env == b2.eval env)).isSome)).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r25ExExAndWitness_sound (a1 b1 a2 b2 : Term 2) :
    (r25ExExAndWitness a1 b1 a2 b2).Holds (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) := by
  unfold r25ExExAndWitness; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf; simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y1, hy1⟩ := hx
    have h1 := findNatOpt_sound _ _ hy1; simp only [Option.isSome_iff_exists] at h1
    obtain ⟨y2, hy2⟩ := h1
    have h2 := findNatOpt_sound _ _ hy2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨y1, y2, h2⟩
  · trivial

/-- Quadratic-in-`y2` witness search for `∃y1 ∃y2. a = b` over `(x, y1) ∈ (0..12)×(0..12)`. -/
private def r25ExExQuadWitness (a b : Term 2) : Verdict :=
  match findNatOpt 13 (fun x =>
    (findNatOpt 13 (fun y1 =>
      let f := fun (y2 : Nat) =>
        let env := extendEnv y2 (extendEnv y1 (fun _ => x))
        (a.eval env : Int) - (b.eval env : Int)
      (quadCandRoots (f 0) (f 1) (f 2) 2978).any (fun y2 =>
        let env := extendEnv y2 (extendEnv y1 (fun _ => x))
        a.eval env == b.eval env))).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r25ExExQuadWitness_sound (a b : Term 2) :
    (r25ExExQuadWitness a b).Holds (.ex (.ex (.eq a b))) := by
  unfold r25ExExQuadWitness; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf; simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y1, hy1⟩ := hx
    have h1 := findNatOpt_sound _ _ hy1; simp only [List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨y2, _, heq⟩ := h1
    exact ⟨y1, y2, heq⟩
  · trivial

private def verdictRound25 : Formula 0 → Verdict
  | .ex (.eq a b) => r25ExEq a b
  | .not (.ex (.eq a b)) => r25NotEx a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => r25ExExAndWitness a1 b1 a2 b2
  | .ex (.ex (.eq a b)) => r25ExExQuadWitness a b
  | _ => .unknown

private theorem verdictRound25_sound (φ : Formula 0) : (verdictRound25 φ).Holds φ := by
  match φ with
  | .ex (.eq a b) => exact r25ExEq_sound a b
  | .not (.ex (.eq a b)) => exact r25NotEx_sound a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => exact r25ExExAndWitness_sound a1 b1 a2 b2
  | .ex (.ex (.eq a b)) => exact r25ExExQuadWitness_sound a b
  | .eq _ _ | .and _ _
  | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _)) =>
    trivial

/-! ## Round 26: `∃¬∃∃EQ` Sign-Split Ext, `∃¬∃¬∃EQ` `x≤y1`/`y1<x` Split, `∃¬∃∃(¬EQ∧EQ)`, `¬∃(¬EQ∧¬∃EQ)`, `¬∃¬∃(¬EQ∧EQ)`, `∃∃(¬EQ∧EQ)` Split -/

/-- Extended sign-split pairs `(v1, S(S v1))`, `(v2, S(S v2))`, etc. for `∃y1 ¬∃y2 ∃y3. a = b`. -/
private def r26ExNotExExSignSplit (a b : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let pairs : List (Term 2 × Term 2) :=
    [ (v1, .succ (.succ v1)), (v2, .succ (.succ v2)),
      (.succ v1, .succ (.succ (.succ v1))), (.succ v2, .succ (.succ (.succ v2))) ]
  if pairs.any (fun (cA, cB) =>
       triSignSplitPair
         (triSub (termToTriPoly (substTermAt 1 (by decide) cA a)) (termToTriPoly (substTermAt 1 (by decide) cA b)))
         (triSub (termToTriPoly (substTermAt 1 (by decide) cB a)) (termToTriPoly (substTermAt 1 (by decide) cB b)))) ||
     pairs.any (fun (cA, cB) =>
       triSignSplitPair
         (triSub (termToTriPoly (subst0T cA a)) (termToTriPoly (subst0T cA b)))
         (triSub (termToTriPoly (subst0T cB a)) (termToTriPoly (subst0T cB b))))
  then .unsat else .unknown

private theorem r26ExNotExExSignSplit_sound (a b : Term 3) :
    (r26ExNotExExSignSplit a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  unfold r26ExNotExExSignSplit; dsimp only; split
  · rename_i h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    intro x ⟨y1, hno⟩
    rcases h with ⟨⟨cA, cB⟩, _, hp⟩ | ⟨⟨cA, cB⟩, _, hp⟩
    · rcases triSignSplitPair_sound _ _ hp x y1 with ⟨y3, hy3⟩ | ⟨y3, hy3⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
        set y2 := cA.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
        have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
            extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
          funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
        rw [hinv] at hy3; exact hno ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
        set y2 := cB.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
        have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
            extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
          funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
        rw [hinv] at hy3; exact hno ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
    · rcases triSignSplitPair_sound _ _ hp x y1 with ⟨y2, hy2⟩ | ⟨y2, hy2⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
        exact hno ⟨y2, cA.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))), Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
        exact hno ⟨y2, cB.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))), Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

/-- Map `Term 2` by replacing `var 1` (`y1`) and `var 2` (`x`) with given `Term 2` expressions (leaving `var 0` alone). -/
private def mapXY1Term2 (tx ty1 : Term 2) : Term 2 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨0, by decide⟩
  | .var ⟨1, _⟩ => ty1
  | .var ⟨2, _⟩ => tx
  | .succ t => .succ (mapXY1Term2 tx ty1 t)
  | .add a b => .add (mapXY1Term2 tx ty1 a) (mapXY1Term2 tx ty1 b)
  | .mul a b => .mul (mapXY1Term2 tx ty1 a) (mapXY1Term2 tx ty1 b)

private theorem eval_mapXY1Term2 (tx ty1 t : Term 2) (env : Fin 3 → Nat) :
    (mapXY1Term2 tx ty1 t).eval env =
    t.eval (extendEnv (env 0) (extendEnv (ty1.eval env) (fun _ => tx.eval env))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 => rfl
  | succ t ih => simp [mapXY1Term2, Term.eval, ih]
  | add a b iha ihb => simp [mapXY1Term2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [mapXY1Term2, Term.eval, iha, ihb]

/-- `∃y1 ¬∃y2 ¬∃y3. a = b` (`∃y1 ∀y2 ∃y3. a = b`): case-split `y1 = x + d` vs `x = y1 + d + 1`
    (or `x = y1 + d` vs `y1 = x + d + 1`) and choose a `y2` witness per branch → `.unsat`. -/
private def r26ExNotExNotExCmpSplit (a b : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩ -- d or y1
  let v2 : Term 2 := .var ⟨2, by decide⟩ -- x
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ v1, .succ v2, .succ (.add v1 v2), .succ (.succ (.add v1 v2)) ]
  let checkBranch := fun (tx ty1 : Term 2) =>
    cands.any (fun c =>
      termNoVarsBelowR3 1 c &&
      let a' := mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c a)
      let b' := mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c b)
      triNoZeroZSplit (triSub (termToTriPoly a') (termToTriPoly b')))
  if (checkBranch v2 (.add v2 v1) && checkBranch (.succ (.add v1 v2)) v1) ||
     (checkBranch (.add v1 v2) v1 && checkBranch v2 (.succ (.add v2 v1)))
  then .unsat else .unknown

private theorem r26ExNotExNotExCmpSplit_sound (a b : Term 3) :
    (r26ExNotExNotExCmpSplit a b).Holds (.ex (.not (.ex (.not (.ex (.eq a b)))))) := by
  have branch_sound : ∀ (tx ty1 : Term 2) (hnoX : termNoVarsBelowR3 1 tx = true) (hnoY : termNoVarsBelowR3 1 ty1 = true)
      (c : Term 2) (hnoC : termNoVarsBelowR3 1 c = true)
      (hnz : triNoZeroZSplit (triSub (termToTriPoly (mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c a)))
                                     (termToTriPoly (mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c b)))) = true)
      (u v : Nat),
      ¬ (∀ y2, ∃ y3,
        a.eval (extendEnv y3 (extendEnv y2 (extendEnv (ty1.eval (extendEnv 0 (extendEnv v (fun _ => u))))
          (fun _ => tx.eval (extendEnv 0 (extendEnv v (fun _ => u))))))) =
        b.eval (extendEnv y3 (extendEnv y2 (extendEnv (ty1.eval (extendEnv 0 (extendEnv v (fun _ => u))))
          (fun _ => tx.eval (extendEnv 0 (extendEnv v (fun _ => u)))))))) := by
    intro tx ty1 hnoX hnoY c hnoC hnz u v hall
    set xv := tx.eval (extendEnv 0 (extendEnv v (fun _ : Fin 1 => u)))
    set y1v := ty1.eval (extendEnv 0 (extendEnv v (fun _ : Fin 1 => u)))
    set y2v := c.eval (extendEnv 0 (extendEnv y1v (fun _ : Fin 1 => xv)))
    obtain ⟨y3, heq⟩ := hall y2v
    have hne := triNoZeroZSplit_sound _ hnz u v y3
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_mapXY1Term2, eval_mapXY1Term2] at hne
    have htx : tx.eval (extendEnv y3 (extendEnv v (fun _ : Fin 1 => u))) = xv :=
      termNoVarsBelowR3_indep 1 tx hnoX _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
    have hty : ty1.eval (extendEnv y3 (extendEnv v (fun _ : Fin 1 => u))) = y1v :=
      termNoVarsBelowR3_indep 1 ty1 hnoY _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
    have he0 : extendEnv y3 (extendEnv v (fun _ : Fin 1 => u)) 0 = y3 := rfl
    rw [he0, htx, hty, eval_substTermAt, eval_substTermAt] at hne
    have hc : c.eval (extendEnv y3 (extendEnv y1v (fun _ : Fin 1 => xv))) = y2v :=
      termNoVarsBelowR3_indep 1 c hnoC _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
    rw [hc] at hne
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2v (extendEnv y3 (extendEnv y1v (fun _ : Fin 1 => xv))) =
        extendEnv y3 (extendEnv y2v (extendEnv y1v (fun _ : Fin 1 => xv))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv, heq] at hne
    exact hne (Int.sub_self _)
  unfold r26ExNotExNotExCmpSplit; dsimp only; split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
    intro x ⟨y1, hno⟩
    have hall : ∀ y2, ∃ y3,
        a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
        b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      intro y2; by_contra hno3; exact hno ⟨y2, hno3⟩
    rcases h with ⟨⟨c1, _, hno1, hnz1⟩, ⟨c2, _, hno2, hnz2⟩⟩ | ⟨⟨c1, _, hno1, hnz1⟩, ⟨c2, _, hno2, hnz2⟩⟩
    · by_cases hle : x ≤ y1
      · have h := branch_sound (.var ⟨2, by decide⟩) (.add (.var ⟨2, by decide⟩) (.var ⟨1, by decide⟩))
          rfl rfl c1 hno1 hnz1 x (y1 - x)
        apply h; intro y2
        have hxy : x + (y1 - x) = y1 := by omega
        simpa [Term.eval, extendEnv, hxy] using hall y2
      · have h := branch_sound (.succ (.add (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩))) (.var ⟨1, by decide⟩)
          rfl rfl c2 hno2 hnz2 (x - y1 - 1) y1
        apply h; intro y2
        have hxy : y1 + (x - y1 - 1) + 1 = x := by omega
        simpa [Term.eval, extendEnv, hxy] using hall y2
    · by_cases hle : y1 ≤ x
      · have h := branch_sound (.add (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)) (.var ⟨1, by decide⟩)
          rfl rfl c1 hno1 hnz1 (x - y1) y1
        apply h; intro y2
        have hxy : y1 + (x - y1) = x := by omega
        simpa [Term.eval, extendEnv, hxy] using hall y2
      · have h := branch_sound (.var ⟨2, by decide⟩) (.succ (.add (.var ⟨2, by decide⟩) (.var ⟨1, by decide⟩)))
          rfl rfl c2 hno2 hnz2 x (y1 - x - 1)
        apply h; intro y2
        have hxy : x + (y1 - x - 1) + 1 = y1 := by omega
        simpa [Term.eval, extendEnv, hxy] using hall y2
  · trivial

/-- `∃y1 ¬∃y2 ∃y3. (¬(a1 = b1) ∧ a2 = b2)`: choose `y2 = c(x, y1)` making `a1 ≠ b1` (`bivUnsatAll`)
    AND `∃ y3, a2 = b2` (`triMonomLinSolExists`) → `.unsat`. -/
private def r26ExNotExExNotEqAndEq (a1 b1 a2 b2 : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ v1, .succ v2, .succ (.add v1 v2), .succ (.succ (.add v1 v2)) ]
  if cands.any (fun c =>
       termNoVarsBelowR3 1 c &&
       triNoZeroSign (triSub (termToTriPoly (substTermAt 1 (by decide) c a1))
                             (termToTriPoly (substTermAt 1 (by decide) c b1))) &&
       triMonomLinSolExists (triSub (termToTriPoly (substTermAt 1 (by decide) c a2))
                                    (termToTriPoly (substTermAt 1 (by decide) c b2))))
  then .unsat else .unknown

private theorem r26ExNotExExNotEqAndEq_sound (a1 b1 a2 b2 : Term 3) :
    (r26ExNotExExNotEqAndEq a1 b1 a2 b2).Holds (.ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))))) := by
  unfold r26ExNotExExNotEqAndEq; dsimp only; split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨c, _, ⟨hno, hne1⟩, hsol2⟩ := h
    intro x ⟨y1, hno2⟩
    obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hsol2 x y1
    set y2 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt, hinv] at hy3
    apply hno2
    refine ⟨y2, y3, ?_, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
    intro hab
    have hne := triNoZeroSign_sound _ hne1 x y1 y3
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt, hinv, hab] at hne
    exact hne (Int.sub_self _)
  · trivial

/-- `¬∃y1. (¬(a1 = b1) ∧ ¬∃y2. a2 = b2)`:
    1. Single `y1 = p(x)` with `a1 ≠ b1` (`polyNoNatRoot`) and `a2 = b2` `bivUnsatAll` → `.unsat`.
    2. Pair `y1 ∈ {cA, cB}` (`(0,1), (1,2), (2,3)`) where `a1 = b1` can't hold at both and both give `bivUnsatAll` on `a2 - b2` → `.unsat`. -/
private def r26NotExNotEqAndNotEx (a1 b1 : Term 1) (a2 b2 : Term 2) : Verdict :=
  let d1 := BivPoly.sub a1.toBivPoly b1.toBivPoly
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let ps : List Poly := [ [], [1], [2], [1, 1], [2, 1], [3, 1] ]
  let pairs : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (0, 2)]
  if ps.any (fun p =>
       polyNonNegNat p &&
       polyNoNatRoot (bivEvalYPoly p d1) &&
       bivUnsatAll (triEvalY1Poly p d2)) ||
     pairs.any (fun (cA, cB) =>
       polyNoNatRoot (Poly.sub (bivEvalY (cA : Int) d1) (bivEvalY (cB : Int) d1)) &&
       bivUnsatAll (triEvalY1Const (cA : Int) d2) &&
       bivUnsatAll (triEvalY1Const (cB : Int) d2))
  then .unsat else .unknown

private theorem r26NotExNotEqAndNotEx_sound (a1 b1 : Term 1) (a2 b2 : Term 2) :
    (r26NotExNotEqAndNotEx a1 b1 a2 b2).Holds (.not (.ex (.and (.not (.eq a1 b1)) (.not (.ex (.eq a2 b2)))))) := by
  unfold r26NotExNotEqAndNotEx; dsimp only; split
  · rename_i h
    intro x hsat
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · simp only [List.any_eq_true, Bool.and_eq_true] at h1
      obtain ⟨p, _, ⟨hnn, hnr1⟩, hu2⟩ := h1
      have hpnn := polyNonNegNat_sound p hnn x
      set y1 := (Poly.eval p (x : Int)).toNat
      have hto : (y1 : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
      apply hsat
      refine ⟨y1, ?_, ?_⟩
      · intro hab
        have hnz := polyNoNatRoot_sound _ hnr1 x
        rw [eval_bivEvalYPoly, BivPoly.eval_sub, ← hto, Term.eval_toBivPoly, Term.eval_toBivPoly, hab] at hnz
        exact hnz (Int.sub_self _)
      · intro ⟨y2, heq⟩
        have hnz := bivUnsatAll_sound _ hu2 x y2
        rw [eval_triEvalY1Poly, ← hto, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnz
        exact hnz (Int.sub_self _)
    · simp only [List.any_eq_true, Bool.and_eq_true] at h2
      obtain ⟨⟨cA, cB⟩, _, ⟨hdiff, huA⟩, huB⟩ := h2
      by_cases hA : a1.eval (extendEnv cA (fun _ => x)) = b1.eval (extendEnv cA (fun _ => x))
      · apply hsat
        refine ⟨cB, ?_, ?_⟩
        · intro hB
          have hnz := polyNoNatRoot_sound _ hdiff x
          rw [Poly.eval_sub, eval_bivEvalY, eval_bivEvalY, BivPoly.eval_sub, BivPoly.eval_sub,
              Term.eval_toBivPoly, Term.eval_toBivPoly, Term.eval_toBivPoly, Term.eval_toBivPoly, hA, hB] at hnz
          exact hnz (by ring)
        · intro ⟨y2, heq⟩
          have hnz := bivUnsatAll_sound _ huB x y2
          rw [eval_triEvalY1Const, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnz
          exact hnz (Int.sub_self _)
      · apply hsat
        refine ⟨cA, hA, fun ⟨y2, heq⟩ => ?_⟩
        have hnz := bivUnsatAll_sound _ huA x y2
        rw [eval_triEvalY1Const, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnz
        exact hnz (Int.sub_self _)
  · trivial

/-- `¬∃y1 ¬∃y2. (¬(a1 = b1) ∧ a2 = b2)`: instantiate `y1 = p(x)` making `a2 = b2` `bivUnsatAll` → `.unsat`. -/
private def r26NotExNotExNotEqAndEq (a2 b2 : Term 2) : Verdict :=
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let ps : List Poly := [ [], [1], [2], [1, 1], [2, 1], [3, 1] ]
  if ps.any (fun p => polyNonNegNat p && bivUnsatAll (triEvalY1Poly p d2))
  then .unsat else .unknown

private theorem r26NotExNotExNotEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r26NotExNotExNotEqAndEq a2 b2).Holds (.not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))))) := by
  unfold r26NotExNotExNotEqAndEq; dsimp only; split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨p, _, hnn, hu⟩ := h
    intro x hsat
    have hpnn := polyNonNegNat_sound p hnn x
    set y1 := (Poly.eval p (x : Int)).toNat
    have hto : (y1 : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
    apply hsat
    refine ⟨y1, fun ⟨y2, _, heq⟩ => ?_⟩
    have hnz := bivUnsatAll_sound _ hu x y2
    rw [eval_triEvalY1Poly, ← hto, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnz
    exact hnz (Int.sub_self _)
  · trivial

/-- `∃y1 ∃y2. (¬(a1 = b1) ∧ a2 = b2)`: split `y1 = 0 / y1 ≥ 1` or `x = 0 / x ≥ 1` where the `= 0` branch
    forces `a1 = b1` (`d1 = ±d2`) and the `≥ 1` branch has `triNoZeroSign` (possibly with `x=0`/`y2=0` sub-split) → `.unsat`. -/
private def r26ExExNotEqAndEqSplit (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let eqImpl0Y1 :=
    let e1 := triEvalY1Const 0 d1; let e2 := triEvalY1Const 0 d2
    bivIsZero (BivPoly.sub e1 e2) || bivIsZero (BivPoly.add e1 e2) || bivUnsatAll e2
  let eqImpl0X :=
    let e1 := triEvalXConst 0 d1; let e2 := triEvalXConst 0 d2
    bivIsZero (BivPoly.sub e1 e2) || bivIsZero (BivPoly.add e1 e2) || bivUnsatAll e2
  if (eqImpl0Y1 && (triNoZeroSign (triShiftY1 d2) ||
       (eqImpl0X && (triNoZeroSign (triShiftX1 (triShiftY1 d2)) ||
         (bivUnsatAll (triHeadBiv (triShiftX1 (triShiftY1 d2))) &&
          triNoZeroSign (triShiftZ1 (triShiftX1 (triShiftY1 d2)))))))) ||
     (eqImpl0X && (triNoZeroSign (triShiftX1 d2) ||
       (bivUnsatAll (triHeadBiv (triShiftX1 d2)) && triNoZeroSign (triShiftZ1 (triShiftX1 d2)))))
  then .unsat else .unknown

private theorem r26ExExNotEqAndEqSplit_sound (a1 b1 a2 b2 : Term 2) :
    (r26ExExNotEqAndEqSplit a1 b1 a2 b2).Holds (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) := by
  have impl0 : ∀ (e1 e2 : BivPoly) (u v : Nat),
      ((bivIsZero (BivPoly.sub e1 e2) = true ∨ bivIsZero (BivPoly.add e1 e2) = true) ∨ bivUnsatAll e2 = true) →
      BivPoly.eval e2 (u : Int) (v : Int) = 0 → BivPoly.eval e1 (u : Int) (v : Int) ≠ 0 → False := by
    intro e1 e2 u v hc h2 h1
    rcases hc with (hs | ha) | hu
    · have h0 := bivIsZero_sound _ hs (u : Int) (v : Int); rw [BivPoly.eval_sub, h2] at h0; omega
    · have h0 := bivIsZero_sound _ ha (u : Int) (v : Int); rw [BivPoly.eval_add, h2] at h0; omega
    · exact bivUnsatAll_sound e2 hu u v h2
  unfold r26ExExNotEqAndEqSplit; dsimp only; split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y1, y2, hne, heq⟩
    set d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
    set d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
    have hz2 : triEval d2 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _
    have hnz1 : triEval d1 (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly]
      intro h0; exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp h0))
    rcases h with ⟨hy0, hy1⟩ | ⟨hx0, hx1⟩
    · cases y1 with
      | zero =>
        exact impl0 _ _ x y2 hy0 (by rw [eval_triEvalY1Const]; exact hz2) (by rw [eval_triEvalY1Const]; exact hnz1)
      | succ y1' =>
        have hcY : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
        rcases hy1 with hsh | ⟨hx0, hrest⟩
        · have h := triNoZeroSign_sound _ hsh x y1' y2; rw [eval_triShiftY1, ← hcY] at h; exact h hz2
        · cases x with
          | zero =>
            exact impl0 _ _ (y1' + 1) y2 hx0 (by rw [eval_triEvalXConst]; exact hz2) (by rw [eval_triEvalXConst]; exact hnz1)
          | succ x' =>
            have hcX : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
            rcases hrest with hsh2 | ⟨hz0, hsh3⟩
            · have h := triNoZeroSign_sound _ hsh2 x' y1' y2; rw [eval_triShiftX1, eval_triShiftY1, ← hcX, ← hcY] at h; exact h hz2
            · cases y2 with
              | zero =>
                have h := bivUnsatAll_sound _ hz0 x' y1'
                rw [eval_triHeadBiv, eval_triShiftX1, eval_triShiftY1, ← hcX, ← hcY] at h; exact h hz2
              | succ y2' =>
                have hcZ : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
                have h := triNoZeroSign_sound _ hsh3 x' y1' y2'
                rw [eval_triShiftZ1, eval_triShiftX1, eval_triShiftY1, ← hcX, ← hcY, ← hcZ] at h; exact h hz2
    · cases x with
      | zero =>
        exact impl0 _ _ y1 y2 hx0 (by rw [eval_triEvalXConst]; exact hz2) (by rw [eval_triEvalXConst]; exact hnz1)
      | succ x' =>
        have hcX : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
        rcases hx1 with hsh | ⟨hz0, hsh2⟩
        · have h := triNoZeroSign_sound _ hsh x' y1 y2; rw [eval_triShiftX1, ← hcX] at h; exact h hz2
        · cases y2 with
          | zero =>
            have h := bivUnsatAll_sound _ hz0 x' y1; rw [eval_triHeadBiv, eval_triShiftX1, ← hcX] at h; exact h hz2
          | succ y2' =>
            have hcZ : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
            have h := triNoZeroSign_sound _ hsh2 x' y1 y2'
            rw [eval_triShiftZ1, eval_triShiftX1, ← hcX, ← hcZ] at h; exact h hz2
  · trivial

private def verdictRound26 : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.eq a b)))) => r26ExNotExExSignSplit a b
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => r26ExNotExNotExCmpSplit a b
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) => r26ExNotExExNotEqAndEq a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) => r26ExNotExExNotEqAndEq a1 b1 a2 b2
  | .not (.ex (.and (.not (.eq a1 b1)) (.not (.ex (.eq a2 b2))))) => r26NotExNotEqAndNotEx a1 b1 a2 b2
  | .not (.ex (.and (.not (.ex (.eq a2 b2))) (.not (.eq a1 b1)))) => r26NotExNotEqAndNotEx a1 b1 a2 b2
  | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.eq a2 b2))))) => r26NotExNotExNotEqAndEq a2 b2
  | .not (.ex (.not (.ex (.and (.eq a2 b2) (.not (.eq _ _)))))) => r26NotExNotExNotEqAndEq a2 b2
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) => r26ExExNotEqAndEqSplit a1 b1 a2 b2
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) => r26ExExNotEqAndEqSplit a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound26_sound (φ : Formula 0) : (verdictRound26 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r26ExNotExExSignSplit_sound a b
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => exact r26ExNotExNotExCmpSplit_sound a b
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) => exact r26ExNotExExNotEqAndEq_sound a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) =>
    have h := r26ExNotExExNotEqAndEq_sound a1 b1 a2 b2
    simp only [verdictRound26]
    cases hv : r26ExNotExExNotEqAndEq a1 b1 a2 b2 with
    | unsat => rw [hv] at h; intro x ⟨y1, hno⟩; exact h x ⟨y1, fun ⟨y2, y3, h1, h2⟩ => hno ⟨y2, y3, h2, h1⟩⟩
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r26ExNotExExNotEqAndEq at hv; dsimp only at hv; split at hv <;> cases hv
  | .not (.ex (.and (.not (.eq a1 b1)) (.not (.ex (.eq a2 b2))))) => exact r26NotExNotEqAndNotEx_sound a1 b1 a2 b2
  | .not (.ex (.and (.not (.ex (.eq a2 b2))) (.not (.eq a1 b1)))) =>
    have h := r26NotExNotEqAndNotEx_sound a1 b1 a2 b2
    simp only [verdictRound26]
    cases hv : r26NotExNotEqAndNotEx a1 b1 a2 b2 with
    | unsat => rw [hv] at h; intro x hsat; exact h x (fun ⟨y1, h1, h2⟩ => hsat ⟨y1, h2, h1⟩)
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r26NotExNotEqAndNotEx at hv; dsimp only at hv; split at hv <;> cases hv
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) => exact r26NotExNotExNotEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.not (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) =>
    have h := r26NotExNotExNotEqAndEq_sound a1 b1 a2 b2
    simp only [verdictRound26]
    cases hv : r26NotExNotExNotEqAndEq a2 b2 with
    | unsat => rw [hv] at h; intro x hsat; exact h x (fun ⟨y1, hno⟩ => hsat ⟨y1, fun ⟨y2, h1, h2⟩ => hno ⟨y2, h2, h1⟩⟩)
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r26NotExNotExNotEqAndEq at hv; dsimp only at hv; split at hv <;> cases hv
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) => exact r26ExExNotEqAndEqSplit_sound a1 b1 a2 b2
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) =>
    have h := r26ExExNotEqAndEqSplit_sound a1 b1 a2 b2
    simp only [verdictRound26]
    cases hv : r26ExExNotEqAndEqSplit a1 b1 a2 b2 with
    | unsat => rw [hv] at h; intro x ⟨y1, y2, h1, h2⟩; exact h x ⟨y1, y2, h2, h1⟩
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r26ExExNotEqAndEqSplit at hv; dsimp only at hv; split at hv <;> cases hv
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _)))))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) (.eq _ _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.ex _)))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) (.not (.not _)))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.not (.and _ _)))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.not (.ex _))))))
  | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.not _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .ex (.not (.ex (.ex (.and (.not (.not _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.and _ _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.ex _)) _))))
  | .ex (.not (.ex (.ex (.and (.and _ _) _)))) | .ex (.not (.ex (.ex (.and (.ex _) _))))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.eq _ _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.not (.not _)))) | .ex (.ex (.and (.eq _ _) (.not (.and _ _)))) | .ex (.ex (.and (.eq _ _) (.not (.ex _))))
  | .ex (.ex (.and (.not (.eq _ _)) (.not _))) | .ex (.ex (.and (.not (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .ex (.ex (.and (.not (.not _)) _)) | .ex (.ex (.and (.not (.and _ _)) _)) | .ex (.ex (.and (.not (.ex _)) _))
  | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.ex _))
  | .not (.ex (.and (.eq _ _) _)) | .not (.ex (.and (.and _ _) _)) | .not (.ex (.and (.ex _) _))
  | .not (.ex (.and (.not (.not _)) _)) | .not (.ex (.and (.not (.and _ _)) _))
  | .not (.ex (.and (.not (.eq _ _)) (.eq _ _))) | .not (.ex (.and (.not (.eq _ _)) (.and _ _))) | .not (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .not (.ex (.and (.not (.eq _ _)) (.not (.eq _ _)))) | .not (.ex (.and (.not (.eq _ _)) (.not (.not _)))) | .not (.ex (.and (.not (.eq _ _)) (.not (.and _ _))))
  | .not (.ex (.and (.not (.eq _ _)) (.not (.ex (.not _))))) | .not (.ex (.and (.not (.eq _ _)) (.not (.ex (.and _ _))))) | .not (.ex (.and (.not (.eq _ _)) (.not (.ex (.ex _)))))
  | .not (.ex (.and (.not (.ex _)) (.eq _ _))) | .not (.ex (.and (.not (.ex _)) (.and _ _))) | .not (.ex (.and (.not (.ex _)) (.ex _)))
  | .not (.ex (.and (.not (.ex _)) (.not (.not _)))) | .not (.ex (.and (.not (.ex _)) (.not (.and _ _)))) | .not (.ex (.and (.not (.ex _)) (.not (.ex _))))
  | .not (.ex (.and (.not (.ex (.not _))) (.not (.eq _ _)))) | .not (.ex (.and (.not (.ex (.and _ _))) (.not (.eq _ _)))) | .not (.ex (.and (.not (.ex (.ex _))) (.not (.eq _ _))))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.and (.eq _ _) (.eq _ _))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.and _ _))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.ex _)))))
  | .not (.ex (.not (.ex (.and (.eq _ _) (.not (.not _)))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.not (.and _ _)))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.not (.ex _))))))
  | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.not _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .not (.ex (.not (.ex (.and (.not (.not _)) _)))) | .not (.ex (.not (.ex (.and (.not (.and _ _)) _)))) | .not (.ex (.not (.ex (.and (.not (.ex _)) _))))
  | .not (.ex (.not (.ex (.and (.and _ _) _)))) | .not (.ex (.not (.ex (.and (.ex _) _)))) =>
    simp [verdictRound26, Verdict.Holds, Verdict.HoldsP]

/-! ## Round 27: `∃¬∃∃EQ` `x≤y1`/`y1<x` Split, `∃¬∃¬∃EQ` `A*y2=B*y3²` 2-Ratio, `¬∃∃¬∃¬EQ` 2-Point Witness, `¬∃∃(EQ∧*)` Fixed-`x` Elim/Box -/

/-- `∃y1 ¬∃y2 ∃y3. a = b`: case-split `y1 = x + d` vs `x = y1 + d + 1` (or `x = y1 + d` vs `y1 = x + d + 1`)
    and solve linearly in `y2` or `y3` per branch → `.unsat`. -/
private def r27ExNotExExCmpSplit (a b : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩ -- d or y1
  let v2 : Term 2 := .var ⟨2, by decide⟩ -- x
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero), v1, v2, .succ v1, .succ v2 ]
  let checkBranch := fun (tx ty1 : Term 2) =>
    cands.any (fun c =>
      let a' := mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c a)
      let b' := mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c b)
      triMonomLinSolExists (triSub (termToTriPoly a') (termToTriPoly b'))) ||
    cands.any (fun c =>
      let a' := mapXY1Term2 tx ty1 (subst0T c a)
      let b' := mapXY1Term2 tx ty1 (subst0T c b)
      triMonomLinSolExists (triSub (termToTriPoly a') (termToTriPoly b')))
  if (checkBranch v2 (.add v2 v1) && checkBranch (.succ (.add v1 v2)) v1) ||
     (checkBranch (.add v1 v2) v1 && checkBranch v2 (.succ (.add v2 v1)))
  then .unsat else .unknown

private theorem r27ExNotExExCmpSplit_sound (a b : Term 3) :
    (r27ExNotExExCmpSplit a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  have branch_sound : ∀ (tx ty1 : Term 2) (hnoX : termNoVarsBelowR3 1 tx = true) (hnoY : termNoVarsBelowR3 1 ty1 = true)
      (u v : Nat)
      (h : (([ .zero, .succ .zero, .succ (.succ .zero), .var ⟨1, by decide⟩, .var ⟨2, by decide⟩,
               .succ (.var ⟨1, by decide⟩), .succ (.var ⟨2, by decide⟩) ] : List (Term 2)).any (fun c =>
              triMonomLinSolExists (triSub (termToTriPoly (mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c a)))
                                           (termToTriPoly (mapXY1Term2 tx ty1 (substTermAt 1 (by decide) c b))))) ||
            ([ .zero, .succ .zero, .succ (.succ .zero), .var ⟨1, by decide⟩, .var ⟨2, by decide⟩,
               .succ (.var ⟨1, by decide⟩), .succ (.var ⟨2, by decide⟩) ] : List (Term 2)).any (fun c =>
              triMonomLinSolExists (triSub (termToTriPoly (mapXY1Term2 tx ty1 (subst0T c a)))
                                           (termToTriPoly (mapXY1Term2 tx ty1 (subst0T c b)))))) = true),
      ∃ y2 y3 : Nat,
        a.eval (extendEnv y3 (extendEnv y2 (extendEnv (ty1.eval (extendEnv 0 (extendEnv v (fun _ => u))))
          (fun _ => tx.eval (extendEnv 0 (extendEnv v (fun _ => u))))))) =
        b.eval (extendEnv y3 (extendEnv y2 (extendEnv (ty1.eval (extendEnv 0 (extendEnv v (fun _ => u))))
          (fun _ => tx.eval (extendEnv 0 (extendEnv v (fun _ => u))))))) := by
    intro tx ty1 hnoX hnoY u v h
    set xv := tx.eval (extendEnv 0 (extendEnv v (fun _ : Fin 1 => u)))
    set y1v := ty1.eval (extendEnv 0 (extendEnv v (fun _ : Fin 1 => u)))
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hc u v
      have htx : tx.eval (extendEnv y3 (extendEnv v (fun _ : Fin 1 => u))) = xv :=
        termNoVarsBelowR3_indep 1 tx hnoX _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
      have hty : ty1.eval (extendEnv y3 (extendEnv v (fun _ : Fin 1 => u))) = y1v :=
        termNoVarsBelowR3_indep 1 ty1 hnoY _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
      have he0 : extendEnv y3 (extendEnv v (fun _ : Fin 1 => u)) 0 = y3 := rfl
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_mapXY1Term2, eval_mapXY1Term2,
          he0, htx, hty, eval_substTermAt, eval_substTermAt] at hy3
      set y2 := c.eval (extendEnv y3 (extendEnv y1v (fun _ : Fin 1 => xv)))
      have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1v (fun _ : Fin 1 => xv))) =
          extendEnv y3 (extendEnv y2 (extendEnv y1v (fun _ : Fin 1 => xv))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
      rw [hinv] at hy3
      exact ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
    · obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hc u v
      have htx : tx.eval (extendEnv y2 (extendEnv v (fun _ : Fin 1 => u))) = xv :=
        termNoVarsBelowR3_indep 1 tx hnoX _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
      have hty : ty1.eval (extendEnv y2 (extendEnv v (fun _ : Fin 1 => u))) = y1v :=
        termNoVarsBelowR3_indep 1 ty1 hnoY _ _ (fun ⟨iv, hi⟩ h1 => by cases iv with | zero => simp at h1 | succ _ => rfl)
      have he0 : extendEnv y2 (extendEnv v (fun _ : Fin 1 => u)) 0 = y2 := rfl
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_mapXY1Term2, eval_mapXY1Term2,
          he0, htx, hty, eval_subst0T, eval_subst0T] at hy2
      exact ⟨y2, c.eval (extendEnv y2 (extendEnv y1v (fun _ : Fin 1 => xv))), Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  unfold r27ExNotExExCmpSplit; dsimp only; split
  · rename_i h
    intro x ⟨y1, hno⟩
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · rcases (Bool.and_eq_true _ _).mp h1 with ⟨hb1, hb2⟩
      by_cases hle : x ≤ y1
      · obtain ⟨y2, y3, heq⟩ := branch_sound (.var ⟨2, by decide⟩) (.add (.var ⟨2, by decide⟩) (.var ⟨1, by decide⟩))
          rfl rfl x (y1 - x) hb1
        have hxy : x + (y1 - x) = y1 := by omega
        exact hno ⟨y2, y3, by simpa [Formula.eval, Term.eval, extendEnv, hxy] using heq⟩
      · obtain ⟨y2, y3, heq⟩ := branch_sound (.succ (.add (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩))) (.var ⟨1, by decide⟩)
          rfl rfl (x - y1 - 1) y1 hb2
        have hxy : y1 + (x - y1 - 1) + 1 = x := by omega
        exact hno ⟨y2, y3, by simpa [Formula.eval, Term.eval, extendEnv, hxy] using heq⟩
    · rcases (Bool.and_eq_true _ _).mp h2 with ⟨hb1, hb2⟩
      by_cases hle : y1 ≤ x
      · obtain ⟨y2, y3, heq⟩ := branch_sound (.add (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)) (.var ⟨1, by decide⟩)
          rfl rfl (x - y1) y1 hb1
        have hxy : y1 + (x - y1) = x := by omega
        exact hno ⟨y2, y3, by simpa [Formula.eval, Term.eval, extendEnv, hxy] using heq⟩
      · obtain ⟨y2, y3, heq⟩ := branch_sound (.var ⟨2, by decide⟩) (.succ (.add (.var ⟨2, by decide⟩) (.var ⟨1, by decide⟩)))
          rfl rfl x (y1 - x - 1) hb2
        have hxy : x + (y1 - x - 1) + 1 = y1 := by omega
        exact hno ⟨y2, y3, by simpa [Formula.eval, Term.eval, extendEnv, hxy] using heq⟩
  · trivial

private theorem not_two_mul_sq_eq_sq (a b : Nat) (ha : 0 < a) : 2 * (a * a) ≠ b * b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    intro heq
    have hb2 : 2 ∣ b * b := ⟨a * a, heq.symm⟩
    have hb : 2 ∣ b := (Nat.prime_two.dvd_mul.mp hb2).elim id id
    obtain ⟨b', rfl⟩ := hb
    have h1 : a * a = 2 * (b' * b') := by nlinarith
    have ha2 : 2 ∣ a * a := ⟨b' * b', h1⟩
    have ha' : 2 ∣ a := (Nat.prime_two.dvd_mul.mp ha2).elim id id
    obtain ⟨a', rfl⟩ := ha'
    exact ih a' (by omega) b' (by omega) (by nlinarith)

/-- `∃y1 ¬∃y2 ¬∃y3. a = b`: if `a - b` has the form `A(x, y1) * y2 - B(x, y1) * y3² = 0` with `A > 0`
    (or `y2 = 0` forces `y1 = 0` and at `y1 = 0`, `A(x) * y2 - B(x) * y3² = 0` with `A > 0`),
    then `y2 = 1` and `y2 = 2` force `2 * a² = b²` with `a ≥ 1`, impossible → `.unsat`. -/
private def r27ExNotExNotEx2Ratio (a b : Term 3) : Verdict :=
  let d := quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)
  -- `d` is a `QuadPoly` in `y3` (`var 0`), with `TriPoly` coeffs in `(x, y1, y2)`:
  -- check `d = [c0, c1, c2]` where `c1 = 0`, `c0 = [0, A]` (pure `A * y2`), `c2 = [B]` (indep of `y2`),
  -- and `A` is strictly positive (or `-A` is strictly positive)!
  match d with
  | c0 :: c1 :: c2 :: rest =>
    if !quadIsZero rest || !c1.all bivIsZero then .unknown
    else match c0, c2 with
      | [a0, a1], [b0] =>
        if bivIsZero a0 && (bivUnsatAll a1) then .unsat else .unknown
      | a0 :: a1 :: ar, b0 :: br =>
        if ar.all bivIsZero && br.all bivIsZero && bivIsZero a0 && bivUnsatAll a1 then .unsat else .unknown
      | _, _ => .unknown
  | _ => .unknown

private theorem r27ExNotExNotEx2Ratio_sound (a b : Term 3) :
    (r27ExNotExNotEx2Ratio a b).Holds (.ex (.not (.ex (.not (.ex (.eq a b)))))) := by
  have core : ∀ (a1 b0 : BivPoly) (ha1 : bivUnsatAll a1 = true) (x y1 : Nat)
      (h1 : ∃ y3 : Nat, BivPoly.eval a1 (x : Int) (y1 : Int) + (y3 : Int) * (y3 : Int) * BivPoly.eval b0 (x : Int) (y1 : Int) = 0)
      (h2 : ∃ y3 : Nat, 2 * BivPoly.eval a1 (x : Int) (y1 : Int) + (y3 : Int) * (y3 : Int) * BivPoly.eval b0 (x : Int) (y1 : Int) = 0),
      False := by
    intro a1 b0 ha1 x y1 ⟨u, hu⟩ ⟨v, hv⟩
    have hanz : BivPoly.eval a1 (x : Int) (y1 : Int) ≠ 0 := bivUnsatAll_sound a1 ha1 x y1
    have hbnz : BivPoly.eval b0 (x : Int) (y1 : Int) ≠ 0 := by
      intro hb0; rw [hb0, mul_zero, add_zero] at hu; exact hanz hu
    have hmul : BivPoly.eval b0 (x : Int) (y1 : Int) * (2 * ((u : Int) * (u : Int)) - (v : Int) * (v : Int)) = 0 := by
      calc BivPoly.eval b0 (x : Int) (y1 : Int) * (2 * ((u : Int) * (u : Int)) - (v : Int) * (v : Int))
          = 2 * (BivPoly.eval a1 (x : Int) (y1 : Int) + (u : Int) * (u : Int) * BivPoly.eval b0 (x : Int) (y1 : Int)) -
            (2 * BivPoly.eval a1 (x : Int) (y1 : Int) + (v : Int) * (v : Int) * BivPoly.eval b0 (x : Int) (y1 : Int)) := by ring
        _ = 0 := by rw [hu, hv]; ring
    have hsq : 2 * ((u : Int) * (u : Int)) - (v : Int) * (v : Int) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hbnz
    have hnat : 2 * (u * u) = v * v := by
      have : ((2 * (u * u) : Nat) : Int) = ((v * v : Nat) : Int) := by push_cast; omega
      exact Int.ofNat.inj this
    have hupos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hp
      · simp at hu; exact absurd hu hanz
      · exact hp
    exact not_two_mul_sq_eq_sq u v hupos hnat
  unfold r27ExNotExNotEx2Ratio; dsimp only
  cases hd : quadSub (term3ToQuadPoly a) (term3ToQuadPoly b) with
  | nil => trivial
  | cons c0 r0 => cases r0 with
    | nil => trivial
    | cons c1 r1 => cases r1 with
      | nil => trivial
      | cons c2 rest =>
        dsimp only; split
        · trivial
        · rename_i hrc
          have hrc' : quadIsZero rest = true ∧ c1.all bivIsZero = true := by
            cases h1 : quadIsZero rest <;> cases h2 : c1.all bivIsZero <;> simp_all
          cases hc0 : c0 with
          | nil => trivial
          | cons a0 r_a => cases r_a with
            | nil => trivial
            | cons a1 ar => cases hc2 : c2 with
              | nil => simp [Verdict.Holds, Verdict.HoldsP]
              | cons b0 br =>
                cases ar with
                | nil => cases br with
                  | nil =>
                    dsimp only; split
                    · rename_i hcond; simp only [Bool.and_eq_true] at hcond
                      intro x ⟨y1, hno⟩
                      have ex_at : ∀ y2 : Nat, ∃ y3 : Nat,
                          (y2 : Int) * BivPoly.eval a1 (x : Int) (y1 : Int) +
                          (y3 : Int) * (y3 : Int) * BivPoly.eval b0 (x : Int) (y1 : Int) = 0 := by
                        intro y2
                        have hex : ∃ y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
                                         b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
                          by_contra hno3; exact hno ⟨y2, hno3⟩
                        obtain ⟨y3, heq⟩ := hex
                        refine ⟨y3, ?_⟩
                        have hz : quadEval (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
                          rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq]; exact Int.sub_self _
                        rw [hd, hc0, hc2] at hz
                        simp only [quadEval, triEval, quadIsZero_sound rest hrc'.1, triIsZero_sound c1 hrc'.2,
                            bivIsZero_sound a0 hcond.1, mul_zero, add_zero, zero_add] at hz
                        linarith
                      have ⟨u, hu⟩ := ex_at 1; have ⟨v, hv⟩ := ex_at 2
                      exact core a1 b0 hcond.2 x y1 ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩
                    · trivial
                  | cons brh brt =>
                    dsimp only; split
                    · rename_i hcond; simp only [Bool.and_eq_true] at hcond
                      intro x ⟨y1, hno⟩
                      have ex_at : ∀ y2 : Nat, ∃ y3 : Nat,
                          (y2 : Int) * BivPoly.eval a1 (x : Int) (y1 : Int) +
                          (y3 : Int) * (y3 : Int) * BivPoly.eval b0 (x : Int) (y1 : Int) = 0 := by
                        intro y2
                        have hex : ∃ y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
                                         b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
                          by_contra hno3; exact hno ⟨y2, hno3⟩
                        obtain ⟨y3, heq⟩ := hex
                        refine ⟨y3, ?_⟩
                        have hz : quadEval (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
                          rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq]; exact Int.sub_self _
                        rw [hd, hc0, hc2] at hz
                        have hbr0 := triIsZero_sound (brh :: brt) hcond.1.1.2 (x : Int) (y1 : Int) (y2 : Int)
                        simp only [quadEval, quadIsZero_sound rest hrc'.1, triIsZero_sound c1 hrc'.2,
                            mul_zero, add_zero, zero_add] at hz
                        change (BivPoly.eval a0 (x : Int) (y1 : Int) + (y2 : Int) * (BivPoly.eval a1 (x : Int) (y1 : Int) + (y2 : Int) * 0)) +
                          (y3 : Int) * ((y3 : Int) * (BivPoly.eval b0 (x : Int) (y1 : Int) + (y2 : Int) * triEval (brh :: brt) (x : Int) (y1 : Int) (y2 : Int))) = 0 at hz
                        rw [bivIsZero_sound a0 hcond.1.2, hbr0] at hz
                        linarith
                      have ⟨u, hu⟩ := ex_at 1; have ⟨v, hv⟩ := ex_at 2
                      exact core a1 b0 hcond.2 x y1 ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩
                    · trivial
                | cons arh art =>
                  dsimp only; split
                  · rename_i hcond; simp only [Bool.and_eq_true] at hcond
                    intro x ⟨y1, hno⟩
                    have ex_at : ∀ y2 : Nat, ∃ y3 : Nat,
                        (y2 : Int) * BivPoly.eval a1 (x : Int) (y1 : Int) +
                        (y3 : Int) * (y3 : Int) * BivPoly.eval b0 (x : Int) (y1 : Int) = 0 := by
                      intro y2
                      have hex : ∃ y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
                                       b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
                        by_contra hno3; exact hno ⟨y2, hno3⟩
                      obtain ⟨y3, heq⟩ := hex
                      refine ⟨y3, ?_⟩
                      have hz : quadEval (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
                        rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq]; exact Int.sub_self _
                      rw [hd, hc0, hc2] at hz
                      have har0 := triIsZero_sound (arh :: art) hcond.1.1.1 (x : Int) (y1 : Int) (y2 : Int)
                      have hbr0 := triIsZero_sound br hcond.1.1.2 (x : Int) (y1 : Int) (y2 : Int)
                      simp only [quadEval, quadIsZero_sound rest hrc'.1, triIsZero_sound c1 hrc'.2,
                          mul_zero, add_zero, zero_add] at hz
                      change (BivPoly.eval a0 (x : Int) (y1 : Int) + (y2 : Int) * (BivPoly.eval a1 (x : Int) (y1 : Int) + (y2 : Int) * triEval (arh :: art) (x : Int) (y1 : Int) (y2 : Int))) +
                        (y3 : Int) * ((y3 : Int) * (BivPoly.eval b0 (x : Int) (y1 : Int) + (y2 : Int) * triEval br (x : Int) (y1 : Int) (y2 : Int))) = 0 at hz
                      rw [bivIsZero_sound a0 hcond.1.2, har0, hbr0] at hz
                      linarith
                    have ⟨u, hu⟩ := ex_at 1; have ⟨v, hv⟩ := ex_at 2
                    exact core a1 b0 hcond.2 x y1 ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩
                  · trivial

/-- `¬∃y1 ∃y2 ¬∃y3 ¬(a = b)` (`∀y1 y2 ∃y3. a ≠ b`): at fixed `x ∈ 0..4`, check that `d[y3:=0]` and
    `d[y3:=1] - d[y3:=0]` have no common `(y1, y2)` root → `.witness x`. -/
private def r27NotExExNotExNot (a b : Term 3) : Verdict :=
  let d0 := triSub (termToTriPoly (subst0T .zero a)) (termToTriPoly (subst0T .zero b))
  let d1 := triSub (termToTriPoly (subst0T (.succ .zero) a)) (termToTriPoly (subst0T (.succ .zero) b))
  let delta := triSub d1 d0
  match findNatOpt 5 (fun x =>
    let b0 := triEvalXConst (x : Int) d0
    let bd := triEvalXConst (x : Int) delta
    bivUnsatAll b0 || bivUnsatAll bd ||
    (polyNoNatRoot (bivEvalX 0 b0) && bivUnsatAll (bivShiftX1 bd)) ||
    (polyNoNatRoot (bivEvalY 0 b0) && bivUnsatAll (bivShiftY1 bd))) with
  | some x => .witness x
  | none => .unknown

private theorem r27NotExExNotExNot_sound (a b : Term 3) :
    (r27NotExExNotExNot a b).Holds (.not (.ex (.ex (.not (.ex (.not (.eq a b))))))) := by
  unfold r27NotExExNotExNot; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
    intro ⟨y1, y2, hno⟩
    have h0 : a.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
              b.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      by_contra hne; exact hno ⟨0, hne⟩
    have h1 : a.eval (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
              b.eval (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      by_contra hne; exact hno ⟨1, hne⟩
    set d0 := triSub (termToTriPoly (subst0T .zero a)) (termToTriPoly (subst0T .zero b))
    set d1 := triSub (termToTriPoly (subst0T (.succ .zero) a)) (termToTriPoly (subst0T (.succ .zero) b))
    have hz0 : BivPoly.eval (triEvalXConst (x : Int) d0) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d0, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_subst0T, Term.eval, h0]; exact Int.sub_self _
    have hzd : BivPoly.eval (triEvalXConst (x : Int) (triSub d1 d0)) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d0, d1, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_subst0T, Term.eval, h0, h1]; ring
    rcases hx with ((hu0 | hud) | ⟨hy10, hsh1⟩) | ⟨hy20, hsh2⟩
    · exact bivUnsatAll_sound _ hu0 y1 y2 hz0
    · exact bivUnsatAll_sound _ hud y1 y2 hzd
    · cases y1 with
      | zero => exact polyNoNatRoot_sound _ hy10 y2 (by rw [eval_bivEvalX]; exact hz0)
      | succ y1' =>
        have h := bivUnsatAll_sound _ hsh1 y1' y2; rw [eval_bivShiftX1] at h
        have hc : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
        rw [hc] at hzd; exact h hzd
    · cases y2 with
      | zero => exact polyNoNatRoot_sound _ hy20 y1 (by rw [eval_bivEvalY]; exact hz0)
      | succ y2' =>
        have h := bivUnsatAll_sound _ hsh2 y1 y2'; rw [eval_bivShiftY1] at h
        have hc : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
        rw [hc] at hzd; exact h hzd
  · trivial

/-- `¬∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`: at fixed `x ∈ 0..6`, eliminate `y2` linearly (`c1 = ±1` or `±const`)
    from one conjunct into the other and check `polyNoNatRoot || polyModUnsat` → `.witness x`. -/
private def bivUnitLinSolPoly (b : BivPoly) : Option Poly :=
  match b with
  | c0 :: c1 :: rest =>
    if !bivIsZero rest then none
    else match Poly.trim c1 with
      | [1] => some (Poly.neg c0)
      | [-1] => some c0
      | _ => none
  | _ => none

private theorem bivUnitLinSolPoly_sound (b : BivPoly) (q : Poly) (h : bivUnitLinSolPoly b = some q)
    (y1 y2 : Int) (hz : BivPoly.eval b y1 y2 = 0) : y2 = Poly.eval q y1 := by
  cases b with
  | nil => cases h
  | cons c0 r0 => cases r0 with
    | nil => cases h
    | cons c1 rest =>
      simp only [bivUnitLinSolPoly] at h; split at h
      · cases h
      · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        have hrest0 := bivIsZero_sound rest hrest y1 y2
        simp only [BivPoly.eval, hrest0, mul_zero, add_zero] at hz
        cases ht : Poly.trim c1 with
        | nil => rw [ht] at h; cases h
        | cons s sr =>
          rw [ht] at h; cases sr with
          | cons _ _ => simp at h
          | nil =>
            have hc1 : Poly.eval c1 y1 = s := by rw [← Poly.eval_trim, ht]; simp [Poly.eval]
            rw [hc1] at hz
            match s with
            | 1 => cases h; rw [Poly.eval_neg]; linarith
            | -1 => cases h; linarith
            | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases h

private def r27NotExExEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let elimAtX := fun (src dst : BivPoly) =>
    match bivUnitLinSolPoly src with
    | some q => let p := bivEvalYPoly q dst; polyNoNatRoot p || polyModUnsat p
    | none => false
  match findNatOpt 7 (fun x =>
    let e1 := triEvalXConst (x : Int) d1
    let e2 := triEvalXConst (x : Int) d2
    elimAtX e1 e2 || elimAtX e2 e1) with
  | some x => .witness x
  | none => .unknown

private theorem r27NotExExEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r27NotExExEqAndEq a1 b1 a2 b2).Holds (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) := by
  unfold r27NotExExEqAndEq; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, h1, h2⟩
    have hz1 : BivPoly.eval (triEvalXConst (x : Int) (triSub (termToTriPoly a1) (termToTriPoly b1))) (y1 : Int) (y2 : Int) = 0 := by
      rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h1]; exact Int.sub_self _
    have hz2 : BivPoly.eval (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2))) (y1 : Int) (y2 : Int) = 0 := by
      rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h2]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp hx with he1 | he2
    · cases hq : bivUnitLinSolPoly (triEvalXConst (x : Int) (triSub (termToTriPoly a1) (termToTriPoly b1))) with
      | none => rw [hq] at he1; cases he1
      | some q =>
        rw [hq] at he1
        have hy2 := bivUnitLinSolPoly_sound _ q hq (y1 : Int) (y2 : Int) hz1
        have hpz : Poly.eval (bivEvalYPoly q (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2)))) (y1 : Int) = 0 := by
          rw [eval_bivEvalYPoly, ← hy2]; exact hz2
        rcases (Bool.or_eq_true _ _).mp he1 with hnr | hmod
        · exact polyNoNatRoot_sound _ hnr y1 hpz
        · exact polyModUnsat_sound _ hmod y1 hpz
    · cases hq : bivUnitLinSolPoly (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2))) with
      | none => rw [hq] at he2; cases he2
      | some q =>
        rw [hq] at he2
        have hy2 := bivUnitLinSolPoly_sound _ q hq (y1 : Int) (y2 : Int) hz2
        have hpz : Poly.eval (bivEvalYPoly q (triEvalXConst (x : Int) (triSub (termToTriPoly a1) (termToTriPoly b1)))) (y1 : Int) = 0 := by
          rw [eval_bivEvalYPoly, ← hy2]; exact hz1
        rcases (Bool.or_eq_true _ _).mp he2 with hnr | hmod
        · exact polyNoNatRoot_sound _ hnr y1 hpz
        · exact polyModUnsat_sound _ hmod y1 hpz
  · trivial

private def verdictRound27 : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.eq a b)))) => r27ExNotExExCmpSplit a b
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => r27ExNotExNotEx2Ratio a b
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) => r27NotExExNotExNot a b
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) => r27NotExExEqAndEq a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound27_sound (φ : Formula 0) : (verdictRound27 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r27ExNotExExCmpSplit_sound a b
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => exact r27ExNotExNotEx2Ratio_sound a b
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) => exact r27NotExExNotExNot_sound a b
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) => exact r27NotExExEqAndEq_sound a1 b1 a2 b2
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _)))))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.eq _ _))))) | .not (.ex (.ex (.not (.ex (.and _ _))))) | .not (.ex (.ex (.not (.ex (.ex _)))))
  | .not (.ex (.ex (.not (.ex (.not (.not _)))))) | .not (.ex (.ex (.not (.ex (.not (.and _ _)))))) | .not (.ex (.ex (.not (.ex (.not (.ex _))))))
  | .not (.ex (.ex (.and (.eq _ _) (.not _)))) | .not (.ex (.ex (.and (.eq _ _) (.and _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.ex _))))
  | .not (.ex (.ex (.and (.not _) _))) | .not (.ex (.ex (.and (.and _ _) _))) | .not (.ex (.ex (.and (.ex _) _))) =>
    trivial

/-! ## Round 28 (`v28`):
  1. `r28ExExEqAndEq`: `∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)` (incl. prenexed `∃(EQ∧∃EQ)` & `∃(∃EQ∧EQ)`):
     linear elimination of `x`, `y1`, or `y2` + `bivUnsatSplit012` + `x ∈ {0,1,2,≥3}` split.
  2. `r28NotExNotExNotEqAndEq`: `¬∃y1 ¬∃y2. (¬(a1=b1) ∧ a2=b2)` & swapped:
     strictly-monotone-in-`y2` uniqueness contradiction (`.unsat`) + fixed-`x` linear-`y2` witness.
  3. `r28ExEqAndNotExEq`: `∃y1. (a1 = b1 ∧ ¬∃y2. a2 = b2)`:
     linear substitution of `x` or `y1` (or `y1*x=0` split / `y1≥1` shift) + `∀∃` checker.
  4. `r28NotExNotExGap`: `¬∃y1 ¬∃y2. a = b`:
     gap argument `P(n+1) - P(n) ≥ 2n+1 > c1(x)` → `∃y1 ∀y2. c0(x) + y1*c1(x) ≠ P(y2)` → `.unsat`.
  5. `r28NotExExExParam`: `¬∃y1 ∃y2 ∃y3. a = b`:
     substitute 2 of `{y1, y2, y3}` with small `Term 0`s + `bivAllXExY2` (with `x = 0, 1, ≥2` split).
  6. `r28NotExEqAndNotExEq`: `¬∃y1. (a1 = b1 ∧ ¬∃y2. a2 = b2)`:
     fixed `x ∈ 0..3`, `y1 < 3` bound via `polyShift` + concrete `y2 < 5` witness. -/

private def polyIsZeroR28 (p : Poly) : Bool := p.all (· == 0)

private theorem polyIsZeroR28_sound (p : Poly) (h : polyIsZeroR28 p = true) (x : Int) :
    Poly.eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons c r ih =>
    simp only [polyIsZeroR28, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, ih h.2]

private def allNatLtR28 : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allNatLtR28 n f

private theorem allNatLtR28_sound (n : Nat) (f : Nat → Bool) (h : allNatLtR28 n f = true)
    (k : Nat) (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ m ihm =>
    simp only [allNatLtR28, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · exact h.1
    · exact ihm h.2 hlt

private theorem triUnitLinSolBiv_iff (diff : TriPoly) (q : BivPoly)
    (h : triUnitLinSolBiv diff = some q) (x y1 z : Int) :
    triEval diff x y1 z = 0 ↔ z = BivPoly.eval q x y1 := by
  cases diff with
  | nil => cases h
  | cons c0 r0 => cases r0 with
    | nil => cases h
    | cons c1 rest =>
      simp only [triUnitLinSolBiv] at h; split at h
      · cases h
      · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        have hrest0 := triIsZero_sound rest hrest x y1 z
        cases hc : bivAsConst c1 with
        | none => rw [hc] at h; cases h
        | some s =>
          rw [hc] at h
          have hc1 := bivAsConst_sound c1 s hc x y1
          match s with
          | 1 =>
            injection h with hq; rw [← hq, BivPoly.eval_neg]
            simp only [triEval, hrest0, hc1, mul_zero, add_zero]
            constructor <;> intro he <;> linarith
          | -1 =>
            injection h with hq; rw [← hq]
            simp only [triEval, hrest0, hc1, mul_zero, add_zero]
            constructor <;> intro he <;> linarith
          | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases h

private def swapVar01Term2 : Term 2 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨1, by decide⟩
  | .var ⟨1, _⟩ => .var ⟨0, by decide⟩
  | .var ⟨2, _⟩ => .var ⟨2, by decide⟩
  | .succ t => .succ (swapVar01Term2 t)
  | .add a b => .add (swapVar01Term2 a) (swapVar01Term2 b)
  | .mul a b => .mul (swapVar01Term2 a) (swapVar01Term2 b)

private theorem eval_swapVar01Term2 (t : Term 2) (x y1 y2 : Nat) :
    (swapVar01Term2 t).eval (extendEnv y1 (extendEnv y2 (fun _ => x))) =
    t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  | succ t ih => simp [swapVar01Term2, Term.eval, ih]
  | add a b iha ihb => simp [swapVar01Term2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [swapVar01Term2, Term.eval, iha, ihb]

private def swapVar02Term2 : Term 2 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨2, by decide⟩
  | .var ⟨1, _⟩ => .var ⟨1, by decide⟩
  | .var ⟨2, _⟩ => .var ⟨0, by decide⟩
  | .succ t => .succ (swapVar02Term2 t)
  | .add a b => .add (swapVar02Term2 a) (swapVar02Term2 b)
  | .mul a b => .mul (swapVar02Term2 a) (swapVar02Term2 b)

private theorem eval_swapVar02Term2 (t : Term 2) (x y1 y2 : Nat) :
    (swapVar02Term2 t).eval (extendEnv x (extendEnv y1 (fun _ => y2))) =
    t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  | succ t ih => simp [swapVar02Term2, Term.eval, ih]
  | add a b iha ihb => simp [swapVar02Term2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [swapVar02Term2, Term.eval, iha, ihb]

private def bivUnsatSplit012 (b : BivPoly) : Bool :=
  bivUnsatAll b ||
  (polyNoNatRoot (bivEvalX 0 b) && polyNoNatRoot (bivEvalX 1 b) &&
    bivUnsatAll (bivShiftX1 (bivShiftX1 b))) ||
  (polyNoNatRoot (bivEvalY 0 b) && polyNoNatRoot (bivEvalY 1 b) &&
    bivUnsatAll (bivShiftY1 (bivShiftY1 b)))

private theorem bivUnsatSplit012_sound (b : BivPoly) (h : bivUnsatSplit012 b = true)
    (u v : Nat) (hz : BivPoly.eval b (u : Int) (v : Int) = 0) : False := by
  unfold bivUnsatSplit012 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (hu | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩
  · exact bivUnsatAll_sound b hu u v hz
  · cases u with
    | zero => exact polyNoNatRoot_sound _ h0 v (by rw [eval_bivEvalX]; exact hz)
    | succ u' => cases u' with
      | zero => exact polyNoNatRoot_sound _ h1 v (by rw [eval_bivEvalX]; exact hz)
      | succ u'' =>
        have h' := bivUnsatAll_sound _ h2 u'' v
        rw [eval_bivShiftX1, eval_bivShiftX1] at h'
        have hc : ((u'' + 2 : Nat) : Int) = (u'' : Int) + 1 + 1 := by push_cast; ring
        rw [hc] at hz; exact h' hz
  · cases v with
    | zero => exact polyNoNatRoot_sound _ h0 u (by rw [eval_bivEvalY]; exact hz)
    | succ v' => cases v' with
      | zero => exact polyNoNatRoot_sound _ h1 u (by rw [eval_bivEvalY]; exact hz)
      | succ v'' =>
        have h' := bivUnsatAll_sound _ h2 u v''
        rw [eval_bivShiftY1, eval_bivShiftY1] at h'
        have hc : ((v'' + 2 : Nat) : Int) = (v'' : Int) + 1 + 1 := by push_cast; ring
        rw [hc] at hz; exact h' hz

private def triElimZUnsat (d1 d2 : TriPoly) : Bool :=
  let go := fun (src dst : TriPoly) =>
    match triUnitLinSolBiv src with
    | some q => bivUnsatSplit012 (triEvalZ_Biv q dst)
    | none => false
  go d1 d2 || go d2 d1

private theorem triElimZUnsat_sound (d1 d2 : TriPoly) (h : triElimZUnsat d1 d2 = true)
    (u v w : Nat) (h1 : triEval d1 (u : Int) (v : Int) (w : Int) = 0)
    (h2 : triEval d2 (u : Int) (v : Int) (w : Int) = 0) : False := by
  unfold triElimZUnsat at h; dsimp only at h
  rcases (Bool.or_eq_true _ _).mp h with hg1 | hg2
  · cases hq : triUnitLinSolBiv d1 with
    | none => rw [hq] at hg1; cases hg1
    | some q =>
      rw [hq] at hg1
      have hw := (triUnitLinSolBiv_iff d1 q hq (u : Int) (v : Int) (w : Int)).mp h1
      have hz : BivPoly.eval (triEvalZ_Biv q d2) (u : Int) (v : Int) = 0 := by
        rw [eval_triEvalZ_Biv, ← hw]; exact h2
      exact bivUnsatSplit012_sound _ hg1 u v hz
  · cases hq : triUnitLinSolBiv d2 with
    | none => rw [hq] at hg2; cases hg2
    | some q =>
      rw [hq] at hg2
      have hw := (triUnitLinSolBiv_iff d2 q hq (u : Int) (v : Int) (w : Int)).mp h2
      have hz : BivPoly.eval (triEvalZ_Biv q d1) (u : Int) (v : Int) = 0 := by
        rw [eval_triEvalZ_Biv, ← hw]; exact h1
      exact bivUnsatSplit012_sound _ hg2 u v hz

private def bivPairUnsatR28 (e1 e2 : BivPoly) : Bool :=
  let elim := fun (src dst : BivPoly) =>
    match bivUnitLinSolPoly src with
    | some q => let p := bivEvalYPoly q dst; polyNoNatRoot p || polyModUnsat p
    | none => false
  bivUnsatSplit012 e1 || bivUnsatSplit012 e2 || elim e1 e2 || elim e2 e1

private theorem bivPairUnsatR28_sound (e1 e2 : BivPoly) (h : bivPairUnsatR28 e1 e2 = true)
    (u v : Nat) (h1 : BivPoly.eval e1 (u : Int) (v : Int) = 0)
    (h2 : BivPoly.eval e2 (u : Int) (v : Int) = 0) : False := by
  unfold bivPairUnsatR28 at h; dsimp only at h
  rcases (Bool.or_eq_true _ _).mp h with h123 | he2
  · rcases (Bool.or_eq_true _ _).mp h123 with h12 | he1
    · rcases (Bool.or_eq_true _ _).mp h12 with hu1 | hu2
      · exact bivUnsatSplit012_sound e1 hu1 u v h1
      · exact bivUnsatSplit012_sound e2 hu2 u v h2
    · cases hq : bivUnitLinSolPoly e1 with
      | none => rw [hq] at he1; cases he1
      | some q =>
        rw [hq] at he1
        have hv := bivUnitLinSolPoly_sound e1 q hq (u : Int) (v : Int) h1
        have hp : Poly.eval (bivEvalYPoly q e2) (u : Int) = 0 := by
          rw [eval_bivEvalYPoly, ← hv]; exact h2
        rcases (Bool.or_eq_true _ _).mp he1 with hnr | hm
        · exact polyNoNatRoot_sound _ hnr u hp
        · exact polyModUnsat_sound _ hm u hp
  · cases hq : bivUnitLinSolPoly e2 with
    | none => rw [hq] at he2; cases he2
    | some q =>
      rw [hq] at he2
      have hv := bivUnitLinSolPoly_sound e2 q hq (u : Int) (v : Int) h2
      have hp : Poly.eval (bivEvalYPoly q e1) (u : Int) = 0 := by
        rw [eval_bivEvalYPoly, ← hv]; exact h1
      rcases (Bool.or_eq_true _ _).mp he2 with hnr | hm
      · exact polyNoNatRoot_sound _ hnr u hp
      · exact polyModUnsat_sound _ hm u hp

private def r28ExExEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let d1_01 := triSub (termToTriPoly (swapVar01Term2 a1)) (termToTriPoly (swapVar01Term2 b1))
  let d2_01 := triSub (termToTriPoly (swapVar01Term2 a2)) (termToTriPoly (swapVar01Term2 b2))
  let d1_02 := triSub (termToTriPoly (swapVar02Term2 a1)) (termToTriPoly (swapVar02Term2 b1))
  let d2_02 := triSub (termToTriPoly (swapVar02Term2 a2)) (termToTriPoly (swapVar02Term2 b2))
  let xSplit3 :=
    bivPairUnsatR28 (triEvalXConst 0 d1) (triEvalXConst 0 d2) &&
    bivPairUnsatR28 (triEvalXConst 1 d1) (triEvalXConst 1 d2) &&
    bivPairUnsatR28 (triEvalXConst 2 d1) (triEvalXConst 2 d2) &&
    (triNoZeroSign (triShiftX1 (triShiftX1 (triShiftX1 d1))) ||
     triNoZeroSign (triShiftX1 (triShiftX1 (triShiftX1 d2))))
  let y1Split3 :=
    bivPairUnsatR28 (triEvalY1Const 0 d1) (triEvalY1Const 0 d2) &&
    bivPairUnsatR28 (triEvalY1Const 1 d1) (triEvalY1Const 1 d2) &&
    bivPairUnsatR28 (triEvalY1Const 2 d1) (triEvalY1Const 2 d2) &&
    (triNoZeroSign (triShiftY1 (triShiftY1 (triShiftY1 d1))) ||
     triNoZeroSign (triShiftY1 (triShiftY1 (triShiftY1 d2))))
  if triElimZUnsat d1 d2 || triElimZUnsat d1_01 d2_01 || triElimZUnsat d1_02 d2_02 ||
     xSplit3 || y1Split3 then .unsat
  else .unknown

private theorem r28ExExEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r28ExExEqAndEq a1 b1 a2 b2).Holds (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) := by
  unfold r28ExExEqAndEq; dsimp only; split
  · rename_i h
    intro x ⟨y1, y2, h1, h2⟩
    have hz1 : triEval (triSub (termToTriPoly a1) (termToTriPoly b1)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h1]; exact Int.sub_self _
    have hz2 : triEval (triSub (termToTriPoly a2) (termToTriPoly b2)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h2]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp h with h1234 | hy1s
    · rcases (Bool.or_eq_true _ _).mp h1234 with h123 | hxs
      · rcases (Bool.or_eq_true _ _).mp h123 with h12 | he02
        · rcases (Bool.or_eq_true _ _).mp h12 with he0 | he01
          · exact triElimZUnsat_sound _ _ he0 x y1 y2 hz1 hz2
          · have hz1' : triEval (triSub (termToTriPoly (swapVar01Term2 a1)) (termToTriPoly (swapVar01Term2 b1))) (x : Int) (y2 : Int) (y1 : Int) = 0 := by
              rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar01Term2, eval_swapVar01Term2, h1]; exact Int.sub_self _
            have hz2' : triEval (triSub (termToTriPoly (swapVar01Term2 a2)) (termToTriPoly (swapVar01Term2 b2))) (x : Int) (y2 : Int) (y1 : Int) = 0 := by
              rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar01Term2, eval_swapVar01Term2, h2]; exact Int.sub_self _
            exact triElimZUnsat_sound _ _ he01 x y2 y1 hz1' hz2'
        · have hz1' : triEval (triSub (termToTriPoly (swapVar02Term2 a1)) (termToTriPoly (swapVar02Term2 b1))) (y2 : Int) (y1 : Int) (x : Int) = 0 := by
            rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar02Term2, eval_swapVar02Term2, h1]; exact Int.sub_self _
          have hz2' : triEval (triSub (termToTriPoly (swapVar02Term2 a2)) (termToTriPoly (swapVar02Term2 b2))) (y2 : Int) (y1 : Int) (x : Int) = 0 := by
            rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar02Term2, eval_swapVar02Term2, h2]; exact Int.sub_self _
          exact triElimZUnsat_sound _ _ he02 y2 y1 x hz1' hz2'
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hxs
        rcases hxs with ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩
        cases x with
        | zero => exact bivPairUnsatR28_sound _ _ hx0 y1 y2 (by rw [eval_triEvalXConst]; exact hz1) (by rw [eval_triEvalXConst]; exact hz2)
        | succ x1 => cases x1 with
          | zero => exact bivPairUnsatR28_sound _ _ hx1 y1 y2 (by rw [eval_triEvalXConst]; exact hz1) (by rw [eval_triEvalXConst]; exact hz2)
          | succ x2 => cases x2 with
            | zero => exact bivPairUnsatR28_sound _ _ hx2 y1 y2 (by rw [eval_triEvalXConst]; exact hz1) (by rw [eval_triEvalXConst]; exact hz2)
            | succ x3 =>
              have hc : ((x3 + 3 : Nat) : Int) = (x3 : Int) + 1 + 1 + 1 := by push_cast; ring
              rcases hx3 with hu1 | hu2
              · have h' := triNoZeroSign_sound _ hu1 x3 y1 y2
                rw [eval_triShiftX1, eval_triShiftX1, eval_triShiftX1] at h'
                rw [hc] at hz1; exact h' hz1
              · have h' := triNoZeroSign_sound _ hu2 x3 y1 y2
                rw [eval_triShiftX1, eval_triShiftX1, eval_triShiftX1] at h'
                rw [hc] at hz2; exact h' hz2
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hy1s
      rcases hy1s with ⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3⟩
      cases y1 with
      | zero => exact bivPairUnsatR28_sound _ _ hy0 x y2 (by rw [eval_triEvalY1Const]; exact hz1) (by rw [eval_triEvalY1Const]; exact hz2)
      | succ y1' => cases y1' with
        | zero => exact bivPairUnsatR28_sound _ _ hy1 x y2 (by rw [eval_triEvalY1Const]; exact hz1) (by rw [eval_triEvalY1Const]; exact hz2)
        | succ y1'' => cases y1'' with
          | zero => exact bivPairUnsatR28_sound _ _ hy2 x y2 (by rw [eval_triEvalY1Const]; exact hz1) (by rw [eval_triEvalY1Const]; exact hz2)
          | succ y1''' =>
            have hc : ((y1''' + 3 : Nat) : Int) = (y1''' : Int) + 1 + 1 + 1 := by push_cast; ring
            rcases hy3 with hu1 | hu2
            · have h' := triNoZeroSign_sound _ hu1 x y1''' y2
              rw [eval_triShiftY1, eval_triShiftY1, eval_triShiftY1] at h'
              rw [hc] at hz1; exact h' hz1
            · have h' := triNoZeroSign_sound _ hu2 x y1''' y2
              rw [eval_triShiftY1, eval_triShiftY1, eval_triShiftY1] at h'
              rw [hc] at hz2; exact h' hz2
  · trivial

/-- Extract `BivPoly` in `(x, y2)` from a `TriPoly` if it is independent of `y1`. -/
private def triIndepY1 : TriPoly → Option BivPoly
  | [] => some []
  | b :: rest =>
    match b with
    | [] => (triIndepY1 rest).map (fun r => [] :: r)
    | p :: br =>
      if bivIsZero br then (triIndepY1 rest).map (fun r => p :: r)
      else none

private theorem triIndepY1_sound (t : TriPoly) (b : BivPoly) (h : triIndepY1 t = some b)
    (x y1 y2 : Int) : triEval t x y1 y2 = BivPoly.eval b x y2 := by
  induction t generalizing b with
  | nil => simp [triIndepY1] at h; subst h; rfl
  | cons p rest ih =>
    simp only [triIndepY1] at h
    cases p with
    | nil =>
      cases hr : triIndepY1 rest with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h; cases h
        simp [triEval, BivPoly.eval, Poly.eval, ih r hr]
    | cons p0 pr =>
      dsimp only at h; split at h
      · rename_i hpr
        cases hr : triIndepY1 rest with
        | none => rw [hr] at h; cases h
        | some r =>
          rw [hr] at h; cases h
          have hpr0 : BivPoly.eval pr x y1 = 0 := bivIsZero_sound pr hpr x y1
          simp [triEval, BivPoly.eval, hpr0, ih r hr]
      · cases h

private def bivAllNonNegR28 (b : BivPoly) : Bool :=
  b.all (fun p => p.all (fun c => decide (0 ≤ c)))

private theorem bivAllNonNegR28_sound (b : BivPoly) (h : bivAllNonNegR28 b = true)
    (x y : Nat) : 0 ≤ BivPoly.eval b (x : Int) (y : Int) := by
  have poly_nn : ∀ (p : Poly), p.all (fun c => decide (0 ≤ c)) = true →
      0 ≤ Poly.eval p (x : Int) := by
    intro p hp
    induction p with
    | nil => simp [Poly.eval]
    | cons c r ihr =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hr := ihr hp.2
      simp only [Poly.eval]
      have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
      nlinarith
  induction b with
  | nil => simp [BivPoly.eval]
  | cons p r ihr =>
    simp only [bivAllNonNegR28, List.all_cons, Bool.and_eq_true] at h
    have hp := poly_nn p h.1
    have hr := ihr h.2
    simp only [BivPoly.eval]
    have hy0 : (0 : Int) ≤ (y : Int) := Int.natCast_nonneg y
    nlinarith

private def bivPosAllR28 : BivPoly → Bool
  | [] => false
  | p0 :: rest =>
    (match p0 with
     | [] => false
     | c0 :: pr => decide (0 < c0) && pr.all (fun c => decide (0 ≤ c))) &&
    bivAllNonNegR28 rest

private theorem bivPosAllR28_sound (b : BivPoly) (h : bivPosAllR28 b = true) (x y : Nat) :
    0 < BivPoly.eval b (x : Int) (y : Int) := by
  cases b with
  | nil => cases h
  | cons p0 rest =>
    simp only [bivPosAllR28, Bool.and_eq_true] at h
    have hr := bivAllNonNegR28_sound rest h.2 x y
    cases p0 with
    | nil => cases h.1
    | cons c0 pr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hpr : ∀ (q : Poly), q.all (fun c => decide (0 ≤ c)) = true → 0 ≤ Poly.eval q (x : Int) := by
        intro q hq; induction q with
        | nil => simp [Poly.eval]
        | cons c r ihr =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
          have hr' := ihr hq.2; simp only [Poly.eval]
          have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
          nlinarith
      have hpr0 := hpr pr h.1.2
      simp only [BivPoly.eval, Poly.eval]
      have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
      have hy0 : (0 : Int) ≤ (y : Int) := Int.natCast_nonneg y
      nlinarith

private def bivStrictMonoY (b : BivPoly) : Bool :=
  let diff := BivPoly.sub (bivShiftY1 b) b
  bivPosAllR28 diff || bivPosAllR28 (BivPoly.neg diff)

private theorem bivStrictMonoY_inj (b : BivPoly) (h : bivStrictMonoY b = true)
    (x y1 y2 : Nat) (heq : BivPoly.eval b (x : Int) (y1 : Int) = BivPoly.eval b (x : Int) (y2 : Int)) :
    y1 = y2 := by
  unfold bivStrictMonoY at h
  rcases (Bool.or_eq_true _ _).mp h with hpos | hneg
  · have hstep : ∀ y : Nat, BivPoly.eval b (x : Int) (y : Int) < BivPoly.eval b (x : Int) ((y + 1 : Nat) : Int) := by
      intro y
      have hp := bivPosAllR28_sound _ hpos x y
      rw [BivPoly.eval_sub, eval_bivShiftY1] at hp
      have hc : ((y + 1 : Nat) : Int) = (y : Int) + 1 := by push_cast; ring
      rw [hc]; linarith
    have hlt : ∀ a b' : Nat, a < b' → BivPoly.eval b (x : Int) (a : Int) < BivPoly.eval b (x : Int) (b' : Int) := by
      intro a b' hab
      induction b' with
      | zero => omega
      | succ k ihk =>
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt'
        · exact hstep a
        · exact lt_trans (ihk hlt') (hstep k)
    rcases Nat.lt_trichotomy y1 y2 with h1 | h1 | h1
    · exact absurd heq (ne_of_lt (hlt y1 y2 h1))
    · exact h1
    · exact absurd heq.symm (ne_of_lt (hlt y2 y1 h1))
  · have hstep : ∀ y : Nat, BivPoly.eval b (x : Int) ((y + 1 : Nat) : Int) < BivPoly.eval b (x : Int) (y : Int) := by
      intro y
      have hp := bivPosAllR28_sound _ hneg x y
      rw [BivPoly.eval_neg, BivPoly.eval_sub, eval_bivShiftY1] at hp
      have hc : ((y + 1 : Nat) : Int) = (y : Int) + 1 := by push_cast; ring
      rw [hc]; linarith
    have hlt : ∀ a b' : Nat, a < b' → BivPoly.eval b (x : Int) (b' : Int) < BivPoly.eval b (x : Int) (a : Int) := by
      intro a b' hab
      induction b' with
      | zero => omega
      | succ k ihk =>
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt'
        · exact hstep a
        · exact lt_trans (hstep k) (ihk hlt')
    rcases Nat.lt_trichotomy y1 y2 with h1 | h1 | h1
    · exact absurd heq.symm (ne_of_lt (hlt y1 y2 h1))
    · exact h1
    · exact absurd heq (ne_of_lt (hlt y2 y1 h1))

private def r28NotExNotExUniqCheck (a1 b1 a2 b2 : Term 2) : Bool :=
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let d1_01 := triSub (termToTriPoly (swapVar01Term2 a1)) (termToTriPoly (swapVar01Term2 b1))
  match triIndepY1 d2, triUnitLinSolBiv d1_01 with
  | some b2, some q => bivStrictMonoY b2 && bivAllNonNegR28 q
  | _, _ => false

private def r28NotExNotExNotEqAndEqCore (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  if r28NotExNotExUniqCheck a1 b1 a2 b2 then .unsat
  else
    match findNatOpt 5 (fun x =>
      let e1 := triEvalXConst (x : Int) d1
      let e2 := triEvalXConst (x : Int) d2
      match bivUnitLinSolPoly e2 with
      | some q => polyNonNegNat q && polyNoNatRoot (bivEvalYPoly q e1)
      | none => false) with
    | some x => .witness x
    | none => .unknown

private theorem r28NotExNotExNotEqAndEqCore_sound (a1 b1 a2 b2 : Term 2) :
    (r28NotExNotExNotEqAndEqCore a1 b1 a2 b2).Holds
      (.not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))))) := by
  unfold r28NotExNotExNotEqAndEqCore; dsimp only; split
  · rename_i hu
    unfold r28NotExNotExUniqCheck at hu; dsimp only at hu
    cases hb2 : triIndepY1 (triSub (termToTriPoly a2) (termToTriPoly b2)) with
    | none => rw [hb2] at hu; cases hu
    | some b2p =>
      cases hq : triUnitLinSolBiv (triSub (termToTriPoly (swapVar01Term2 a1)) (termToTriPoly (swapVar01Term2 b1))) with
      | none => rw [hb2, hq] at hu; cases hu
      | some q =>
        rw [hb2, hq] at hu
        rcases (Bool.and_eq_true _ _).mp hu with ⟨hmono, hnn⟩
        intro x hno
        have hall : ∀ y1 : Nat, ∃ y2 : Nat,
            a1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
              b1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ∧
            a2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
              b2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
          intro y1; by_contra hne; exact hno ⟨y1, hne⟩
        obtain ⟨y20, _, heq0⟩ := hall 0
        have hqnn := bivAllNonNegR28_sound q hnn x y20
        set y1v : Nat := (BivPoly.eval q (x : Int) (y20 : Int)).toNat
        have hy1v : (y1v : Int) = BivPoly.eval q (x : Int) (y20 : Int) := Int.toNat_of_nonneg hqnn
        obtain ⟨y21, hne1, heq1⟩ := hall y1v
        have hb0 : BivPoly.eval b2p (x : Int) (y20 : Int) = 0 := by
          rw [← triIndepY1_sound _ b2p hb2 (x : Int) ((0 : Nat) : Int) (y20 : Int),
              triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq0]; exact Int.sub_self _
        have hb1 : BivPoly.eval b2p (x : Int) (y21 : Int) = 0 := by
          rw [← triIndepY1_sound _ b2p hb2 (x : Int) (y1v : Int) (y21 : Int),
              triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq1]; exact Int.sub_self _
        have hy2eq : y20 = y21 := bivStrictMonoY_inj b2p hmono x y20 y21 (hb0.trans hb1.symm)
        subst hy2eq
        have hd10 := (triUnitLinSolBiv_iff _ q hq (x : Int) (y20 : Int) (y1v : Int)).mpr hy1v
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar01Term2, eval_swapVar01Term2] at hd10
        exact hne1 (Int.ofNat.inj (Int.sub_eq_zero.mp hd10))
  · cases hf : findNatOpt 5 (fun x =>
      match bivUnitLinSolPoly (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2))) with
      | some q => polyNonNegNat q && polyNoNatRoot (bivEvalYPoly q (triEvalXConst (x : Int) (triSub (termToTriPoly a1) (termToTriPoly b1))))
      | none => false) with
    | none => trivial
    | some x =>
      have hx := findNatOpt_sound _ _ hf
      intro ⟨y1, hno⟩
      cases hq : bivUnitLinSolPoly (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2))) with
      | none => rw [hq] at hx; cases hx
      | some q =>
        rw [hq] at hx
        rcases (Bool.and_eq_true _ _).mp hx with ⟨hnn, hnr⟩
        have hqnn := polyNonNegNat_sound q hnn y1
        set y2 : Nat := (Poly.eval q (y1 : Int)).toNat
        have hy2 : (y2 : Int) = Poly.eval q (y1 : Int) := Int.toNat_of_nonneg hqnn
        have heq2 : a2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
                    b2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
          have hz2 : BivPoly.eval (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2))) (y1 : Int) (y2 : Int) = 0 := by
            revert hq; generalize triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2)) = e
            intro hq
            cases e with
            | nil => cases hq
            | cons c0 r0 => cases r0 with
              | nil => cases hq
              | cons c1 rest =>
                simp only [bivUnitLinSolPoly] at hq; split at hq
                · cases hq
                · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
                  have hrest0 := bivIsZero_sound rest hrest (y1 : Int) (y2 : Int)
                  cases ht : Poly.trim c1 with
                  | nil => rw [ht] at hq; cases hq
                  | cons s sr =>
                    rw [ht] at hq; cases sr with
                    | cons _ _ => simp at hq
                    | nil =>
                      have hc1 : Poly.eval c1 (y1 : Int) = s := by rw [← Poly.eval_trim, ht]; simp [Poly.eval]
                      match s with
                      | 1 => cases hq; simp only [BivPoly.eval, hrest0, hc1, mul_zero, add_zero]; rw [hy2, Poly.eval_neg]; ring
                      | -1 => cases hq; simp only [BivPoly.eval, hrest0, hc1, mul_zero, add_zero]; rw [hy2]; ring
                      | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases hq
          rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hz2
          exact Int.ofNat.inj (Int.sub_eq_zero.mp hz2)
        have hne1 : a1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ≠
                    b1.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
          intro heq1
          have hz1 : Poly.eval (bivEvalYPoly q (triEvalXConst (x : Int) (triSub (termToTriPoly a1) (termToTriPoly b1)))) (y1 : Int) = 0 := by
            rw [eval_bivEvalYPoly, ← hy2, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq1]
            exact Int.sub_self _
          exact polyNoNatRoot_sound _ hnr y1 hz1
        exact hno ⟨y2, hne1, heq2⟩

private theorem r28NotExNotExEqAndNotEq_sound (a2 b2 a1 b1 : Term 2) :
    (r28NotExNotExNotEqAndEqCore a1 b1 a2 b2).Holds
      (.not (.ex (.not (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))))) := by
  have heq : ∀ m, Sat (.not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))))) m ↔
      Sat (.not (.ex (.not (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))))) m := by
    intro m; simp [Sat, Formula.eval, and_comm]
  exact verdict_holds_of_equiv heq (r28NotExNotExNotEqAndEqCore_sound a1 b1 a2 b2)

/-- Check `∀ u : Nat, ∃ v : Nat, BivPoly.eval b u v = 0`. -/
private def polyAlwaysEven (p : Poly) : Bool :=
  (Poly.eval p 0) % 2 == 0 && (Poly.eval p 1) % 2 == 0

private theorem polyAlwaysEven_sound (p : Poly) (h : polyAlwaysEven p = true) (u : Nat) :
    (Poly.eval p (u : Int)) % 2 = 0 := by
  unfold polyAlwaysEven at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h0, h1⟩
  simp only [beq_iff_eq] at h0 h1
  have hmod : ∀ (q : Poly) (a b : Int), a % 2 = b % 2 → Poly.eval q a % 2 = Poly.eval q b % 2 := by
    intro q a b hab
    induction q with
    | nil => rfl
    | cons c r ihr =>
      simp only [Poly.eval]
      rw [Int.add_emod, Int.mul_emod, hab, ihr, ← Int.mul_emod, ← Int.add_emod]
  have hu : (u : Int) % 2 = 0 ∨ (u : Int) % 2 = 1 := by omega
  rcases hu with hev | hodd
  · rw [hmod p (u : Int) 0 (by omega)]; exact h0
  · rw [hmod p (u : Int) 1 (by omega)]; exact h1

private def bivAllUExVCore (b : BivPoly) : Bool :=
  -- 1. Linear in v: c0 + c1 * v = 0 with c1 = ±1 or ±2
  (match b with
   | c0 :: c1 :: rest =>
     if !bivIsZero rest then false
     else match Poly.trim c1 with
       | [1] => polyNonNegNat (Poly.neg c0)
       | [-1] => polyNonNegNat c0
       | [2] => polyNonNegNat (Poly.neg c0) && polyAlwaysEven (Poly.neg c0)
       | [-2] => polyNonNegNat c0 && polyAlwaysEven c0
       | _ => false
   | _ => false) ||
  -- 2. Constant v ∈ 0..3 or v = u or v = u + 1 or v = u + 2 works identically
  ([0, 1, 2, 3] : List Nat).any (fun v => polyIsZeroR28 (bivEvalY (v : Int) b)) ||
  polyIsZeroR28 (bivEvalYPoly [0, 1] b) ||
  polyIsZeroR28 (bivEvalYPoly [1, 1] b) ||
  polyIsZeroR28 (bivEvalYPoly [2, 1] b)

private theorem bivAllUExVCore_sound (b : BivPoly) (h : bivAllUExVCore b = true) (u : Nat) :
    ∃ v : Nat, BivPoly.eval b (u : Int) (v : Int) = 0 := by
  unfold bivAllUExVCore at h
  rcases (Bool.or_eq_true _ _).mp h with h1234 | hv2
  · rcases (Bool.or_eq_true _ _).mp h1234 with h123 | hv1
    · rcases (Bool.or_eq_true _ _).mp h123 with h12 | hv0
      · rcases (Bool.or_eq_true _ _).mp h12 with hlin | hconst
        · cases b with
          | nil => cases hlin
          | cons c0 r0 => cases r0 with
            | nil => cases hlin
            | cons c1 rest =>
              dsimp only at hlin; split at hlin
              · cases hlin
              · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
                cases ht : Poly.trim c1 with
                | nil => rw [ht] at hlin; cases hlin
                | cons s sr =>
                  rw [ht] at hlin; cases sr with
                  | cons _ _ => simp at hlin
                  | nil =>
                    have hc1 : Poly.eval c1 (u : Int) = s := by rw [← Poly.eval_trim, ht]; simp [Poly.eval]
                    match s with
                    | Int.ofNat 1 =>
                      have hc1' : Poly.eval c1 (u : Int) = 1 := hc1
                      have hnn := polyNonNegNat_sound _ hlin u
                      set v : Nat := (Poly.eval (Poly.neg c0) (u : Int)).toNat
                      refine ⟨v, ?_⟩
                      have hv : (v : Int) = Poly.eval (Poly.neg c0) (u : Int) := Int.toNat_of_nonneg hnn
                      have hr0 := bivIsZero_sound rest hrest (u : Int) (v : Int)
                      simp only [BivPoly.eval, hr0, hc1', mul_zero, add_zero]
                      rw [hv, Poly.eval_neg]; ring
                    | Int.negSucc 0 =>
                      have hc1' : Poly.eval c1 (u : Int) = -1 := hc1
                      have hnn := polyNonNegNat_sound _ hlin u
                      set v : Nat := (Poly.eval c0 (u : Int)).toNat
                      refine ⟨v, ?_⟩
                      have hv : (v : Int) = Poly.eval c0 (u : Int) := Int.toNat_of_nonneg hnn
                      have hr0 := bivIsZero_sound rest hrest (u : Int) (v : Int)
                      simp only [BivPoly.eval, hr0, hc1', mul_zero, add_zero]
                      rw [hv]; ring
                    | Int.ofNat 2 =>
                      have hc1' : Poly.eval c1 (u : Int) = 2 := hc1
                      rcases (Bool.and_eq_true _ _).mp hlin with ⟨hnn, hev⟩
                      have hnn' := polyNonNegNat_sound _ hnn u
                      have hev' := polyAlwaysEven_sound _ hev u
                      set v : Nat := (Poly.eval (Poly.neg c0) (u : Int) / 2).toNat
                      refine ⟨v, ?_⟩
                      have hdiv : 2 * (v : Int) = Poly.eval (Poly.neg c0) (u : Int) := by
                        have hnn2 : 0 ≤ Poly.eval (Poly.neg c0) (u : Int) / 2 := by omega
                        change 2 * ((Poly.eval (Poly.neg c0) (u : Int) / 2).toNat : Int) = _
                        rw [Int.toNat_of_nonneg hnn2]; omega
                      have hr0 := bivIsZero_sound rest hrest (u : Int) (v : Int)
                      simp only [BivPoly.eval, hr0, hc1', mul_zero, add_zero]
                      rw [Poly.eval_neg] at hdiv; linarith
                    | Int.negSucc 1 =>
                      have hc1' : Poly.eval c1 (u : Int) = -2 := hc1
                      rcases (Bool.and_eq_true _ _).mp hlin with ⟨hnn, hev⟩
                      have hnn' := polyNonNegNat_sound _ hnn u
                      have hev' := polyAlwaysEven_sound _ hev u
                      set v : Nat := (Poly.eval c0 (u : Int) / 2).toNat
                      refine ⟨v, ?_⟩
                      have hdiv : 2 * (v : Int) = Poly.eval c0 (u : Int) := by
                        have hnn2 : 0 ≤ Poly.eval c0 (u : Int) / 2 := by omega
                        change 2 * ((Poly.eval c0 (u : Int) / 2).toNat : Int) = _
                        rw [Int.toNat_of_nonneg hnn2]; omega
                      have hr0 := bivIsZero_sound rest hrest (u : Int) (v : Int)
                      simp only [BivPoly.eval, hr0, hc1', mul_zero, add_zero]; linarith
                    | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc (_ + 2) => cases hlin
        · rw [List.any_eq_true] at hconst
          obtain ⟨v, _, hvz⟩ := hconst
          refine ⟨v, ?_⟩
          have hz := polyIsZeroR28_sound _ hvz (u : Int)
          rw [eval_bivEvalY] at hz; exact hz
      · refine ⟨u, ?_⟩
        have hz := polyIsZeroR28_sound _ hv0 (u : Int)
        rw [eval_bivEvalYPoly] at hz; simpa [Poly.eval] using hz
    · refine ⟨u + 1, ?_⟩
      have hz := polyIsZeroR28_sound _ hv1 (u : Int)
      rw [eval_bivEvalYPoly] at hz
      have hc : ((u + 1 : Nat) : Int) = 1 + (u : Int) * (1 + (u : Int) * 0) := by push_cast; ring
      rw [hc]; simpa [Poly.eval] using hz
  · refine ⟨u + 2, ?_⟩
    have hz := polyIsZeroR28_sound _ hv2 (u : Int)
    rw [eval_bivEvalYPoly] at hz
    have hc : ((u + 2 : Nat) : Int) = 2 + (u : Int) * (1 + (u : Int) * 0) := by push_cast; ring
    rw [hc]; simpa [Poly.eval] using hz

private def bivAllUExV (b : BivPoly) : Bool :=
  bivAllUExVCore b ||
  ((findNatOpt 4 (fun v => decide (BivPoly.eval b 0 (v : Int) == 0))).isSome &&
   bivAllUExVCore (bivShiftX1 b)) ||
  ((findNatOpt 4 (fun v => decide (BivPoly.eval b 0 (v : Int) == 0))).isSome &&
   (findNatOpt 4 (fun v => decide (BivPoly.eval b 1 (v : Int) == 0))).isSome &&
   bivAllUExVCore (bivShiftX1 (bivShiftX1 b)))

private theorem bivAllUExV_sound (b : BivPoly) (h : bivAllUExV b = true) (u : Nat) :
    ∃ v : Nat, BivPoly.eval b (u : Int) (v : Int) = 0 := by
  unfold bivAllUExV at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (hc | ⟨h0, h1⟩) | ⟨⟨h0, h1⟩, h2⟩
  · exact bivAllUExVCore_sound b hc u
  · cases u with
    | zero =>
      cases hf : findNatOpt 4 (fun v => decide (BivPoly.eval b 0 (v : Int) == 0)) with
      | none => rw [hf] at h0; cases h0
      | some v =>
        have hv := findNatOpt_sound _ _ hf
        simp only [decide_eq_true_eq, beq_iff_eq] at hv
        exact ⟨v, hv⟩
    | succ u' =>
      obtain ⟨v, hv⟩ := bivAllUExVCore_sound _ h1 u'
      rw [eval_bivShiftX1] at hv
      have hc : ((u' + 1 : Nat) : Int) = (u' : Int) + 1 := by push_cast; ring
      exact ⟨v, by rw [hc]; exact hv⟩
  · cases u with
    | zero =>
      cases hf : findNatOpt 4 (fun v => decide (BivPoly.eval b 0 (v : Int) == 0)) with
      | none => rw [hf] at h0; cases h0
      | some v =>
        have hv := findNatOpt_sound _ _ hf
        simp only [decide_eq_true_eq, beq_iff_eq] at hv
        exact ⟨v, hv⟩
    | succ u' => cases u' with
      | zero =>
        cases hf : findNatOpt 4 (fun v => decide (BivPoly.eval b 1 (v : Int) == 0)) with
        | none => rw [hf] at h1; cases h1
        | some v =>
          have hv := findNatOpt_sound _ _ hf
          simp only [decide_eq_true_eq, beq_iff_eq] at hv
          exact ⟨v, hv⟩
      | succ u'' =>
        obtain ⟨v, hv⟩ := bivAllUExVCore_sound _ h2 u''
        rw [eval_bivShiftX1, eval_bivShiftX1] at hv
        have hc : ((u'' + 2 : Nat) : Int) = (u'' : Int) + 1 + 1 := by push_cast; ring
        exact ⟨v, by rw [hc]; exact hv⟩

/-- Substitute `x := p(y1)` into a `TriPoly` in `(x, y1, y2)` to get a `BivPoly` in `(y1, y2)`. -/
private def polyEvalPolyR28 (q : Poly) : Poly → Poly
  | [] => []
  | c :: rest => Poly.add [c] (Poly.mul q (polyEvalPolyR28 q rest))

private theorem eval_polyEvalPolyR28 (q p : Poly) (y : Int) :
    Poly.eval (polyEvalPolyR28 q p) y = Poly.eval p (Poly.eval q y) := by
  induction p with
  | nil => rfl
  | cons c r ih =>
    simp [polyEvalPolyR28, Poly.eval, Poly.eval_add, Poly.eval_mul, ih]

private def bivEvalXPolyR28 (q : Poly) : BivPoly → Poly
  | [] => []
  | p :: rest => Poly.add (polyEvalPolyR28 q p) (Poly.mul [0, 1] (bivEvalXPolyR28 q rest))

private theorem eval_bivEvalXPolyR28 (q : Poly) (b : BivPoly) (y : Int) :
    Poly.eval (bivEvalXPolyR28 q b) y = BivPoly.eval b (Poly.eval q y) y := by
  induction b with
  | nil => rfl
  | cons p r ih =>
    simp [bivEvalXPolyR28, BivPoly.eval, Poly.eval_add, Poly.eval_mul, eval_polyEvalPolyR28, ih, Poly.eval]

private def triEvalXPolyR28 (q : Poly) : TriPoly → BivPoly
  | [] => []
  | b :: rest => bivEvalXPolyR28 q b :: triEvalXPolyR28 q rest

private theorem eval_triEvalXPolyR28 (q : Poly) (t : TriPoly) (y1 y2 : Int) :
    BivPoly.eval (triEvalXPolyR28 q t) y1 y2 = triEval t (Poly.eval q y1) y1 y2 := by
  induction t with
  | nil => rfl
  | cons b r ih =>
    simp [triEvalXPolyR28, BivPoly.eval, triEval, eval_bivEvalXPolyR28, ih]

/-- Transpose a `BivPoly` in `(x, y)` to `(y, x)` via `Term 1`? Even simpler: swap `var 0` and `var 1` in `Term 1`! -/
private def swapVar01Term1 : Term 1 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨1, by decide⟩
  | .var ⟨1, _⟩ => .var ⟨0, by decide⟩
  | .succ t => .succ (swapVar01Term1 t)
  | .add a b => .add (swapVar01Term1 a) (swapVar01Term1 b)
  | .mul a b => .mul (swapVar01Term1 a) (swapVar01Term1 b)

private theorem eval_swapVar01Term1 (t : Term 1) (x y1 : Nat) :
    (swapVar01Term1 t).eval (extendEnv x (fun _ => y1)) =
    t.eval (extendEnv y1 (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 | 1 => rfl
  | succ t ih => simp [swapVar01Term1, Term.eval, ih]
  | add a b iha ihb => simp [swapVar01Term1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [swapVar01Term1, Term.eval, iha, ihb]

/-- `∃y1. (a1 = b1 ∧ ¬∃y2. a2 = b2)` → `.unsat` if `a1 = b1` implies `∃y2. a2 = b2`. -/
private def r28ExEqAndNotExEqCheck (a1 b1 : Term 1) (a2 b2 : Term 2) : Bool :=
  let c := BivPoly.sub a1.toBivPoly b1.toBivPoly
  let cSw := BivPoly.sub (swapVar01Term1 a1).toBivPoly (swapVar01Term1 b1).toBivPoly
  let d := triSub (termToTriPoly a2) (termToTriPoly b2)
  let byX :=
    match bivUnitLinSolPoly cSw with
    | some p => bivAllUExV (triEvalXPolyR28 p d)
    | none => false
  let byXShift :=
    polyNoNatRoot (bivEvalY 0 c) &&
    match bivUnitLinSolPoly (bivShiftX1 cSw) with
    | some p => bivAllUExV (triEvalXPolyR28 p (triShiftY1 d))
    | none => false
  let byY1 :=
    match bivUnitLinSolPoly c with
    | some p => bivAllUExV (triEvalY1Poly p d)
    | none => false
  let byZeroProd :=
    bivUnsatAll (bivShiftX1 (bivShiftY1 c)) &&
    bivAllUExV (triEvalXConst 0 d) &&
    bivAllUExV (triEvalY1Const 0 d)
  byX || byXShift || byY1 || byZeroProd

private def r28ExEqAndNotExEq (a1 b1 : Term 1) (a2 b2 : Term 2) : Verdict :=
  if r28ExEqAndNotExEqCheck a1 b1 a2 b2 then .unsat else .unknown

private theorem r28ExEqAndNotExEq_sound (a1 b1 : Term 1) (a2 b2 : Term 2) :
    (r28ExEqAndNotExEq a1 b1 a2 b2).Holds (.ex (.and (.eq a1 b1) (.not (.ex (.eq a2 b2))))) := by
  unfold r28ExEqAndNotExEq; split
  · rename_i h
    unfold r28ExEqAndNotExEqCheck at h; dsimp only at h
    intro x ⟨y1, heq1, hno2⟩
    have hc0 : BivPoly.eval (BivPoly.sub a1.toBivPoly b1.toBivPoly) (x : Int) (y1 : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq1]; exact Int.sub_self _
    have hcSw0 : BivPoly.eval (BivPoly.sub (swapVar01Term1 a1).toBivPoly (swapVar01Term1 b1).toBivPoly) (y1 : Int) (x : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_swapVar01Term1, eval_swapVar01Term1, heq1]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp h with h123 | hzp
    · rcases (Bool.or_eq_true _ _).mp h123 with h12 | hy1
      · rcases (Bool.or_eq_true _ _).mp h12 with hx | hxs
        · cases hp : bivUnitLinSolPoly (BivPoly.sub (swapVar01Term1 a1).toBivPoly (swapVar01Term1 b1).toBivPoly) with
          | none => rw [hp] at hx; cases hx
          | some p =>
            rw [hp] at hx
            have hxp := bivUnitLinSolPoly_sound _ p hp (y1 : Int) (x : Int) hcSw0
            obtain ⟨y2, hy2⟩ := bivAllUExV_sound _ hx y1
            rw [eval_triEvalXPolyR28, ← hxp, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
            exact hno2 ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
        · rcases (Bool.and_eq_true _ _).mp hxs with ⟨hy10, hxs'⟩
          cases y1 with
          | zero => exact polyNoNatRoot_sound _ hy10 x (by rw [eval_bivEvalY]; exact hc0)
          | succ y1' =>
            cases hp : bivUnitLinSolPoly (bivShiftX1 (BivPoly.sub (swapVar01Term1 a1).toBivPoly (swapVar01Term1 b1).toBivPoly)) with
            | none => rw [hp] at hxs'; cases hxs'
            | some p =>
              rw [hp] at hxs'
              have hc : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
              have hsw : BivPoly.eval (bivShiftX1 (BivPoly.sub (swapVar01Term1 a1).toBivPoly (swapVar01Term1 b1).toBivPoly)) (y1' : Int) (x : Int) = 0 := by
                rw [eval_bivShiftX1, ← hc]; exact hcSw0
              have hxp := bivUnitLinSolPoly_sound _ p hp (y1' : Int) (x : Int) hsw
              obtain ⟨y2, hy2⟩ := bivAllUExV_sound _ hxs' y1'
              rw [eval_triEvalXPolyR28, ← hxp, eval_triShiftY1, ← hc, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
              exact hno2 ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      · cases hp : bivUnitLinSolPoly (BivPoly.sub a1.toBivPoly b1.toBivPoly) with
        | none => rw [hp] at hy1; cases hy1
        | some p =>
          rw [hp] at hy1
          have hy1p := bivUnitLinSolPoly_sound _ p hp (x : Int) (y1 : Int) hc0
          obtain ⟨y2, hy2⟩ := bivAllUExV_sound _ hy1 x
          rw [eval_triEvalY1Poly, ← hy1p, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
          exact hno2 ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
    · rcases (Bool.and_eq_true _ _).mp hzp with ⟨h12, hy0⟩
      rcases (Bool.and_eq_true _ _).mp h12 with ⟨hpos, hx0⟩
      cases x with
      | zero =>
        obtain ⟨y2, hy2⟩ := bivAllUExV_sound _ hx0 y1
        rw [eval_triEvalXConst, triEval_sub] at hy2
        have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
        rw [h0, eval_termToTriPoly, eval_termToTriPoly] at hy2
        exact hno2 ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      | succ x' => cases y1 with
        | zero =>
          obtain ⟨y2, hy2⟩ := bivAllUExV_sound _ hy0 (x' + 1)
          rw [eval_triEvalY1Const, triEval_sub] at hy2
          have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
          rw [h0, eval_termToTriPoly, eval_termToTriPoly] at hy2
          exact hno2 ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
        | succ y1' =>
          have h' := bivUnsatAll_sound _ hpos x' y1'
          rw [eval_bivShiftX1, eval_bivShiftY1] at h'
          have hx1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
          have hy1c : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
          rw [hx1, hy1c] at hc0; exact h' hc0
  · trivial

/-- `¬∃y1 ¬∃y2. a = b` (`∃x ∀y1 ∃y2. a = b`) gap argument:
    if `a - b = P(y2) - (c0(x) + y1 * c1(x))` with `P(n) ≥ 0`, `P(n+1) - P(n) ≥ 2n + 1`,
    `c0(x) ≥ 0`, `c1(x) ≥ 1`, then for `n = c0(x) + c1(x) + 1`, `P(n) < c0(x) + y1*c1(x) < P(n+1)`
    has no `y2` solution → `.unsat`. -/
private def polyShiftOneR28 (p : Poly) : Poly :=
  polyEvalPolyR28 [1, 1] p

private theorem eval_polyShiftOneR28 (p : Poly) (y : Int) :
    Poly.eval (polyShiftOneR28 p) y = Poly.eval p (y + 1) := by
  unfold polyShiftOneR28
  rw [eval_polyEvalPolyR28]
  have h : Poly.eval [1, 1] y = y + 1 := by simp [Poly.eval]; ring
  rw [h]

private def triExtractPurePoly : TriPoly → Option Poly
  | [] => some []
  | b :: rest =>
    match b with
    | [] => (triExtractPurePoly rest).map (0 :: ·)
    | p :: br =>
      if !bivIsZero br then none
      else match Poly.trim p with
        | [] => (triExtractPurePoly rest).map (0 :: ·)
        | [c] => (triExtractPurePoly rest).map (c :: ·)
        | _ => none

private theorem triExtractPurePoly_sound (t : TriPoly) (p : Poly) (h : triExtractPurePoly t = some p)
    (x y1 y2 : Int) : triEval t x y1 y2 = Poly.eval p y2 := by
  induction t generalizing p with
  | nil => simp [triExtractPurePoly] at h; subst h; rfl
  | cons b rest ih =>
    simp only [triExtractPurePoly] at h
    cases b with
    | nil =>
      cases hr : triExtractPurePoly rest with
      | none => rw [hr] at h; cases h
      | some r => rw [hr] at h; cases h; simp [triEval, BivPoly.eval, Poly.eval, ih r hr]
    | cons p0 br =>
      dsimp only at h; split at h
      · cases h
      · rename_i hbr; simp only [Bool.not_eq_true', Bool.not_eq_false] at hbr
        have hbr0 := bivIsZero_sound br hbr x y1
        cases ht : Poly.trim p0 with
        | nil =>
          rw [ht] at h
          cases hr : triExtractPurePoly rest with
          | none => rw [hr] at h; cases h
          | some r =>
            rw [hr] at h; cases h
            have hp0 : Poly.eval p0 x = 0 := by rw [← Poly.eval_trim, ht]; rfl
            simp [triEval, BivPoly.eval, Poly.eval, hp0, hbr0, ih r hr]
        | cons c cr =>
          rw [ht] at h; cases cr with
          | cons _ _ => simp at h
          | nil =>
            cases hr : triExtractPurePoly rest with
            | none => rw [hr] at h; cases h
            | some r =>
              rw [hr] at h; cases h
              have hp0 : Poly.eval p0 x = c := by rw [← Poly.eval_trim, ht]; simp [Poly.eval]
              simp [triEval, BivPoly.eval, Poly.eval, hp0, hbr0, ih r hr]

private def polyAllPosR28 (p : Poly) : Bool :=
  match p with
  | [] => false
  | c0 :: rest => decide (0 < c0) && rest.all (fun c => decide (0 ≤ c))

private theorem polyAllPosR28_sound (p : Poly) (h : polyAllPosR28 p = true) (x : Nat) :
    0 < Poly.eval p (x : Int) := by
  cases p with
  | nil => cases h
  | cons c0 rest =>
    simp only [polyAllPosR28, Bool.and_eq_true, decide_eq_true_eq] at h
    have hnn : ∀ (q : Poly), q.all (fun c => decide (0 ≤ c)) = true → 0 ≤ Poly.eval q (x : Int) := by
      intro q hq; induction q with
      | nil => simp [Poly.eval]
      | cons c r ihr =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
        have hr := ihr hq.2; simp only [Poly.eval]
        have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
        nlinarith
    have hr := hnn rest h.2
    simp only [Poly.eval]
    have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
    nlinarith

private def r28CheckGapTri (d : TriPoly) : Bool :=
  -- `d = c0(x, y1) + y2 * P_tail(y2)` where `c0 = [a0(x), a1(x)]` with `-a0(x) ≥ 0` and `-a1(x) ≥ 1`,
  -- and `P(y2) = 0 + y2 * P_tail(y2)` satisfies `P(n+1) - P(n) ≥ 2n + 1`!
  -- Also allow constant `k ≥ 0` in `P(0) = k` by absorbing `k` into `a0(x)`? Better: split `a0(x) = k - c0(x)`
  -- when `a0(x)` is `c0_neg` with `polyNonNegNat (Poly.neg a0)` (so `c0(x) = -a0(x) ≥ 0`)
  -- OR `a0 = [k]` with `k ≥ 0` (so `P(0) = k ≥ 0`, `c0 = 0`)!
  match d with
  | b0 :: rest =>
    match triExtractPurePoly rest with
    | none => false
    | some pTail =>
      let p : Poly := 0 :: pTail
      let diff := Poly.sub (polyShiftOneR28 p) p
      let gapOk := polyNonNegNat (Poly.sub diff [1, 2])
      if !gapOk then false
      else match b0 with
        | a0 :: a1 :: bRest =>
          bivIsZero bRest && polyAllPosR28 (Poly.neg a1) &&
          (polyNonNegNat (Poly.neg a0) || polyNonNegNat a0)
        | _ => false
  | _ => false

private theorem r28CheckGapTri_sound (d : TriPoly) (h : r28CheckGapTri d = true)
    (x : Nat) : ¬ (∀ y1 : Nat, ∃ y2 : Nat, triEval d (x : Int) (y1 : Int) (y2 : Int) = 0) := by
  unfold r28CheckGapTri at h
  cases d with
  | nil => cases h
  | cons b0 rest =>
    dsimp only at h
    cases hp : triExtractPurePoly rest with
    | none => rw [hp] at h; cases h
    | some pTail =>
      rw [hp] at h; dsimp only at h; split at h
      · cases h
      · rename_i hgap; simp only [Bool.not_eq_true', Bool.not_eq_false] at hgap
        cases b0 with
        | nil => cases h
        | cons a0 r0 => cases r0 with
          | nil => cases h
          | cons a1 bRest =>
            simp only [Bool.and_eq_true, Bool.or_eq_true] at h
            rcases h with ⟨⟨hbr, ha1⟩, ha0⟩
            intro hall
            set P : Nat → Int := fun n => Poly.eval (0 :: pTail) (n : Int)
            have hP0 : P 0 = 0 := by simp [P, Poly.eval]
            have hstep : ∀ n : Nat, P (n + 1) - P n ≥ 2 * (n : Int) + 1 := by
              intro n
              have hnn := polyNonNegNat_sound _ hgap n
              rw [Poly.eval_sub, Poly.eval_sub, eval_polyShiftOneR28] at hnn
              have h12 : Poly.eval [1, 2] (n : Int) = 1 + 2 * (n : Int) := by simp [Poly.eval]; ring
              have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by push_cast; ring
              rw [h12] at hnn; simp only [P, hc]; linarith
            have hPge : ∀ n : Nat, P n ≥ (n : Int) * (n : Int) := by
              intro n; induction n with
              | zero => simp [hP0]
              | succ k ihk =>
                have hs := hstep k
                have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by push_cast; ring
                rw [hc]; nlinarith
            have hPmono : ∀ a b' : Nat, a < b' → P a < P b' := by
              intro a b' hab
              induction b' with
              | zero => omega
              | succ k ihk =>
                have hs := hstep k
                rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt'
                · linarith
                · exact lt_trans (ihk hlt') (by linarith)
            have hA : 0 < -Poly.eval a1 (x : Int) := by
              have h' := polyAllPosR28_sound _ ha1 x; rw [Poly.eval_neg] at h'; exact h'
            set A : Int := -Poly.eval a1 (x : Int)
            set B : Int := -Poly.eval a0 (x : Int)
            -- Choose `n : Nat` so `P n ≥ B` and `2*n + 1 > A`:
            set n : Nat := (Int.natAbs B) + (Int.natAbs A) + 1
            have hPnB : B ≤ P n := by
              have hge := hPge n
              have h1 : B ≤ (Int.natAbs B : Int) := Int.le_natAbs
              have h2 : (Int.natAbs B : Int) ≤ (n : Int) := by omega
              nlinarith
            have hgapA : A < P (n + 1) - P n := by
              have hs := hstep n
              have h1 : A ≤ (Int.natAbs A : Int) := Int.le_natAbs
              have h2 : (Int.natAbs A : Int) < (n : Int) := by omega
              linarith
            -- Now `P n - B ≥ 0`, so take `y1 = ((P n - B) / A + 1).toNat`!
            have hqnn : 0 ≤ (P n - B) / A + 1 := by
              have hd0 : 0 ≤ (P n - B) / A := Int.ediv_nonneg (by linarith) (by linarith)
              linarith
            set y1 : Nat := ((P n - B) / A + 1).toNat
            have hy1 : (y1 : Int) = (P n - B) / A + 1 := Int.toNat_of_nonneg hqnn
            have hlo : P n < B + (y1 : Int) * A := by
              have hdm := Int.emod_add_mul_ediv (P n - B) A
              have hrm : (P n - B) % A < A := Int.emod_lt_of_pos (P n - B) hA
              rw [hy1]; nlinarith
            have hhi : B + (y1 : Int) * A < P (n + 1) := by
              have hdm := Int.emod_add_mul_ediv (P n - B) A
              have hrm : 0 ≤ (P n - B) % A := Int.emod_nonneg (P n - B) (ne_of_gt hA)
              rw [hy1]; nlinarith
            obtain ⟨y2, hy2⟩ := hall y1
            have hbr0 := bivIsZero_sound bRest hbr (x : Int) (y1 : Int)
            have hrest := triExtractPurePoly_sound rest pTail hp (x : Int) (y1 : Int) (y2 : Int)
            simp only [triEval, BivPoly.eval, hbr0, hrest, mul_zero, add_zero] at hy2
            have hPy2 : P y2 = B + (y1 : Int) * A := by
              simp only [P, Poly.eval, B, A]; linarith
            rcases Nat.lt_or_ge y2 (n + 1) with hlt | hge
            · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
              · linarith
              · have := hPmono y2 n hlt'; linarith
            · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
              · linarith
              · have := hPmono (n + 1) y2 hgt; linarith

private def r28NotExNotExGap (a b : Term 2) : Verdict :=
  let d := triSub (termToTriPoly a) (termToTriPoly b)
  if r28CheckGapTri d || r28CheckGapTri (triNeg d) then .unsat else .unknown

private theorem r28NotExNotExGap_sound (a b : Term 2) :
    (r28NotExNotExGap a b).Holds (.not (.ex (.not (.ex (.eq a b))))) := by
  unfold r28NotExNotExGap; dsimp only; split
  · rename_i h
    intro x hno
    have hall : ∀ y1 : Nat, ∃ y2 : Nat,
        a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
        b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
      intro y1; by_contra hne; exact hno ⟨y1, hne⟩
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · exact r28CheckGapTri_sound _ h1 x (fun y1 => by
        obtain ⟨y2, heq⟩ := hall y1
        exact ⟨y2, by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _⟩)
    · exact r28CheckGapTri_sound _ h2 x (fun y1 => by
        obtain ⟨y2, heq⟩ := hall y1
        exact ⟨y2, by rw [triEval_neg, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; simp⟩)
  · trivial

/-- `¬∃y1 ∃y2 ∃y3. a = b` → `.unsat` by substituting 2 of `{y1, y2, y3}` with small `Term 0`s
    and solving for the 3rd via `bivAllUExV`. -/
private def liftT0To1 : Term 0 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨1, by decide⟩
  | .succ t => .succ (liftT0To1 t)
  | .add a b => .add (liftT0To1 a) (liftT0To1 b)
  | .mul a b => .mul (liftT0To1 a) (liftT0To1 b)

private theorem eval_liftT0To1 (t : Term 0) (x y : Nat) :
    (liftT0To1 t).eval (extendEnv y (fun _ => x)) = t.eval (fun _ => x) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 => rfl
  | succ t ih => simp [liftT0To1, Term.eval, ih]
  | add a b iha ihb => simp [liftT0To1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [liftT0To1, Term.eval, iha, ihb]

private def subst3Keep (k : Nat) (t1 t2 : Term 0) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => if k == 0 then .var ⟨0, by decide⟩ else liftT0To1 t1
  | .var ⟨1, _⟩ => if k == 1 then .var ⟨0, by decide⟩ else if k == 0 then liftT0To1 t1 else liftT0To1 t2
  | .var ⟨2, _⟩ => if k == 2 then .var ⟨0, by decide⟩ else liftT0To1 t2
  | .var ⟨3, _⟩ => .var ⟨1, by decide⟩
  | .succ t => .succ (subst3Keep k t1 t2 t)
  | .add a b => .add (subst3Keep k t1 t2 a) (subst3Keep k t1 t2 b)
  | .mul a b => .mul (subst3Keep k t1 t2 a) (subst3Keep k t1 t2 b)

private theorem eval_subst3Keep0 (t1 t2 : Term 0) (t : Term 3) (x y : Nat) :
    (subst3Keep 0 t1 t2 t).eval (extendEnv y (fun _ => x)) =
    t.eval (extendEnv y (extendEnv (t1.eval (fun _ => x)) (extendEnv (t2.eval (fun _ => x)) (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 | 3 => rfl | 1 | 2 => simp [subst3Keep, Term.eval, extendEnv, eval_liftT0To1]
  | succ t ih => simp [subst3Keep, Term.eval, ih]
  | add a b iha ihb => simp [subst3Keep, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [subst3Keep, Term.eval, iha, ihb]

private theorem eval_subst3Keep1 (t1 t2 : Term 0) (t : Term 3) (x y : Nat) :
    (subst3Keep 1 t1 t2 t).eval (extendEnv y (fun _ => x)) =
    t.eval (extendEnv (t1.eval (fun _ => x)) (extendEnv y (extendEnv (t2.eval (fun _ => x)) (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 1 | 3 => rfl | 0 | 2 => simp [subst3Keep, Term.eval, extendEnv, eval_liftT0To1]
  | succ t ih => simp [subst3Keep, Term.eval, ih]
  | add a b iha ihb => simp [subst3Keep, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [subst3Keep, Term.eval, iha, ihb]

private theorem eval_subst3Keep2 (t1 t2 : Term 0) (t : Term 3) (x y : Nat) :
    (subst3Keep 2 t1 t2 t).eval (extendEnv y (fun _ => x)) =
    t.eval (extendEnv (t1.eval (fun _ => x)) (extendEnv (t2.eval (fun _ => x)) (extendEnv y (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 2 | 3 => rfl | 0 | 1 => simp [subst3Keep, Term.eval, extendEnv, eval_liftT0To1]
  | succ t ih => simp [subst3Keep, Term.eval, ih]
  | add a b iha ihb => simp [subst3Keep, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [subst3Keep, Term.eval, iha, ihb]

private def r28SmallT0s : List (Term 0) :=
  [.zero, .succ .zero, .succ (.succ .zero), .var ⟨0, by decide⟩,
   .succ (.var ⟨0, by decide⟩), .succ (.succ (.var ⟨0, by decide⟩))]

private def r28NotExExExParam (a b : Term 3) : Verdict :=
  let ok := ([0, 1, 2] : List Nat).any fun k =>
    r28SmallT0s.any fun t1 =>
      r28SmallT0s.any fun t2 =>
        let sa := subst3Keep k t1 t2 a
        let sb := subst3Keep k t1 t2 b
        bivAllUExV (BivPoly.sub sa.toBivPoly sb.toBivPoly)
  if ok then .unsat else .unknown

private theorem r28NotExExExParam_sound (a b : Term 3) :
    (r28NotExExExParam a b).Holds (.not (.ex (.ex (.ex (.eq a b))))) := by
  unfold r28NotExExExParam; dsimp only; split
  · rename_i h
    rw [List.any_eq_true] at h; obtain ⟨k, hk, h⟩ := h
    rw [List.any_eq_true] at h; obtain ⟨t1, _, h⟩ := h
    rw [List.any_eq_true] at h; obtain ⟨t2, _, h⟩ := h
    intro x hno
    obtain ⟨y, hy⟩ := bivAllUExV_sound _ h x
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
    have heq := Int.ofNat.inj (Int.sub_eq_zero.mp hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · rw [eval_subst3Keep0, eval_subst3Keep0] at heq
      exact hno ⟨t2.eval (fun _ => x), t1.eval (fun _ => x), y, heq⟩
    · rw [eval_subst3Keep1, eval_subst3Keep1] at heq
      exact hno ⟨t2.eval (fun _ => x), y, t1.eval (fun _ => x), heq⟩
    · rw [eval_subst3Keep2, eval_subst3Keep2] at heq
      exact hno ⟨y, t2.eval (fun _ => x), t1.eval (fun _ => x), heq⟩
  · trivial

/-- `¬∃y1. (a1 = b1 ∧ ¬∃y2. a2 = b2)`: at fixed `x ∈ 0..3`, if `a1 = b1` forces `y1 < 3`
    and for each `y1 < 3` with `a1 = b1`, `∃y2 < 5, a2 = b2` holds → `.witness x`. -/
private def r28NotExEqAndNotExEq (a1 b1 : Term 1) (a2 b2 : Term 2) : Verdict :=
  let c := BivPoly.sub a1.toBivPoly b1.toBivPoly
  match findNatOpt 4 (fun x =>
    let p := bivEvalX (x : Int) c
    polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 p))) &&
    allNatLtR28 3 (fun y1 =>
      !(Poly.eval p (y1 : Int) == 0) ||
      (findNatOpt 5 (fun y2 =>
        decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ==
                b2.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))))).isSome)) with
  | some x => .witness x
  | none => .unknown

private theorem r28NotExEqAndNotExEq_sound (a1 b1 : Term 1) (a2 b2 : Term 2) :
    (r28NotExEqAndNotExEq a1 b1 a2 b2).Holds
      (.not (.ex (.and (.eq a1 b1) (.not (.ex (.eq a2 b2)))))) := by
  unfold r28NotExEqAndNotExEq; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    rcases (Bool.and_eq_true _ _).mp hx with ⟨hbound, hall⟩
    intro ⟨y1, heq1, hno2⟩
    have hp0 : Poly.eval (bivEvalX (x : Int) (BivPoly.sub a1.toBivPoly b1.toBivPoly)) (y1 : Int) = 0 := by
      rw [eval_bivEvalX, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq1]; exact Int.sub_self _
    have hy1lt : y1 < 3 := by
      by_contra hge
      have hge' : 3 ≤ y1 := by omega
      set y1' := y1 - 3
      have hc : (y1 : Int) = (y1' : Int) + 1 + 1 + 1 := by omega
      have hnr := polyNoNatRoot_sound _ hbound y1'
      rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc] at hnr
      exact hnr hp0
    have hy1ok := allNatLtR28_sound _ _ hall y1 hy1lt
    rcases (Bool.or_eq_true _ _).mp hy1ok with hne | hsome
    · simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hne
      exact absurd hp0 hne
    · cases hf2 : findNatOpt 5 (fun y2 =>
        decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ==
                b2.eval (extendEnv y2 (extendEnv y1 (fun _ => x))))) with
      | none => rw [hf2] at hsome; cases hsome
      | some y2 =>
        have hy2 := findNatOpt_sound _ _ hf2
        simp only [decide_eq_true_eq, beq_iff_eq] at hy2
        exact hno2 ⟨y2, hy2⟩
  · trivial

private def verdictRound28 : Formula 0 → Verdict
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => r28ExExEqAndEq a1 b1 a2 b2
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
      r28NotExNotExNotEqAndEqCore a1 b1 a2 b2
  | .not (.ex (.not (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) =>
      r28NotExNotExNotEqAndEqCore a1 b1 a2 b2
  | .ex (.and (.eq a1 b1) (.not (.ex (.eq a2 b2)))) => r28ExEqAndNotExEq a1 b1 a2 b2
  | .not (.ex (.not (.ex (.eq a b)))) => r28NotExNotExGap a b
  | .not (.ex (.ex (.ex (.eq a b)))) => r28NotExExExParam a b
  | .not (.ex (.and (.eq a1 b1) (.not (.ex (.eq a2 b2))))) => r28NotExEqAndNotExEq a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound28_sound (φ : Formula 0) : (verdictRound28 φ).Holds φ := by
  match φ with
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => exact r28ExExEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
      exact r28NotExNotExNotEqAndEqCore_sound a1 b1 a2 b2
  | .not (.ex (.not (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) =>
      exact r28NotExNotExEqAndNotEq_sound a2 b2 a1 b1
  | .ex (.and (.eq a1 b1) (.not (.ex (.eq a2 b2)))) => exact r28ExEqAndNotExEq_sound a1 b1 a2 b2
  | .not (.ex (.not (.ex (.eq a b)))) => exact r28NotExNotExGap_sound a b
  | .not (.ex (.ex (.ex (.eq a b)))) => exact r28NotExExExParam_sound a b
  | .not (.ex (.and (.eq a1 b1) (.not (.ex (.eq a2 b2))))) => exact r28NotExEqAndNotExEq_sound a1 b1 a2 b2
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.and (.eq _ _) (.not (.eq _ _))) | .ex (.and (.eq _ _) (.not (.not _))) | .ex (.and (.eq _ _) (.not (.and _ _)))
  | .ex (.and (.eq _ _) (.not (.ex (.not _)))) | .ex (.and (.eq _ _) (.not (.ex (.and _ _)))) | .ex (.and (.eq _ _) (.not (.ex (.ex _))))
  | .ex (.and (.not _) _) | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.and (.eq _ _) (.eq _ _))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.and _ _))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.ex _)))))
  | .not (.ex (.not (.ex (.and (.eq _ _) (.not (.not _)))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.not (.and _ _)))))) | .not (.ex (.not (.ex (.and (.eq _ _) (.not (.ex _))))))
  | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.not _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .not (.ex (.not (.ex (.and (.not (.not _)) _)))) | .not (.ex (.not (.ex (.and (.not (.and _ _)) _)))) | .not (.ex (.not (.ex (.and (.not (.ex _)) _))))
  | .not (.ex (.not (.ex (.and (.and _ _) _)))) | .not (.ex (.not (.ex (.and (.ex _) _))))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.and _ _)))) | .not (.ex (.ex (.ex (.ex _))))
  | .not (.ex (.and (.eq _ _) (.eq _ _))) | .not (.ex (.and (.eq _ _) (.and _ _))) | .not (.ex (.and (.eq _ _) (.ex _)))
  | .not (.ex (.and (.eq _ _) (.not (.eq _ _)))) | .not (.ex (.and (.eq _ _) (.not (.not _)))) | .not (.ex (.and (.eq _ _) (.not (.and _ _))))
  | .not (.ex (.and (.eq _ _) (.not (.ex (.not _))))) | .not (.ex (.and (.eq _ _) (.not (.ex (.and _ _))))) | .not (.ex (.and (.eq _ _) (.not (.ex (.ex _)))))
  | .not (.ex (.and (.not _) _)) | .not (.ex (.and (.and _ _) _)) | .not (.ex (.and (.ex _) _)) =>
    simp [verdictRound28, Verdict.Holds, Verdict.HoldsP]

/-! ## Round 29 (`v29`):
  1. `r29ExEqSplit012`: `∃y1. a = b` → `bivUnsatSplit012` (kills `∃(∃EQ∧EQ)` after `prenexAndR3`!).
  2. `r29ExNotEqAndEqProd`: `∃y1. (¬(a1=b1) ∧ a2=b2)` & swapped: if `a1 - b1` vanishes on `x=0` and `y1=0`,
     shift `(x, y1) → (x+1, y1+1)` and check `bivUnsatSplit012` on `a2 - b2`.
  3. `r29ExNotExExNotEqAndEq`: `∃y1 ¬∃y2 ∃y3. (¬(a1=b1) ∧ a2=b2)` & swapped:
     `(x, y1) ∈ (0..3)²` witness via `bivForcesEq`!
  4. `r29NotExExNotEqAndEq` & `r29NotExExEqAndEq`:
     fixed-`x` `bivForcesEq` witness + `x = 0` concrete & `x = x'+1` parametric `.unsat`!
  5. `r29NotExNotExTwoWit`: 2-witness `.witness x` for `¬∃¬∃¬EQ`, `¬∃¬∃∃¬EQ`, `¬∃¬∃(¬EQ∧¬EQ)`.
  6. `r29ExExNotEqAndEqSplit`: `∃y1 ∃y2. (¬(a1=b1) ∧ a2=b2)` & swapped: `x ∈ {0,1,2,≥3}` / `y1 ∈ {0,1,2,≥3}`
     split with `bivForcesEq` & `y2`-elimination! -/

private def r29ExEqSplit012 (a b : Term 1) : Verdict :=
  if bivUnsatSplit012 (BivPoly.sub a.toBivPoly b.toBivPoly) then .unsat else .unknown

private theorem r29ExEqSplit012_sound (a b : Term 1) :
    (r29ExEqSplit012 a b).Holds (.ex (.eq a b)) := by
  unfold r29ExEqSplit012; split
  · rename_i h
    intro x ⟨y1, heq⟩
    have hz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y1 : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
    exact bivUnsatSplit012_sound _ h x y1 hz
  · trivial

private def r29ExNotEqAndEqProdCore (a1 b1 a2 b2 : Term 1) : Verdict :=
  let d1 := BivPoly.sub a1.toBivPoly b1.toBivPoly
  let d2 := BivPoly.sub a2.toBivPoly b2.toBivPoly
  if polyIsZeroR28 (bivEvalX 0 d1) && polyIsZeroR28 (bivEvalY 0 d1) &&
     bivUnsatSplit012 (bivShiftX1 (bivShiftY1 d2)) then .unsat
  else .unknown

private theorem r29ExNotEqAndEqProdCore_sound (a1 b1 a2 b2 : Term 1) :
    (r29ExNotEqAndEqProdCore a1 b1 a2 b2).Holds (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) := by
  unfold r29ExNotEqAndEqProdCore; dsimp only; split
  · rename_i h
    rcases (Bool.and_eq_true _ _).mp h with ⟨h12, hu⟩
    rcases (Bool.and_eq_true _ _).mp h12 with ⟨hx0, hy0⟩
    intro x ⟨y1, hne, heq⟩
    cases x with
    | zero =>
      have hz := polyIsZeroR28_sound _ hx0 (y1 : Int)
      rw [eval_bivEvalX, BivPoly.eval_sub] at hz
      have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
      rw [h0, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
      exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
    | succ x' => cases y1 with
      | zero =>
        have hz := polyIsZeroR28_sound _ hy0 ((x' + 1 : Nat) : Int)
        rw [eval_bivEvalY, BivPoly.eval_sub] at hz
        have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
        rw [h0, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
        exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
      | succ y1' =>
        have hz : BivPoly.eval (BivPoly.sub a2.toBivPoly b2.toBivPoly) ((x' + 1 : Nat) : Int) ((y1' + 1 : Nat) : Int) = 0 := by
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
        have h' := bivUnsatSplit012_sound _ hu x' y1'
        rw [eval_bivShiftX1, eval_bivShiftY1] at h'
        have hx1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
        have hy1 : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
        rw [hx1, hy1] at hz; exact h' hz
  · trivial

private theorem r29ExEqAndNotEqProd_sound (a2 b2 a1 b1 : Term 1) :
    (r29ExNotEqAndEqProdCore a1 b1 a2 b2).Holds (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) := by
  have heq : ∀ m, Sat (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) m ↔
      Sat (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) m := by
    intro m; simp [Sat, Formula.eval, and_comm]
  exact verdict_holds_of_equiv heq (r29ExNotEqAndEqProdCore_sound a1 b1 a2 b2)

/-- Check `∀ u v : Nat, BivPoly.eval eqP u v = 0 → BivPoly.eval neqP u v = 0`. -/
private def bivForcesEqR29 (eqP neqP : BivPoly) : Bool :=
  bivUnsatSplit012 eqP ||
  -- 1. Linear elimination of v from eqP into neqP makes neqP identically zero
  (match bivUnitLinSolPoly eqP with
   | some q => polyIsZeroR28 (bivEvalYPoly q neqP)
   | none => false) ||
  -- 2. u = c (c ∈ 0,1,2) kills neqP, and eqP has no root with u ≠ c
  (polyIsZeroR28 (bivEvalX 0 neqP) && bivUnsatAll (bivShiftX1 eqP)) ||
  (polyIsZeroR28 (bivEvalX 1 neqP) && polyNoNatRoot (bivEvalX 0 eqP) &&
    bivUnsatAll (bivShiftX1 (bivShiftX1 eqP))) ||
  (polyIsZeroR28 (bivEvalX 2 neqP) && polyNoNatRoot (bivEvalX 0 eqP) &&
    polyNoNatRoot (bivEvalX 1 eqP) && bivUnsatAll (bivShiftX1 (bivShiftX1 (bivShiftX1 eqP)))) ||
  -- 3. v = c (c ∈ 0,1,2) kills neqP, and eqP has no root with v ≠ c
  (polyIsZeroR28 (bivEvalY 0 neqP) && bivUnsatAll (bivShiftY1 eqP)) ||
  (polyIsZeroR28 (bivEvalY 1 neqP) && polyNoNatRoot (bivEvalY 0 eqP) &&
    bivUnsatAll (bivShiftY1 (bivShiftY1 eqP))) ||
  (polyIsZeroR28 (bivEvalY 2 neqP) && polyNoNatRoot (bivEvalY 0 eqP) &&
    polyNoNatRoot (bivEvalY 1 eqP) && bivUnsatAll (bivShiftY1 (bivShiftY1 (bivShiftY1 eqP))))

private theorem bivForcesEqR29_sound (eqP neqP : BivPoly) (h : bivForcesEqR29 eqP neqP = true)
    (u v : Nat) (heq : BivPoly.eval eqP (u : Int) (v : Int) = 0) :
    BivPoly.eval neqP (u : Int) (v : Int) = 0 := by
  unfold bivForcesEqR29 at h
  rcases (Bool.or_eq_true _ _).mp h with h17 | hv2
  · rcases (Bool.or_eq_true _ _).mp h17 with h16 | hv1
    · rcases (Bool.or_eq_true _ _).mp h16 with h15 | hv0
      · rcases (Bool.or_eq_true _ _).mp h15 with h14 | hu2
        · rcases (Bool.or_eq_true _ _).mp h14 with h13 | hu1
          · rcases (Bool.or_eq_true _ _).mp h13 with h12 | hu0
            · rcases (Bool.or_eq_true _ _).mp h12 with huns | hlin
              · exact False.elim (bivUnsatSplit012_sound eqP huns u v heq)
              · cases hq : bivUnitLinSolPoly eqP with
                | none => rw [hq] at hlin; cases hlin
                | some q =>
                  rw [hq] at hlin
                  have hv := bivUnitLinSolPoly_sound eqP q hq (u : Int) (v : Int) heq
                  have hz := polyIsZeroR28_sound _ hlin (u : Int)
                  rw [eval_bivEvalYPoly, ← hv] at hz; exact hz
            · rcases (Bool.and_eq_true _ _).mp hu0 with ⟨hz0, hsh⟩
              cases u with
              | zero =>
                have hz := polyIsZeroR28_sound _ hz0 (v : Int)
                rw [eval_bivEvalX] at hz; exact hz
              | succ u' =>
                have h' := bivUnsatAll_sound _ hsh u' v
                rw [eval_bivShiftX1] at h'
                have hc : ((u' + 1 : Nat) : Int) = (u' : Int) + 1 := by push_cast; ring
                rw [hc] at heq; exact False.elim (h' heq)
          · simp only [Bool.and_eq_true] at hu1
            rcases hu1 with ⟨⟨hz1, h0⟩, hsh⟩
            cases u with
            | zero => exact False.elim (polyNoNatRoot_sound _ h0 v (by rw [eval_bivEvalX]; exact heq))
            | succ u' => cases u' with
              | zero =>
                have hz := polyIsZeroR28_sound _ hz1 (v : Int)
                rw [eval_bivEvalX] at hz; exact hz
              | succ u'' =>
                have h' := bivUnsatAll_sound _ hsh u'' v
                rw [eval_bivShiftX1, eval_bivShiftX1] at h'
                have hc : ((u'' + 2 : Nat) : Int) = (u'' : Int) + 1 + 1 := by push_cast; ring
                rw [hc] at heq; exact False.elim (h' heq)
        · simp only [Bool.and_eq_true] at hu2
          rcases hu2 with ⟨⟨⟨hz2, h0⟩, h1⟩, hsh⟩
          cases u with
          | zero => exact False.elim (polyNoNatRoot_sound _ h0 v (by rw [eval_bivEvalX]; exact heq))
          | succ u' => cases u' with
            | zero => exact False.elim (polyNoNatRoot_sound _ h1 v (by rw [eval_bivEvalX]; exact heq))
            | succ u'' => cases u'' with
              | zero =>
                have hz := polyIsZeroR28_sound _ hz2 (v : Int)
                rw [eval_bivEvalX] at hz; exact hz
              | succ u''' =>
                have h' := bivUnsatAll_sound _ hsh u''' v
                rw [eval_bivShiftX1, eval_bivShiftX1, eval_bivShiftX1] at h'
                have hc : ((u''' + 3 : Nat) : Int) = (u''' : Int) + 1 + 1 + 1 := by push_cast; ring
                rw [hc] at heq; exact False.elim (h' heq)
      · rcases (Bool.and_eq_true _ _).mp hv0 with ⟨hz0, hsh⟩
        cases v with
        | zero =>
          have hz := polyIsZeroR28_sound _ hz0 (u : Int)
          rw [eval_bivEvalY] at hz; exact hz
        | succ v' =>
          have h' := bivUnsatAll_sound _ hsh u v'
          rw [eval_bivShiftY1] at h'
          have hc : ((v' + 1 : Nat) : Int) = (v' : Int) + 1 := by push_cast; ring
          rw [hc] at heq; exact False.elim (h' heq)
    · simp only [Bool.and_eq_true] at hv1
      rcases hv1 with ⟨⟨hz1, h0⟩, hsh⟩
      cases v with
      | zero => exact False.elim (polyNoNatRoot_sound _ h0 u (by rw [eval_bivEvalY]; exact heq))
      | succ v' => cases v' with
        | zero =>
          have hz := polyIsZeroR28_sound _ hz1 (u : Int)
          rw [eval_bivEvalY] at hz; exact hz
        | succ v'' =>
          have h' := bivUnsatAll_sound _ hsh u v''
          rw [eval_bivShiftY1, eval_bivShiftY1] at h'
          have hc : ((v'' + 2 : Nat) : Int) = (v'' : Int) + 1 + 1 := by push_cast; ring
          rw [hc] at heq; exact False.elim (h' heq)
  · simp only [Bool.and_eq_true] at hv2
    rcases hv2 with ⟨⟨⟨hz2, h0⟩, h1⟩, hsh⟩
    cases v with
    | zero => exact False.elim (polyNoNatRoot_sound _ h0 u (by rw [eval_bivEvalY]; exact heq))
    | succ v' => cases v' with
      | zero => exact False.elim (polyNoNatRoot_sound _ h1 u (by rw [eval_bivEvalY]; exact heq))
      | succ v'' => cases v'' with
        | zero =>
          have hz := polyIsZeroR28_sound _ hz2 (u : Int)
          rw [eval_bivEvalY] at hz; exact hz
        | succ v''' =>
          have h' := bivUnsatAll_sound _ hsh u v'''
          rw [eval_bivShiftY1, eval_bivShiftY1, eval_bivShiftY1] at h'
          have hc : ((v''' + 3 : Nat) : Int) = (v''' : Int) + 1 + 1 + 1 := by push_cast; ring
          rw [hc] at heq; exact False.elim (h' heq)

/-- Evaluate `(x, y1)` at constants in a `QuadPoly` to get a `BivPoly` in `(y2, y3)`. -/
private def quadEvalXY1Const (x0 y10 : Int) : QuadPoly → BivPoly
  | [] => []
  | t :: rest => bivEvalX y10 (triEvalXConst x0 t) :: quadEvalXY1Const x0 y10 rest

private theorem eval_quadEvalXY1Const (x0 y10 : Int) (q : QuadPoly) (y2 y3 : Int) :
    BivPoly.eval (quadEvalXY1Const x0 y10 q) y2 y3 = quadEval q x0 y10 y2 y3 := by
  induction q with
  | nil => rfl
  | cons t r ih =>
    -- Wait: `triEvalXConst x0 t` is a `BivPoly` in `(y1, y2)`, so `bivEvalX y10` evaluates `y1 := y10`,
    -- leaving a `Poly` in `y2`! Then `quadEvalXY1Const` is a `BivPoly` in `(y2, y3)`!
    simp [quadEvalXY1Const, BivPoly.eval, quadEval, eval_bivEvalX, eval_triEvalXConst, ih]

/-- `∃y1 ¬∃y2 ∃y3. (¬(a1 = b1) ∧ a2 = b2)`: witness `(x, y1) ∈ (0..3)²` via `bivForcesEqR29`. -/
private def r29ExNotExExNotEqAndEqCore (a1 b1 a2 b2 : Term 3) : Verdict :=
  let q1 := quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1)
  let q2 := quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2)
  match findNatOpt 4 (fun x =>
    (findNatOpt 4 (fun y1 =>
      bivForcesEqR29 (quadEvalXY1Const (x : Int) (y1 : Int) q2)
                     (quadEvalXY1Const (x : Int) (y1 : Int) q1))).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r29ExNotExExNotEqAndEqCore_sound (a1 b1 a2 b2 : Term 3) :
    (r29ExNotExExNotEqAndEqCore a1 b1 a2 b2).Holds
      (.ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))))) := by
  unfold r29ExNotExExNotEqAndEqCore; dsimp only; split
  · rename_i x hfx
    have hx := findNatOpt_sound _ _ hfx
    cases hfy : findNatOpt 4 (fun y1 =>
      bivForcesEqR29 (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2)))
                     (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1)))) with
    | none => rw [hfy] at hx; cases hx
    | some y1 =>
      have hy := findNatOpt_sound _ _ hfy
      refine ⟨y1, fun ⟨y2, y3, hne1, heq2⟩ => ?_⟩
      have hz2 : BivPoly.eval (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2))) (y2 : Int) (y3 : Int) = 0 := by
        rw [eval_quadEvalXY1Const, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq2]; exact Int.sub_self _
      have hz1 := bivForcesEqR29_sound _ _ hy y2 y3 hz2
      rw [eval_quadEvalXY1Const, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly] at hz1
      exact hne1 (Int.ofNat.inj (Int.sub_eq_zero.mp hz1))
  · trivial

private theorem r29ExNotExExEqAndNotEq_sound (a2 b2 a1 b1 : Term 3) :
    (r29ExNotExExNotEqAndEqCore a1 b1 a2 b2).Holds
      (.ex (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))))) := by
  have heq : ∀ m, Sat (.ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))))) m ↔
      Sat (.ex (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))))) m := by
    intro m; simp [Sat, Formula.eval, and_comm]
  exact verdict_holds_of_equiv heq (r29ExNotExExNotEqAndEqCore_sound a1 b1 a2 b2)

/-- Substitute `(x := x'+1, y1 := t1(x'), y2 := t2(x'))` into a `Term 2` to get a `Term 0` in `x'`. -/
private def subst2ShiftX (t1 t2 : Term 0) : Term 2 → Term 0
  | .zero => .zero
  | .var ⟨0, _⟩ => t2
  | .var ⟨1, _⟩ => t1
  | .var ⟨2, _⟩ => .succ (.var ⟨0, by decide⟩)
  | .succ t => .succ (subst2ShiftX t1 t2 t)
  | .add a b => .add (subst2ShiftX t1 t2 a) (subst2ShiftX t1 t2 b)
  | .mul a b => .mul (subst2ShiftX t1 t2 a) (subst2ShiftX t1 t2 b)

private theorem eval_subst2ShiftX (t1 t2 : Term 0) (t : Term 2) (x' : Nat) :
    (subst2ShiftX t1 t2 t).eval (fun _ => x') =
    t.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  | succ t ih => simp [subst2ShiftX, Term.eval, ih]
  | add a b iha ihb => simp [subst2ShiftX, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [subst2ShiftX, Term.eval, iha, ihb]

private def r29ParamT0s : List (Term 0) :=
  let v : Term 0 := .var ⟨0, by decide⟩
  [.zero, .succ .zero, .succ (.succ .zero), v, .succ v, .succ (.succ v),
   .add (.succ v) (.succ v), .add (.add (.succ v) (.succ v)) (.add (.succ v) (.succ v))]

private def term0ToPoly : Term 0 → Poly
  | .zero => []
  | .var _ => [0, 1]
  | .succ t => Poly.add [1] (term0ToPoly t)
  | .add a b => Poly.add (term0ToPoly a) (term0ToPoly b)
  | .mul a b => Poly.mul (term0ToPoly a) (term0ToPoly b)

private theorem eval_term0ToPoly (t : Term 0) (x : Nat) :
    Poly.eval (term0ToPoly t) (x : Int) = (t.eval (fun _ => x) : Int) := by
  induction t with
  | zero => rfl
  | var i => rcases i with ⟨i, hi⟩; match i with | 0 => simp [term0ToPoly, Poly.eval, Term.eval]
  | succ t ih => simp [term0ToPoly, Poly.eval_add, Poly.eval, Term.eval, ih]; omega
  | add a b iha ihb => simp [term0ToPoly, Poly.eval_add, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [term0ToPoly, Poly.eval_mul, Term.eval, iha, ihb]

private def r29NotExExNotEqAndEqUnsatCheck (a1 b1 a2 b2 : Term 2) : Bool :=
  let hasX0 := (findNatOpt 4 (fun y1 =>
    (findNatOpt 4 (fun y2 =>
      decide (a1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) !=
              b1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))) &&
      decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
              b2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))))).isSome)).isSome
  hasX0 &&
  r29ParamT0s.any (fun t1 =>
    r29ParamT0s.any (fun t2 =>
      let p2 := Poly.sub (term0ToPoly (subst2ShiftX t1 t2 a2)) (term0ToPoly (subst2ShiftX t1 t2 b2))
      let p1 := Poly.sub (term0ToPoly (subst2ShiftX t1 t2 a1)) (term0ToPoly (subst2ShiftX t1 t2 b1))
      polyIsZeroR28 p2 && polyNoNatRoot p1))

private def r29NotExExNotEqAndEqCore (a1 b1 a2 b2 : Term 2) : Verdict :=
  if r29NotExExNotEqAndEqUnsatCheck a1 b1 a2 b2 then .unsat
  else
    let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
    let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
    match findNatOpt 4 (fun x =>
      bivForcesEqR29 (triEvalXConst (x : Int) d2) (triEvalXConst (x : Int) d1)) with
    | some x => .witness x
    | none => .unknown

private theorem r29NotExExNotEqAndEqCore_sound (a1 b1 a2 b2 : Term 2) :
    (r29NotExExNotEqAndEqCore a1 b1 a2 b2).Holds
      (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) := by
  unfold r29NotExExNotEqAndEqCore; split
  · rename_i hu
    unfold r29NotExExNotEqAndEqUnsatCheck at hu; dsimp only at hu
    rcases (Bool.and_eq_true _ _).mp hu with ⟨hx0, hparam⟩
    intro x hno
    cases x with
    | zero =>
      cases hf1 : findNatOpt 4 (fun y1 =>
        (findNatOpt 4 (fun y2 =>
          decide (a1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) !=
                  b1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))) &&
          decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
                  b2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))))).isSome) with
      | none => rw [hf1] at hx0; cases hx0
      | some y1 =>
        have hy1 := findNatOpt_sound _ _ hf1
        cases hf2 : findNatOpt 4 (fun y2 =>
          decide (a1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) !=
                  b1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))) &&
          decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
                  b2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))))) with
        | none => rw [hf2] at hy1; cases hy1
        | some y2 =>
          have hy2 := findNatOpt_sound _ _ hf2
          rcases (Bool.and_eq_true _ _).mp hy2 with ⟨hne, heq⟩
          simp only [decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hne heq
          exact hno ⟨y1, y2, hne, heq⟩
    | succ x' =>
      rw [List.any_eq_true] at hparam; obtain ⟨t1, _, hparam⟩ := hparam
      rw [List.any_eq_true] at hparam; obtain ⟨t2, _, hparam⟩ := hparam
      rcases (Bool.and_eq_true _ _).mp hparam with ⟨hz2, hnr1⟩
      have heq2 : a2.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) =
                  b2.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) := by
        have hz := polyIsZeroR28_sound _ hz2 (x' : Int)
        rw [Poly.eval_sub, eval_term0ToPoly, eval_term0ToPoly, eval_subst2ShiftX, eval_subst2ShiftX] at hz
        exact Int.ofNat.inj (Int.sub_eq_zero.mp hz)
      have hne1 : a1.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) ≠
                  b1.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) := by
        intro heq1
        have hz : Poly.eval (Poly.sub (term0ToPoly (subst2ShiftX t1 t2 a1)) (term0ToPoly (subst2ShiftX t1 t2 b1))) (x' : Int) = 0 := by
          rw [Poly.eval_sub, eval_term0ToPoly, eval_term0ToPoly, eval_subst2ShiftX, eval_subst2ShiftX, heq1]
          exact Int.sub_self _
        exact polyNoNatRoot_sound _ hnr1 x' hz
      exact hno ⟨t1.eval (fun _ => x'), t2.eval (fun _ => x'), hne1, heq2⟩
  · dsimp only
    cases hf : findNatOpt 4 (fun x =>
      bivForcesEqR29 (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2)))
                     (triEvalXConst (x : Int) (triSub (termToTriPoly a1) (termToTriPoly b1)))) with
    | none => trivial
    | some x =>
      have hx := findNatOpt_sound _ _ hf
      intro ⟨y1, y2, hne1, heq2⟩
      have hz2 : BivPoly.eval (triEvalXConst (x : Int) (triSub (termToTriPoly a2) (termToTriPoly b2))) (y1 : Int) (y2 : Int) = 0 := by
        rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq2]; exact Int.sub_self _
      have hz1 := bivForcesEqR29_sound _ _ hx y1 y2 hz2
      rw [eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hz1
      exact hne1 (Int.ofNat.inj (Int.sub_eq_zero.mp hz1))

private theorem r29NotExExEqAndNotEq_sound (a2 b2 a1 b1 : Term 2) :
    (r29NotExExNotEqAndEqCore a1 b1 a2 b2).Holds
      (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) := by
  have heq : ∀ m, Sat (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) m ↔
      Sat (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) m := by
    intro m; simp [Sat, Formula.eval, and_comm]
  exact verdict_holds_of_equiv heq (r29NotExExNotEqAndEqCore_sound a1 b1 a2 b2)

private def r29NotExExEqAndEqCheck (a1 b1 a2 b2 : Term 2) : Bool :=
  let hasX0 := (findNatOpt 4 (fun y1 =>
    (findNatOpt 4 (fun y2 =>
      decide (a1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
              b1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))) &&
      decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
              b2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))))).isSome)).isSome
  hasX0 &&
  r29ParamT0s.any (fun t1 =>
    r29ParamT0s.any (fun t2 =>
      let p1 := Poly.sub (term0ToPoly (subst2ShiftX t1 t2 a1)) (term0ToPoly (subst2ShiftX t1 t2 b1))
      let p2 := Poly.sub (term0ToPoly (subst2ShiftX t1 t2 a2)) (term0ToPoly (subst2ShiftX t1 t2 b2))
      polyIsZeroR28 p1 && polyIsZeroR28 p2))

private def r29NotExExEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  if r29NotExExEqAndEqCheck a1 b1 a2 b2 then .unsat else .unknown

private theorem r29NotExExEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r29NotExExEqAndEq a1 b1 a2 b2).Holds (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) := by
  unfold r29NotExExEqAndEq; split
  · rename_i hu
    unfold r29NotExExEqAndEqCheck at hu; dsimp only at hu
    rcases (Bool.and_eq_true _ _).mp hu with ⟨hx0, hparam⟩
    intro x hno
    cases x with
    | zero =>
      cases hf1 : findNatOpt 4 (fun y1 =>
        (findNatOpt 4 (fun y2 =>
          decide (a1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
                  b1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))) &&
          decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
                  b2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))))).isSome) with
      | none => rw [hf1] at hx0; cases hx0
      | some y1 =>
        have hy1 := findNatOpt_sound _ _ hf1
        cases hf2 : findNatOpt 4 (fun y2 =>
          decide (a1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
                  b1.eval (extendEnv y2 (extendEnv y1 (fun _ => 0)))) &&
          decide (a2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))) ==
                  b2.eval (extendEnv y2 (extendEnv y1 (fun _ => 0))))) with
        | none => rw [hf2] at hy1; cases hy1
        | some y2 =>
          have hy2 := findNatOpt_sound _ _ hf2
          rcases (Bool.and_eq_true _ _).mp hy2 with ⟨heq1, heq2⟩
          simp only [decide_eq_true_eq, beq_iff_eq] at heq1 heq2
          exact hno ⟨y1, y2, heq1, heq2⟩
    | succ x' =>
      rw [List.any_eq_true] at hparam; obtain ⟨t1, _, hparam⟩ := hparam
      rw [List.any_eq_true] at hparam; obtain ⟨t2, _, hparam⟩ := hparam
      rcases (Bool.and_eq_true _ _).mp hparam with ⟨hz1, hz2⟩
      have heq1 : a1.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) =
                  b1.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) := by
        have hz := polyIsZeroR28_sound _ hz1 (x' : Int)
        rw [Poly.eval_sub, eval_term0ToPoly, eval_term0ToPoly, eval_subst2ShiftX, eval_subst2ShiftX] at hz
        exact Int.ofNat.inj (Int.sub_eq_zero.mp hz)
      have heq2 : a2.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) =
                  b2.eval (extendEnv (t2.eval (fun _ => x')) (extendEnv (t1.eval (fun _ => x')) (fun _ => x' + 1))) := by
        have hz := polyIsZeroR28_sound _ hz2 (x' : Int)
        rw [Poly.eval_sub, eval_term0ToPoly, eval_term0ToPoly, eval_subst2ShiftX, eval_subst2ShiftX] at hz
        exact Int.ofNat.inj (Int.sub_eq_zero.mp hz)
      exact hno ⟨t1.eval (fun _ => x'), t2.eval (fun _ => x'), heq1, heq2⟩
  · trivial

/-- Check `∀ y : Nat, Poly.eval pA y ≠ 0 ∨ Poly.eval pB y ≠ 0`. -/
private def polyNoCommonNatRootR29 (pA pB : Poly) : Bool :=
  allNatLtR28 3 (fun y => !(Poly.eval pA (y : Int) == 0) || !(Poly.eval pB (y : Int) == 0)) &&
  (polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 pA))) ||
   polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 pB))))

private theorem polyNoCommonNatRootR29_sound (pA pB : Poly) (h : polyNoCommonNatRootR29 pA pB = true)
    (y : Nat) : Poly.eval pA (y : Int) ≠ 0 ∨ Poly.eval pB (y : Int) ≠ 0 := by
  unfold polyNoCommonNatRootR29 at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨hlt, hge⟩
  by_cases hy : y < 3
  · have hok := allNatLtR28_sound 3 _ hlt y hy
    rcases (Bool.or_eq_true _ _).mp hok with h1 | h2
    · left; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1; exact h1
    · right; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2; exact h2
  · have hge' : 3 ≤ y := by omega
    set y' := y - 3
    have hc : (y : Int) = (y' : Int) + 1 + 1 + 1 := by omega
    rcases (Bool.or_eq_true _ _).mp hge with hA | hB
    · left; intro hz
      have hnr := polyNoNatRoot_sound _ hA y'
      rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc] at hnr
      exact hnr hz
    · right; intro hz
      have hnr := polyNoNatRoot_sound _ hB y'
      rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc] at hnr
      exact hnr hz

/-- `¬∃y1 ¬∃y2. ¬(a = b)`: 2-witness `.witness x` for `x ∈ 0..3`, `y2a, y2b ∈ 0..3`. -/
private def r29NotExNotExNotEq (a b : Term 2) : Verdict :=
  let d := triSub (termToTriPoly a) (termToTriPoly b)
  match findNatOpt 4 (fun x =>
    let e := triEvalXConst (x : Int) d
    ([0, 1, 2, 3] : List Nat).any (fun y2a =>
      ([0, 1, 2, 3] : List Nat).any (fun y2b =>
        polyNoCommonNatRootR29 (bivEvalY (y2a : Int) e) (bivEvalY (y2b : Int) e)))) with
  | some x => .witness x
  | none => .unknown

private theorem r29NotExNotExNotEq_sound (a b : Term 2) :
    (r29NotExNotExNotEq a b).Holds (.not (.ex (.not (.ex (.not (.eq a b)))))) := by
  unfold r29NotExNotExNotEq; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    rw [List.any_eq_true] at hx; obtain ⟨y2a, _, hx⟩ := hx
    rw [List.any_eq_true] at hx; obtain ⟨y2b, _, hx⟩ := hx
    intro ⟨y1, hno⟩
    rcases polyNoCommonNatRootR29_sound _ _ hx y1 with hA | hB
    · exact hno ⟨y2a, fun heq => hA (by rw [eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _)⟩
    · exact hno ⟨y2b, fun heq => hB (by rw [eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _)⟩
  · trivial

/-- `¬∃y1 ¬∃y2 ∃y3. ¬(a = b)`: 2-witness `.witness x` for `x ∈ 0..3`, `(y2, y3) ∈ (0..2)²`. -/
private def quadEvalXY2Y3 (x0 y20 y30 : Int) (q : QuadPoly) : Poly :=
  let rec go : QuadPoly → Poly
    | [] => []
    | t :: rest => Poly.add (bivEvalY y20 (triEvalXConst x0 t)) (Poly.scale y30 (go rest))
  go q

private theorem eval_quadEvalXY2Y3 (x0 y20 y30 : Int) (q : QuadPoly) (y1 : Int) :
    Poly.eval (quadEvalXY2Y3 x0 y20 y30 q) y1 = quadEval q x0 y1 y20 y30 := by
  unfold quadEvalXY2Y3
  induction q with
  | nil => rfl
  | cons t r ih =>
    simp [quadEvalXY2Y3.go, quadEval, Poly.eval_add, Poly.eval_scale, eval_bivEvalY, eval_triEvalXConst, ih]

private def r29NotExNotExExNotEq (a b : Term 3) : Verdict :=
  let q := quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)
  let pairs : List (Nat × Nat) := [(0, 0), (1, 1), (0, 1), (1, 0), (2, 1), (1, 2), (2, 2)]
  match findNatOpt 4 (fun x =>
    pairs.any (fun pA =>
      pairs.any (fun pB =>
        polyNoCommonNatRootR29 (quadEvalXY2Y3 (x : Int) (pA.1 : Int) (pA.2 : Int) q)
                               (quadEvalXY2Y3 (x : Int) (pB.1 : Int) (pB.2 : Int) q)))) with
  | some x => .witness x
  | none => .unknown

private theorem r29NotExNotExExNotEq_sound (a b : Term 3) :
    (r29NotExNotExExNotEq a b).Holds (.not (.ex (.not (.ex (.ex (.not (.eq a b))))))) := by
  unfold r29NotExNotExExNotEq; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    rw [List.any_eq_true] at hx; obtain ⟨pA, _, hx⟩ := hx
    rw [List.any_eq_true] at hx; obtain ⟨pB, _, hx⟩ := hx
    intro ⟨y1, hno⟩
    rcases polyNoCommonNatRootR29_sound _ _ hx y1 with hA | hB
    · exact hno ⟨pA.1, pA.2, fun heq => hA (by rw [eval_quadEvalXY2Y3, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq]; exact Int.sub_self _)⟩
    · exact hno ⟨pB.1, pB.2, fun heq => hB (by rw [eval_quadEvalXY2Y3, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq]; exact Int.sub_self _)⟩
  · trivial

/-- `¬∃y1 ¬∃y2. (¬(a1 = b1) ∧ ¬(a2 = b2))`: 2-witness `.witness x` for `x ∈ 0..3`, `y2a, y2b ∈ 0..3`. -/
private def r29NotExNotExNotEqAndNotEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  match findNatOpt 4 (fun x =>
    let e1 := triEvalXConst (x : Int) d1
    let e2 := triEvalXConst (x : Int) d2
    ([0, 1, 2, 3] : List Nat).any (fun y2a =>
      ([0, 1, 2, 3] : List Nat).any (fun y2b =>
        let p1A := bivEvalY (y2a : Int) e1; let p2A := bivEvalY (y2a : Int) e2
        let p1B := bivEvalY (y2b : Int) e1; let p2B := bivEvalY (y2b : Int) e2
        allNatLtR28 3 (fun y1 =>
          (!(Poly.eval p1A (y1 : Int) == 0) && !(Poly.eval p2A (y1 : Int) == 0)) ||
          (!(Poly.eval p1B (y1 : Int) == 0) && !(Poly.eval p2B (y1 : Int) == 0))) &&
        ((polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 p1A))) &&
          polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 p2A)))) ||
         (polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 p1B))) &&
          polyNoNatRoot (polyShiftOneR28 (polyShiftOneR28 (polyShiftOneR28 p2B)))))))) with
  | some x => .witness x
  | none => .unknown

private theorem r29NotExNotExNotEqAndNotEq_sound (a1 b1 a2 b2 : Term 2) :
    (r29NotExNotExNotEqAndNotEq a1 b1 a2 b2).Holds
      (.not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))))))) := by
  unfold r29NotExNotExNotEqAndNotEq; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    rw [List.any_eq_true] at hx; obtain ⟨y2a, _, hx⟩ := hx
    rw [List.any_eq_true] at hx; obtain ⟨y2b, _, hx⟩ := hx
    rcases (Bool.and_eq_true _ _).mp hx with ⟨hlt, hge⟩
    intro ⟨y1, hno⟩
    by_cases hy : y1 < 3
    · have hok := allNatLtR28_sound 3 _ hlt y1 hy
      rcases (Bool.or_eq_true _ _).mp hok with hA | hB
      · rcases (Bool.and_eq_true _ _).mp hA with ⟨h1, h2⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1 h2
        exact hno ⟨y2a,
          fun heq => h1 (by rw [eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _),
          fun heq => h2 (by rw [eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _)⟩
      · rcases (Bool.and_eq_true _ _).mp hB with ⟨h1, h2⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1 h2
        exact hno ⟨y2b,
          fun heq => h1 (by rw [eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _),
          fun heq => h2 (by rw [eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _)⟩
    · have hge' : 3 ≤ y1 := by omega
      set y1' := y1 - 3
      have hc : (y1 : Int) = (y1' : Int) + 1 + 1 + 1 := by omega
      rcases (Bool.or_eq_true _ _).mp hge with hA | hB
      · rcases (Bool.and_eq_true _ _).mp hA with ⟨h1, h2⟩
        exact hno ⟨y2a,
          fun heq => by
            have hnr := polyNoNatRoot_sound _ h1 y1'
            rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc,
                eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnr
            exact hnr (Int.sub_self _),
          fun heq => by
            have hnr := polyNoNatRoot_sound _ h2 y1'
            rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc,
                eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnr
            exact hnr (Int.sub_self _)⟩
      · rcases (Bool.and_eq_true _ _).mp hB with ⟨h1, h2⟩
        exact hno ⟨y2b,
          fun heq => by
            have hnr := polyNoNatRoot_sound _ h1 y1'
            rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc,
                eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnr
            exact hnr (Int.sub_self _),
          fun heq => by
            have hnr := polyNoNatRoot_sound _ h2 y1'
            rw [eval_polyShiftOneR28, eval_polyShiftOneR28, eval_polyShiftOneR28, ← hc,
                eval_bivEvalY, eval_triEvalXConst, triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq] at hnr
            exact hnr (Int.sub_self _)⟩
  · trivial

/-- `∃y1 ∃y2. (¬(a1 = b1) ∧ a2 = b2)` & swapped: split `x ∈ {0, 1, 2, ≥3}` or `y1 ∈ {0, 1, 2, ≥3}`
    with `bivForcesEqR29` at 0, 1, 2 and `triNoZeroSign` at `≥3`! -/
private def r29ExExNotEqAndEqSplitCore (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  let xSplit :=
    bivForcesEqR29 (triEvalXConst 0 d2) (triEvalXConst 0 d1) &&
    bivForcesEqR29 (triEvalXConst 1 d2) (triEvalXConst 1 d1) &&
    bivForcesEqR29 (triEvalXConst 2 d2) (triEvalXConst 2 d1) &&
    triNoZeroSign (triShiftX1 (triShiftX1 (triShiftX1 d2)))
  let y1Split :=
    bivForcesEqR29 (triEvalY1Const 0 d2) (triEvalY1Const 0 d1) &&
    bivForcesEqR29 (triEvalY1Const 1 d2) (triEvalY1Const 1 d1) &&
    bivForcesEqR29 (triEvalY1Const 2 d2) (triEvalY1Const 2 d1) &&
    triNoZeroSign (triShiftY1 (triShiftY1 (triShiftY1 d2)))
  if xSplit || y1Split then .unsat else .unknown

private theorem r29ExExNotEqAndEqSplitCore_sound (a1 b1 a2 b2 : Term 2) :
    (r29ExExNotEqAndEqSplitCore a1 b1 a2 b2).Holds
      (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) := by
  unfold r29ExExNotEqAndEqSplitCore; dsimp only; split
  · rename_i h
    intro x ⟨y1, y2, hne1, heq2⟩
    have hz2 : triEval (triSub (termToTriPoly a2) (termToTriPoly b2)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq2]; exact Int.sub_self _
    have hnz1 : triEval (triSub (termToTriPoly a1) (termToTriPoly b1)) (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
      intro hz; rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hz
      exact hne1 (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
    rcases (Bool.or_eq_true _ _).mp h with hxs | hys
    · simp only [Bool.and_eq_true] at hxs
      rcases hxs with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      cases x with
      | zero =>
        have hz := bivForcesEqR29_sound _ _ h0 y1 y2 (by rw [eval_triEvalXConst]; exact hz2)
        rw [eval_triEvalXConst] at hz; exact hnz1 hz
      | succ x1 => cases x1 with
        | zero =>
          have hz := bivForcesEqR29_sound _ _ h1 y1 y2 (by rw [eval_triEvalXConst]; exact hz2)
          rw [eval_triEvalXConst] at hz; exact hnz1 hz
        | succ x2 => cases x2 with
          | zero =>
            have hz := bivForcesEqR29_sound _ _ h2 y1 y2 (by rw [eval_triEvalXConst]; exact hz2)
            rw [eval_triEvalXConst] at hz; exact hnz1 hz
          | succ x3 =>
            have h' := triNoZeroSign_sound _ h3 x3 y1 y2
            rw [eval_triShiftX1, eval_triShiftX1, eval_triShiftX1] at h'
            have hc : ((x3 + 3 : Nat) : Int) = (x3 : Int) + 1 + 1 + 1 := by push_cast; ring
            rw [hc] at hz2; exact h' hz2
    · simp only [Bool.and_eq_true] at hys
      rcases hys with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      cases y1 with
      | zero =>
        have hz := bivForcesEqR29_sound _ _ h0 x y2 (by rw [eval_triEvalY1Const]; exact hz2)
        rw [eval_triEvalY1Const] at hz; exact hnz1 hz
      | succ y1' => cases y1' with
        | zero =>
          have hz := bivForcesEqR29_sound _ _ h1 x y2 (by rw [eval_triEvalY1Const]; exact hz2)
          rw [eval_triEvalY1Const] at hz; exact hnz1 hz
        | succ y1'' => cases y1'' with
          | zero =>
            have hz := bivForcesEqR29_sound _ _ h2 x y2 (by rw [eval_triEvalY1Const]; exact hz2)
            rw [eval_triEvalY1Const] at hz; exact hnz1 hz
          | succ y1''' =>
            have h' := triNoZeroSign_sound _ h3 x y1''' y2
            rw [eval_triShiftY1, eval_triShiftY1, eval_triShiftY1] at h'
            have hc : ((y1''' + 3 : Nat) : Int) = (y1''' : Int) + 1 + 1 + 1 := by push_cast; ring
            rw [hc] at hz2; exact h' hz2
  · trivial

private theorem r29ExExEqAndNotEqSplit_sound (a2 b2 a1 b1 : Term 2) :
    (r29ExExNotEqAndEqSplitCore a1 b1 a2 b2).Holds
      (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) := by
  have heq : ∀ m, Sat (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) m ↔
      Sat (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) m := by
    intro m; simp [Sat, Formula.eval, and_comm]
  exact verdict_holds_of_equiv heq (r29ExExNotEqAndEqSplitCore_sound a1 b1 a2 b2)

private def verdictRound29 : Formula 0 → Verdict
  | .ex (.eq a b) => r29ExEqSplit012 a b
  | .ex (.and (.not (.eq a1 b1)) (.eq a2 b2)) => r29ExNotEqAndEqProdCore a1 b1 a2 b2
  | .ex (.and (.eq a2 b2) (.not (.eq a1 b1))) => r29ExNotEqAndEqProdCore a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
      r29ExNotExExNotEqAndEqCore a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) =>
      r29ExNotExExNotEqAndEqCore a1 b1 a2 b2
  | .not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) =>
      r29NotExExNotEqAndEqCore a1 b1 a2 b2
  | .not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) =>
      r29NotExExNotEqAndEqCore a1 b1 a2 b2
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) => r29NotExExEqAndEq a1 b1 a2 b2
  | .not (.ex (.not (.ex (.not (.eq a b))))) => r29NotExNotExNotEq a b
  | .not (.ex (.not (.ex (.ex (.not (.eq a b)))))) => r29NotExNotExExNotEq a b
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
      r29NotExNotExNotEqAndNotEq a1 b1 a2 b2
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) => r29ExExNotEqAndEqSplitCore a1 b1 a2 b2
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) => r29ExExNotEqAndEqSplitCore a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound29_sound (φ : Formula 0) : (verdictRound29 φ).Holds φ := by
  match φ with
  | .ex (.eq a b) => exact r29ExEqSplit012_sound a b
  | .ex (.and (.not (.eq a1 b1)) (.eq a2 b2)) => exact r29ExNotEqAndEqProdCore_sound a1 b1 a2 b2
  | .ex (.and (.eq a2 b2) (.not (.eq a1 b1))) => exact r29ExEqAndNotEqProd_sound a2 b2 a1 b1
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))))) =>
      exact r29ExNotExExNotEqAndEqCore_sound a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))))) =>
      exact r29ExNotExExEqAndNotEq_sound a2 b2 a1 b1
  | .not (.ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2)))) =>
      exact r29NotExExNotEqAndEqCore_sound a1 b1 a2 b2
  | .not (.ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1))))) =>
      exact r29NotExExEqAndNotEq_sound a2 b2 a1 b1
  | .not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) => exact r29NotExExEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.not (.ex (.not (.eq a b))))) => exact r29NotExNotExNotEq_sound a b
  | .not (.ex (.not (.ex (.ex (.not (.eq a b)))))) => exact r29NotExNotExExNotEq_sound a b
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
      exact r29NotExNotExNotEqAndNotEq_sound a1 b1 a2 b2
  | .ex (.ex (.and (.not (.eq a1 b1)) (.eq a2 b2))) =>
      exact r29ExExNotEqAndEqSplitCore_sound a1 b1 a2 b2
  | .ex (.ex (.and (.eq a2 b2) (.not (.eq a1 b1)))) =>
      exact r29ExExEqAndNotEqSplit_sound a2 b2 a1 b1
  | .eq _ _ | .and _ _
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.and (.eq _ _) (.not (.not _))) | .ex (.and (.eq _ _) (.not (.and _ _))) | .ex (.and (.eq _ _) (.not (.ex _)))
  | .ex (.and (.not (.eq _ _)) (.not _)) | .ex (.and (.not (.eq _ _)) (.and _ _)) | .ex (.and (.not (.eq _ _)) (.ex _))
  | .ex (.and (.not (.not _)) _) | .ex (.and (.not (.and _ _)) _) | .ex (.and (.not (.ex _)) _)
  | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) (.eq _ _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.ex _)))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) (.not (.not _)))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.not (.and _ _)))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.not (.ex _))))))
  | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.not _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .ex (.not (.ex (.ex (.and (.not (.not _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.and _ _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.ex _)) _))))
  | .ex (.not (.ex (.ex (.and (.and _ _) _)))) | .ex (.not (.ex (.ex (.and (.ex _) _))))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.eq _ _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.not (.not _)))) | .ex (.ex (.and (.eq _ _) (.not (.and _ _)))) | .ex (.ex (.and (.eq _ _) (.not (.ex _))))
  | .ex (.ex (.and (.not (.eq _ _)) (.not _))) | .ex (.ex (.and (.not (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .ex (.ex (.and (.not (.not _)) _)) | .ex (.ex (.and (.not (.and _ _)) _)) | .ex (.ex (.and (.not (.ex _)) _))
  | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.and (.eq _ _) (.and _ _)))) | .not (.ex (.ex (.and (.eq _ _) (.ex _))))
  | .not (.ex (.ex (.and (.eq _ _) (.not (.not _))))) | .not (.ex (.ex (.and (.eq _ _) (.not (.and _ _))))) | .not (.ex (.ex (.and (.eq _ _) (.not (.ex _)))))
  | .not (.ex (.ex (.and (.not (.eq _ _)) (.not _)))) | .not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _)))) | .not (.ex (.ex (.and (.not (.eq _ _)) (.ex _))))
  | .not (.ex (.ex (.and (.not (.not _)) _))) | .not (.ex (.ex (.and (.not (.and _ _)) _))) | .not (.ex (.ex (.and (.not (.ex _)) _)))
  | .not (.ex (.ex (.and (.and _ _) _))) | .not (.ex (.ex (.and (.ex _) _)))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _))))
  | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _))))) | .not (.ex (.not (.ex (.not (.ex _)))))
  | .not (.ex (.not (.ex (.ex (.eq _ _))))) | .not (.ex (.not (.ex (.ex (.and _ _))))) | .not (.ex (.not (.ex (.ex (.ex _)))))
  | .not (.ex (.not (.ex (.ex (.not (.not _)))))) | .not (.ex (.not (.ex (.ex (.not (.and _ _)))))) | .not (.ex (.not (.ex (.ex (.not (.ex _))))))
  | .not (.ex (.not (.ex (.and (.eq _ _) _)))) | .not (.ex (.not (.ex (.and (.and _ _) _)))) | .not (.ex (.not (.ex (.and (.ex _) _))))
  | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.eq _ _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.not (.not _)))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.not (.and _ _)))))) | .not (.ex (.not (.ex (.and (.not (.eq _ _)) (.not (.ex _))))))
  | .not (.ex (.not (.ex (.and (.not (.not _)) _)))) | .not (.ex (.not (.ex (.and (.not (.and _ _)) _)))) | .not (.ex (.not (.ex (.and (.not (.ex _)) _)))) =>
    simp [verdictRound29, Verdict.Holds, Verdict.HoldsP]

/-! ## Round 30 (`v30`):
  1. `r30ExNotEqAndNotEqAndEq`: `∃y1. ((¬(a1=b1) ∧ ¬(a2=b2)) ∧ a3=b3)` (from `simplifyF2` splitting `¬(0 = y1*x)`).
  2. `r30NotExNotExNotEqUnsat`: `¬∃y1 ¬∃y2. ¬(a = b)` → `.unsat` when `a - b = y2 * b1(x, y1)` and `b1 = 0` has `y1 = q(x) ≥ 0`.
  3. `r30ExExNotExNotEq`: `∃y1 ∃y2 ¬∃y3 ¬(a = b)` → `.unsat` via `d[y3:=0]` and `delta = d[y3:=1] - d[y3:=0]`.
  4. `r30ExExNotExExNotEq`: `∃y1 ∃y2 ¬∃y3 ∃y4 ¬(a = b)` → `.unsat` via `(y3, y4) = (0, 0)` vs `(1, 1)`.
  5. `r30ExNotExExNotEqAndNotEq` & `r30ExExNotExNotEqAndNotEq`: parametric `(y2, y3)` / `y3` → `.unsat`.
  6. `r30ExNotExExEqAndEq`: `∃y1 ¬∃y2 ∃y3. (a1 = b1 ∧ a2 = b2)` → `.witness x` via `bivPairUnsatR28`.
  7. `r30NotExExExEqAndEq`: `¬∃y1 ∃y2 ∃y3. (a1 = b1 ∧ a2 = b2)` (incl. prenexed `¬∃∃(EQ∧∃EQ)`) → `.witness x`.
  8. `r30NotExExNotExEq`: `¬∃y1 ∃y2 ¬∃y3. a = b` → `2*a² = b²` ratio `.unsat` + fixed-`x` linear-`y3` `.witness x`. -/

private def r30ExNotEqAndNotEqAndEq (a1 b1 a2 b2 a3 b3 : Term 1) : Verdict :=
  let d1 := BivPoly.sub a1.toBivPoly b1.toBivPoly
  let d2 := BivPoly.sub a2.toBivPoly b2.toBivPoly
  let d3 := BivPoly.sub a3.toBivPoly b3.toBivPoly
  let xZero := polyIsZeroR28 (bivEvalX 0 d1) || polyIsZeroR28 (bivEvalX 0 d2)
  let yZero := polyIsZeroR28 (bivEvalY 0 d1) || polyIsZeroR28 (bivEvalY 0 d2)
  if xZero && yZero && bivUnsatSplit012 (bivShiftX1 (bivShiftY1 d3)) then .unsat else .unknown

private theorem r30ExNotEqAndNotEqAndEq_sound (a1 b1 a2 b2 a3 b3 : Term 1) :
    (r30ExNotEqAndNotEqAndEq a1 b1 a2 b2 a3 b3).Holds
      (.ex (.and (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))) (.eq a3 b3))) := by
  unfold r30ExNotEqAndNotEqAndEq; dsimp only; split
  · rename_i h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hxy, hu⟩
    rcases (Bool.and_eq_true _ _).mp hxy with ⟨hx0, hy0⟩
    intro x ⟨y1, ⟨hne1, hne2⟩, heq3⟩
    have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
    cases x with
    | zero =>
      rcases (Bool.or_eq_true _ _).mp hx0 with h1 | h2
      · have hz := polyIsZeroR28_sound _ h1 (y1 : Int)
        rw [eval_bivEvalX, BivPoly.eval_sub, h0, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
        exact hne1 (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
      · have hz := polyIsZeroR28_sound _ h2 (y1 : Int)
        rw [eval_bivEvalX, BivPoly.eval_sub, h0, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
        exact hne2 (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
    | succ x' => cases y1 with
      | zero =>
        rcases (Bool.or_eq_true _ _).mp hy0 with h1 | h2
        · have hz := polyIsZeroR28_sound _ h1 ((x' + 1 : Nat) : Int)
          rw [eval_bivEvalY, BivPoly.eval_sub, h0, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
          exact hne1 (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
        · have hz := polyIsZeroR28_sound _ h2 ((x' + 1 : Nat) : Int)
          rw [eval_bivEvalY, BivPoly.eval_sub, h0, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
          exact hne2 (Int.ofNat.inj (Int.sub_eq_zero.mp hz))
      | succ y1' =>
        have hz : BivPoly.eval (BivPoly.sub a3.toBivPoly b3.toBivPoly) ((x' + 1 : Nat) : Int) ((y1' + 1 : Nat) : Int) = 0 := by
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq3]; exact Int.sub_self _
        have h' := bivUnsatSplit012_sound _ hu x' y1'
        rw [eval_bivShiftX1, eval_bivShiftY1] at h'
        have hx1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
        have hy1 : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
        rw [hx1, hy1] at hz; exact h' hz
  · trivial

private def r30NotExNotExNotEqUnsatCheck (a b : Term 2) : Bool :=
  match triSub (termToTriPoly a) (termToTriPoly b) with
  | c0 :: c1 :: rest =>
    if !(bivIsZero c0 && rest.all bivIsZero) then false
    else match bivUnitLinSolPoly c1 with
      | some q => polyNonNegNat q
      | none => false
  | _ => false

private def r30NotExNotExNotEqUnsat (a b : Term 2) : Verdict :=
  if r30NotExNotExNotEqUnsatCheck a b then .unsat else .unknown

private theorem r30NotExNotExNotEqUnsat_sound (a b : Term 2) :
    (r30NotExNotExNotEqUnsat a b).Holds (.not (.ex (.not (.ex (.not (.eq a b)))))) := by
  unfold r30NotExNotExNotEqUnsat; split
  · rename_i h
    unfold r30NotExNotExNotEqUnsatCheck at h
    cases hd : triSub (termToTriPoly a) (termToTriPoly b) with
    | nil => rw [hd] at h; cases h
    | cons c0 r0 => cases r0 with
      | nil => rw [hd] at h; cases h
      | cons c1 rest =>
        rw [hd] at h; dsimp only at h; split at h
        · cases h
        · rename_i hz; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hz
          cases hq : bivUnitLinSolPoly c1 with
          | none => rw [hq] at h; cases h
          | some q =>
            rw [hq] at h
            intro x hno
            have hnn := polyNonNegNat_sound q h x
            set y1 : Nat := (Poly.eval q (x : Int)).toNat
            have hy1 : (y1 : Int) = Poly.eval q (x : Int) := Int.toNat_of_nonneg hnn
            have hc10 : BivPoly.eval c1 (x : Int) (y1 : Int) = 0 := by
              revert hq; generalize c1 = e; intro hq
              cases e with
              | nil => cases hq
              | cons p0 pr0 => cases pr0 with
                | nil => cases hq
                | cons p1 prest =>
                  simp only [bivUnitLinSolPoly] at hq; split at hq
                  · cases hq
                  · rename_i hpr; simp only [Bool.not_eq_true', Bool.not_eq_false] at hpr
                    have hpr0 := bivIsZero_sound prest hpr (x : Int) (y1 : Int)
                    cases ht : Poly.trim p1 with
                    | nil => rw [ht] at hq; cases hq
                    | cons s sr =>
                      rw [ht] at hq; cases sr with
                      | cons _ _ => simp at hq
                      | nil =>
                        have hp1 : Poly.eval p1 (x : Int) = s := by rw [← Poly.eval_trim, ht]; simp [Poly.eval]
                        match s with
                        | 1 => cases hq; simp only [BivPoly.eval, hpr0, hp1, mul_zero, add_zero]; rw [hy1, Poly.eval_neg]; ring
                        | -1 => cases hq; simp only [BivPoly.eval, hpr0, hp1, mul_zero, add_zero]; rw [hy1]; ring
                        | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc (_ + 1) => cases hq
            refine hno ⟨y1, fun ⟨y2, hne⟩ => ?_⟩
            have hdz : triEval (triSub (termToTriPoly a) (termToTriPoly b)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
              rw [hd]
              have hc0z := bivIsZero_sound c0 hz.1 (x : Int) (y1 : Int)
              have hrz := triIsZero_sound rest hz.2 (x : Int) (y1 : Int) (y2 : Int)
              simp [triEval, hc0z, hc10, hrz]
            rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hdz
            exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hdz))
  · trivial

private def r30ExExNotExNotEq (a b : Term 3) : Verdict :=
  let d0 := triSub (termToTriPoly (subst0T .zero a)) (termToTriPoly (subst0T .zero b))
  let d1 := triSub (termToTriPoly (subst0T (.succ .zero) a)) (termToTriPoly (subst0T (.succ .zero) b))
  let delta := triSub d1 d0
  let ok :=
    triNoZeroSign (triSub d0 delta) ||
    triNoZeroSign (triSub d0 (triNeg delta)) ||
    triNoZeroSign delta ||
    triNoZeroSign d0 ||
    (bivUnsatAll (triEvalXConst 0 delta) && bivUnsatAll (triEvalY1Const 0 delta) &&
      triNoZeroSign (triShiftX1 (triShiftY1 d0))) ||
    (bivUnsatAll (triEvalXConst 0 delta) && bivUnsatAll (triEvalZConst 0 delta) &&
      triNoZeroSign (triShiftX1 (triShiftZ1 d0))) ||
    (bivUnsatAll (triEvalY1Const 0 delta) && bivUnsatAll (triEvalZConst 0 delta) &&
      triNoZeroSign (triShiftY1 (triShiftZ1 d0)))
  if ok then .unsat else .unknown
where
  triEvalZConst (z0 : Int) : TriPoly → BivPoly
    | [] => []
    | b :: rest => BivPoly.add b (BivPoly.mul [[z0]] (triEvalZConst z0 rest))

private theorem eval_r30TriEvalZConst (z0 : Int) (t : TriPoly) (x y1 : Int) :
    BivPoly.eval (r30ExExNotExNotEq.triEvalZConst z0 t) x y1 = triEval t x y1 z0 := by
  induction t with
  | nil => rfl
  | cons b r ih =>
    simp [r30ExExNotExNotEq.triEvalZConst, triEval, BivPoly.eval_add, BivPoly.eval_mul, BivPoly.eval, Poly.eval, ih]

private theorem r30ExExNotExNotEq_sound (a b : Term 3) :
    (r30ExExNotExNotEq a b).Holds (.ex (.ex (.not (.ex (.not (.eq a b)))))) := by
  unfold r30ExExNotExNotEq; dsimp only; split
  · rename_i h
    intro x ⟨y1, y2, hno⟩
    have h0 : a.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
              b.eval (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      by_contra hne; exact hno ⟨0, hne⟩
    have h1 : a.eval (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
              b.eval (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
      by_contra hne; exact hno ⟨1, hne⟩
    set d0 := triSub (termToTriPoly (subst0T .zero a)) (termToTriPoly (subst0T .zero b))
    set d1 := triSub (termToTriPoly (subst0T (.succ .zero) a)) (termToTriPoly (subst0T (.succ .zero) b))
    set delta := triSub d1 d0
    have hz0 : triEval d0 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d0, triEval_sub, eval_termToTriPoly, eval_subst0T, Term.eval, h0]; exact Int.sub_self _
    have hzd : triEval delta (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      simp only [delta, d0, d1, triEval_sub, eval_termToTriPoly, eval_subst0T, Term.eval, h0, h1]; ring
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((hs | ha) | hd) | h0u) | ⟨⟨hx0, hy10⟩, hsh⟩) | ⟨⟨hx0, hz0'⟩, hsh⟩) | ⟨⟨hy10, hz0'⟩, hsh⟩
    · exact triNoZeroSign_sound _ hs x y1 y2 (by rw [triEval_sub, hz0, hzd]; rfl)
    · exact triNoZeroSign_sound _ ha x y1 y2 (by rw [triEval_sub, triEval_neg, hz0, hzd]; rfl)
    · exact triNoZeroSign_sound _ hd x y1 y2 hzd
    · exact triNoZeroSign_sound _ h0u x y1 y2 hz0
    · cases x with
      | zero => exact bivUnsatAll_sound _ hx0 y1 y2 (by rw [eval_triEvalXConst]; exact hzd)
      | succ x' => cases y1 with
        | zero => exact bivUnsatAll_sound _ hy10 (x' + 1) y2 (by rw [eval_triEvalY1Const]; exact hzd)
        | succ y1' =>
          have h' := triNoZeroSign_sound _ hsh x' y1' y2
          rw [eval_triShiftX1, eval_triShiftY1] at h'
          have hx1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
          have hy1 : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
          rw [hx1, hy1] at hz0; exact h' hz0
    · cases x with
      | zero => exact bivUnsatAll_sound _ hx0 y1 y2 (by rw [eval_triEvalXConst]; exact hzd)
      | succ x' => cases y2 with
        | zero => exact bivUnsatAll_sound _ hz0' (x' + 1) y1 (by rw [eval_r30TriEvalZConst]; exact hzd)
        | succ y2' =>
          have h' := triNoZeroSign_sound _ hsh x' y1 y2'
          rw [eval_triShiftX1, eval_triShiftZ1] at h'
          have hx1 : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
          have hy2 : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
          rw [hx1, hy2] at hz0; exact h' hz0
    · cases y1 with
      | zero => exact bivUnsatAll_sound _ hy10 x y2 (by rw [eval_triEvalY1Const]; exact hzd)
      | succ y1' => cases y2 with
        | zero => exact bivUnsatAll_sound _ hz0' x (y1' + 1) (by rw [eval_r30TriEvalZConst]; exact hzd)
        | succ y2' =>
          have h' := triNoZeroSign_sound _ hsh x y1' y2'
          rw [eval_triShiftY1, eval_triShiftZ1] at h'
          have hy1 : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
          have hy2 : ((y2' + 1 : Nat) : Int) = (y2' : Int) + 1 := by push_cast; ring
          rw [hy1, hy2] at hz0; exact h' hz0
  · trivial

/-- `∃y1 ∃y2 ¬∃y3 ∃y4 ¬(a = b)`: `(y3, y4) = (0, 0)` vs `(1, 1)` gives `d11 - d00 = 0` unsat → `.unsat`. -/
private def subst01T4 (c3 c4 : Term 2) (t : Term 4) : Term 2 :=
  subst0T c3 (subst0T (liftTermAtR3 0 c4) t)

private theorem eval_subst01T4 (c3 c4 : Term 2) (t : Term 4) (env : Fin 3 → Nat) :
    (subst01T4 c3 c4 t).eval env =
    t.eval (extendEnv (c4.eval env) (extendEnv (c3.eval env) env)) := by
  unfold subst01T4
  rw [eval_subst0T, eval_subst0T]
  have h : (liftTermAtR3 0 c4).eval (extendEnv (c3.eval env) env) = c4.eval env := by
    induction c4 with
    | zero => rfl
    | var i => rcases i with ⟨i, hi⟩; simp [liftTermAtR3, Term.eval, extendEnv]
    | succ u ih => simp [liftTermAtR3, Term.eval, ih]
    | add u v ihu ihv => simp [liftTermAtR3, Term.eval, ihu, ihv]
    | mul u v ihu ihv => simp [liftTermAtR3, Term.eval, ihu, ihv]
  rw [h]

private def r30ExExNotExExNotEq (a b : Term 4) : Verdict :=
  let d00 := triSub (termToTriPoly (subst01T4 .zero .zero a)) (termToTriPoly (subst01T4 .zero .zero b))
  let d11 := triSub (termToTriPoly (subst01T4 (.succ .zero) (.succ .zero) a))
                    (termToTriPoly (subst01T4 (.succ .zero) (.succ .zero) b))
  let diff := triSub d11 d00
  if triNoZeroSign diff || triNoZeroSign d00 || triNoZeroSign d11 then .unsat else .unknown

private theorem r30ExExNotExExNotEq_sound (a b : Term 4) :
    (r30ExExNotExExNotEq a b).Holds (.ex (.ex (.not (.ex (.ex (.not (.eq a b))))))) := by
  unfold r30ExExNotExExNotEq; dsimp only; split
  · rename_i h
    intro x ⟨y1, y2, hno⟩
    have h00 : a.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
               b.eval (extendEnv 0 (extendEnv 0 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
      by_contra hne; exact hno ⟨0, 0, hne⟩
    have h11 : a.eval (extendEnv 1 (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
               b.eval (extendEnv 1 (extendEnv 1 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
      by_contra hne; exact hno ⟨1, 1, hne⟩
    set d00 := triSub (termToTriPoly (subst01T4 .zero .zero a)) (termToTriPoly (subst01T4 .zero .zero b))
    set d11 := triSub (termToTriPoly (subst01T4 (.succ .zero) (.succ .zero) a))
                      (termToTriPoly (subst01T4 (.succ .zero) (.succ .zero) b))
    have hz00 : triEval d00 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d00, triEval_sub, eval_termToTriPoly, eval_subst01T4, Term.eval, h00]; exact Int.sub_self _
    have hz11 : triEval d11 (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      simp only [d11, triEval_sub, eval_termToTriPoly, eval_subst01T4, Term.eval, h11]; exact Int.sub_self _
    simp only [Bool.or_eq_true] at h
    rcases h with (hd | h0) | h1
    · exact triNoZeroSign_sound _ hd x y1 y2 (by rw [triEval_sub, hz11, hz00]; rfl)
    · exact triNoZeroSign_sound _ h0 x y1 y2 hz00
    · exact triNoZeroSign_sound _ h1 x y1 y2 hz11
  · trivial

/-- `∃y1 ¬∃y2 ∃y3. (¬(a1 = b1) ∧ ¬(a2 = b2))`: parametric `(y2, y3)` in `(x, y1)` → `.unsat`. -/
private def subst23T3 (c2 c3 : Term 1) (t : Term 3) : Term 1 :=
  subst0T c2 (subst0T (liftTermAtR3 0 c3) t)

private theorem eval_subst23T3 (c2 c3 : Term 1) (t : Term 3) (env : Fin 2 → Nat) :
    (subst23T3 c2 c3 t).eval env =
    t.eval (extendEnv (c3.eval env) (extendEnv (c2.eval env) env)) := by
  unfold subst23T3
  rw [eval_subst0T, eval_subst0T]
  have h : (liftTermAtR3 0 c3).eval (extendEnv (c2.eval env) env) = c3.eval env := by
    induction c3 with
    | zero => rfl
    | var i => rcases i with ⟨i, hi⟩; simp [liftTermAtR3, Term.eval, extendEnv]
    | succ u ih => simp [liftTermAtR3, Term.eval, ih]
    | add u v ihu ihv => simp [liftTermAtR3, Term.eval, ihu, ihv]
    | mul u v ihu ihv => simp [liftTermAtR3, Term.eval, ihu, ihv]
  rw [h]

private def r30ExNotExExNotEqAndNotEq (a1 b1 a2 b2 : Term 3) : Verdict :=
  let vx : Term 1 := .var ⟨1, by decide⟩
  let vy : Term 1 := .var ⟨0, by decide⟩
  let sxy : Term 1 := .succ (.add vx vy)
  let cands : List (Term 1 × Term 1) :=
    [(.succ vy, .succ vx), (.succ vx, .succ vy), (sxy, sxy), (.succ .zero, sxy), (sxy, .succ .zero)]
  let ok := cands.any fun p =>
    let d1 := BivPoly.sub (subst23T3 p.1 p.2 a1).toBivPoly (subst23T3 p.1 p.2 b1).toBivPoly
    let d2 := BivPoly.sub (subst23T3 p.1 p.2 a2).toBivPoly (subst23T3 p.1 p.2 b2).toBivPoly
    bivUnsatAll d1 && bivUnsatAll d2
  if ok then .unsat else .unknown

private theorem r30ExNotExExNotEqAndNotEq_sound (a1 b1 a2 b2 : Term 3) :
    (r30ExNotExExNotEqAndNotEq a1 b1 a2 b2).Holds
      (.ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))))))) := by
  unfold r30ExNotExExNotEqAndNotEq; dsimp only; split
  · rename_i h
    rw [List.any_eq_true] at h; obtain ⟨p, _, hp⟩ := h
    rcases (Bool.and_eq_true _ _).mp hp with ⟨h1, h2⟩
    intro x ⟨y1, hno⟩
    set env : Fin 2 → Nat := extendEnv y1 (fun _ => x)
    refine hno ⟨p.1.eval env, p.2.eval env, ?_, ?_⟩
    · intro heq
      have hz : BivPoly.eval (BivPoly.sub (subst23T3 p.1 p.2 a1).toBivPoly (subst23T3 p.1 p.2 b1).toBivPoly) (x : Int) (y1 : Int) = 0 := by
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_subst23T3, eval_subst23T3, heq]
        exact Int.sub_self _
      exact bivUnsatAll_sound _ h1 x y1 hz
    · intro heq
      have hz : BivPoly.eval (BivPoly.sub (subst23T3 p.1 p.2 a2).toBivPoly (subst23T3 p.1 p.2 b2).toBivPoly) (x : Int) (y1 : Int) = 0 := by
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_subst23T3, eval_subst23T3, heq]
        exact Int.sub_self _
      exact bivUnsatAll_sound _ h2 x y1 hz
  · trivial

/-- `∃y1 ∃y2 ¬∃y3. (¬(a1 = b1) ∧ ¬(a2 = b2))`: parametric `y3` in `(x, y1, y2)` → `.unsat`. -/
private def r30ExExNotExNotEqAndNotEq (a1 b1 a2 b2 : Term 3) : Verdict :=
  let vx : Term 2 := .var ⟨2, by decide⟩
  let vy1 : Term 2 := .var ⟨1, by decide⟩
  let vy2 : Term 2 := .var ⟨0, by decide⟩
  let cands : List (Term 2) :=
    [.succ (.add vx (.add vy1 vy2)), .succ (.add vx (.mul vy1 vy2)),
     .succ (.add vy1 vy2), .succ vx, .succ vy2]
  let ok := cands.any fun c =>
    let d1 := triSub (termToTriPoly (subst0T c a1)) (termToTriPoly (subst0T c b1))
    let d2 := triSub (termToTriPoly (subst0T c a2)) (termToTriPoly (subst0T c b2))
    triNoZeroSign d1 && triNoZeroSign d2
  if ok then .unsat else .unknown

private theorem r30ExExNotExNotEqAndNotEq_sound (a1 b1 a2 b2 : Term 3) :
    (r30ExExNotExNotEqAndNotEq a1 b1 a2 b2).Holds
      (.ex (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))))))) := by
  unfold r30ExExNotExNotEqAndNotEq; dsimp only; split
  · rename_i h
    rw [List.any_eq_true] at h; obtain ⟨c, _, hc⟩ := h
    rcases (Bool.and_eq_true _ _).mp hc with ⟨h1, h2⟩
    intro x ⟨y1, y2, hno⟩
    set env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
    refine hno ⟨c.eval env, ?_, ?_⟩
    · intro heq
      have hz : triEval (triSub (termToTriPoly (subst0T c a1)) (termToTriPoly (subst0T c b1))) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T, heq]
        exact Int.sub_self _
      exact triNoZeroSign_sound _ h1 x y1 y2 hz
    · intro heq
      have hz : triEval (triSub (termToTriPoly (subst0T c a2)) (termToTriPoly (subst0T c b2))) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T, heq]
        exact Int.sub_self _
      exact triNoZeroSign_sound _ h2 x y1 y2 hz
  · trivial

/-- `∃y1 ¬∃y2 ∃y3. (a1 = b1 ∧ a2 = b2)`: witness `(x, y1) ∈ (0..2)²` via `bivPairUnsatR28`. -/
private def r30ExNotExExEqAndEq (a1 b1 a2 b2 : Term 3) : Verdict :=
  let q1 := quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1)
  let q2 := quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2)
  match findNatOpt 3 (fun x =>
    (findNatOpt 3 (fun y1 =>
      bivPairUnsatR28 (quadEvalXY1Const (x : Int) (y1 : Int) q1)
                      (quadEvalXY1Const (x : Int) (y1 : Int) q2))).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r30ExNotExExEqAndEq_sound (a1 b1 a2 b2 : Term 3) :
    (r30ExNotExExEqAndEq a1 b1 a2 b2).Holds
      (.ex (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))))) := by
  unfold r30ExNotExExEqAndEq; dsimp only; split
  · rename_i x hfx
    have hx := findNatOpt_sound _ _ hfx
    cases hfy : findNatOpt 3 (fun y1 =>
      bivPairUnsatR28 (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1)))
                      (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2)))) with
    | none => rw [hfy] at hx; cases hx
    | some y1 =>
      have hy := findNatOpt_sound _ _ hfy
      refine ⟨y1, fun ⟨y2, y3, h1, h2⟩ => ?_⟩
      have hz1 : BivPoly.eval (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1))) (y2 : Int) (y3 : Int) = 0 := by
        rw [eval_quadEvalXY1Const, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, h1]; exact Int.sub_self _
      have hz2 : BivPoly.eval (quadEvalXY1Const (x : Int) (y1 : Int) (quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2))) (y2 : Int) (y3 : Int) = 0 := by
        rw [eval_quadEvalXY1Const, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, h2]; exact Int.sub_self _
      exact bivPairUnsatR28_sound _ _ hy y2 y3 hz1 hz2
  · trivial

/-- Evaluate `x := x0` in a `QuadPoly` to get a `TriPoly` in `(y1, y2, y3)`. -/
private def quadEvalXConstR30 (x0 : Int) : QuadPoly → TriPoly
  | [] => []
  | t :: rest => triEvalXConst x0 t :: quadEvalXConstR30 x0 rest

private theorem eval_quadEvalXConstR30 (x0 : Int) (q : QuadPoly) (y1 y2 y3 : Int) :
    triEval (quadEvalXConstR30 x0 q) y1 y2 y3 = quadEval q x0 y1 y2 y3 := by
  induction q with
  | nil => rfl
  | cons t r ih =>
    simp [quadEvalXConstR30, triEval, quadEval, eval_triEvalXConst, ih]

/-- `¬∃y1 ∃y2 ∃y3. (a1 = b1 ∧ a2 = b2)` (incl. prenexed `¬∃∃(EQ∧∃EQ)`):
    at fixed `x ∈ 0..3`, check `triNoZeroSign || triModUnsatR3` on `t1` or `t2`,
    OR `y2 ∈ {0, 1, ≥2}` split with `bivPairUnsatR28` at `0, 1` and `triNoZeroSign` at `≥2` → `.witness x`. -/
private def r30NotExExExEqAndEq (a1 b1 a2 b2 : Term 3) : Verdict :=
  let q1 := quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1)
  let q2 := quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2)
  match findNatOpt 4 (fun x =>
    let t1 := quadEvalXConstR30 (x : Int) q1
    let t2 := quadEvalXConstR30 (x : Int) q2
    triNoZeroSign t1 || triModUnsatR3 t1 ||
    triNoZeroSign t2 || triModUnsatR3 t2 ||
    (bivPairUnsatR28 (triEvalY1Const 0 t1) (triEvalY1Const 0 t2) &&
     bivPairUnsatR28 (triEvalY1Const 1 t1) (triEvalY1Const 1 t2) &&
     (triNoZeroSign (triShiftY1 (triShiftY1 t1)) || triNoZeroSign (triShiftY1 (triShiftY1 t2))))) with
  | some x => .witness x
  | none => .unknown

private theorem r30NotExExExEqAndEq_sound (a1 b1 a2 b2 : Term 3) :
    (r30NotExExExEqAndEq a1 b1 a2 b2).Holds
      (.not (.ex (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))))) := by
  unfold r30NotExExExEqAndEq; dsimp only; split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, y3, h1, h2⟩
    have hz1 : triEval (quadEvalXConstR30 (x : Int) (quadSub (term3ToQuadPoly a1) (term3ToQuadPoly b1))) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
      rw [eval_quadEvalXConstR30, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, h1]; exact Int.sub_self _
    have hz2 : triEval (quadEvalXConstR30 (x : Int) (quadSub (term3ToQuadPoly a2) (term3ToQuadPoly b2))) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
      rw [eval_quadEvalXConstR30, quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, h2]; exact Int.sub_self _
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with (((hu1 | hm1) | hu2) | hm2) | ⟨⟨hp0, hp1⟩, hp2⟩
    · exact triNoZeroSign_sound _ hu1 y1 y2 y3 hz1
    · exact triModUnsatR3_sound _ hm1 y1 y2 y3 hz1
    · exact triNoZeroSign_sound _ hu2 y1 y2 y3 hz2
    · exact triModUnsatR3_sound _ hm2 y1 y2 y3 hz2
    · cases y2 with
      | zero => exact bivPairUnsatR28_sound _ _ hp0 y1 y3 (by rw [eval_triEvalY1Const]; exact hz1) (by rw [eval_triEvalY1Const]; exact hz2)
      | succ y2' => cases y2' with
        | zero => exact bivPairUnsatR28_sound _ _ hp1 y1 y3 (by rw [eval_triEvalY1Const]; exact hz1) (by rw [eval_triEvalY1Const]; exact hz2)
        | succ y2'' =>
          have hc : ((y2'' + 2 : Nat) : Int) = (y2'' : Int) + 1 + 1 := by push_cast; ring
          rcases hp2 with h1' | h2'
          · have h' := triNoZeroSign_sound _ h1' y1 y2'' y3
            rw [eval_triShiftY1, eval_triShiftY1] at h'
            rw [hc] at hz1; exact h' hz1
          · have h' := triNoZeroSign_sound _ h2' y1 y2'' y3
            rw [eval_triShiftY1, eval_triShiftY1] at h'
            rw [hc] at hz2; exact h' hz2
  · trivial

/-- `¬∃y1 ∃y2 ¬∃y3. a = b` (`∃x ∀y1 y2 ∃y3. a = b`):
    if `a - b = c0(x, y1, y2) + b0 * y3²` with `b0 = ±1` and two pairs `(y1a, y2a)`, `(y1b, y2b)` in `(0..2)²`
    have `c0(x, y1b, y2b) = 2 * c0(x, y1a, y2a)` and `c0(x, y1a, y2a) ≠ 0` (`polyNoNatRoot`) → `.unsat`!
    Also check `.witness x` for `x ∈ 0..3` when `a - b` is linear in `y3` (`±1` or `±2` with even/nonneg RHS). -/
private def r30NotExExNotExEqCheck (a b : Term 3) : Bool :=
  let pairs : List (Nat × Nat) := [(1, 0), (0, 1), (1, 1), (1, 2), (2, 1)]
  match quadSub (term3ToQuadPoly a) (term3ToQuadPoly b) with
  | c0 :: c1 :: c2 :: rest =>
    if !(quadIsZero rest && c1.all bivIsZero) then false
    else
      let c2IsUnit := match c2 with
        | b0 :: br =>
          br.all bivIsZero &&
          match bivAsConst b0 with
          | some s => s == 1 || s == -1
          | none => false
        | _ => false
      if !c2IsUnit then false
      else
        pairs.any fun pA =>
          pairs.any fun pB =>
            let p1 := bivEvalY (pA.1 : Int) (r30ExExNotExNotEq.triEvalZConst (pA.2 : Int) c0)
            let p2 := bivEvalY (pB.1 : Int) (r30ExExNotExNotEq.triEvalZConst (pB.2 : Int) c0)
            polyNoNatRoot p1 && polyIsZeroR28 (Poly.sub p2 (Poly.scale 2 p1))
  | _ => false

private def r30NotExExNotExEq (a b : Term 3) : Verdict :=
  if r30NotExExNotExEqCheck a b then .unsat
  else
    let q := quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)
    match findNatOpt 4 (fun x =>
      match quadEvalXConstR30 (x : Int) q with
      | c0 :: c1 :: rest =>
        if !rest.all bivIsZero then false
        else match bivAsConst c1 with
          | some 1 => bivAllNonNegR28 (BivPoly.neg c0)
          | some (-1) => bivAllNonNegR28 c0
          | some 2 => bivAllNonNegR28 (BivPoly.neg c0) && (BivPoly.neg c0).all (fun p => p.all (fun c => c % 2 == 0))
          | some (-2) => bivAllNonNegR28 c0 && c0.all (fun p => p.all (fun c => c % 2 == 0))
          | _ => false
      | _ => false) with
    | some x => .witness x
    | none => .unknown

private theorem r30NotExExNotExEq_sound (a b : Term 3) :
    (r30NotExExNotExEq a b).Holds (.not (.ex (.ex (.not (.ex (.eq a b)))))) := by
  unfold r30NotExExNotExEq; split
  · rename_i hu
    unfold r30NotExExNotExEqCheck at hu
    cases hd : quadSub (term3ToQuadPoly a) (term3ToQuadPoly b) with
    | nil => rw [hd] at hu; cases hu
    | cons c0 r0 => cases r0 with
      | nil => rw [hd] at hu; cases hu
      | cons c1 r1 => cases r1 with
        | nil => rw [hd] at hu; cases hu
        | cons c2 rest =>
          rw [hd] at hu; dsimp only at hu; split at hu
          · cases hu
          · rename_i hrc; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hrc
            cases hc2 : c2 with
            | nil => rw [hc2] at hu; cases hu
            | cons b0 br =>
              rw [hc2] at hu; dsimp only at hu
              cases hbr : br.all bivIsZero with
              | false => simp only [hbr] at hu; cases hu
              | true =>
                simp only [hbr] at hu
                cases hb0 : bivAsConst b0 with
                | none => simp only [hb0] at hu; cases hu
                | some s =>
                  simp only [hb0] at hu
                  have hs1 : s = 1 ∨ s = -1 := by
                    by_cases h1 : s = 1
                    · left; exact h1
                    · by_cases h2 : s = -1
                      · right; exact h2
                      · exfalso
                        have hf : (s == 1 || s == -1) = false := by simp [h1, h2]
                        simp only [hf, Bool.and_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hu
                  have hu' : ([(1, 0), (0, 1), (1, 1), (1, 2), (2, 1)] : List (Nat × Nat)).any (fun pA =>
                      ([(1, 0), (0, 1), (1, 1), (1, 2), (2, 1)] : List (Nat × Nat)).any fun pB =>
                        let p1 := bivEvalY (pA.1 : Int) (r30ExExNotExNotEq.triEvalZConst (pA.2 : Int) c0)
                        let p2 := bivEvalY (pB.1 : Int) (r30ExExNotExNotEq.triEvalZConst (pB.2 : Int) c0)
                        polyNoNatRoot p1 && polyIsZeroR28 (Poly.sub p2 (Poly.scale 2 p1))) = true := by
                    rcases hs1 with rfl | rfl
                    · simp only [beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu; exact hu
                    · simp only [beq_self_eq_true, Bool.or_true, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu; exact hu
                  rw [List.any_eq_true] at hu'; obtain ⟨pA, _, hu'⟩ := hu'
                  rw [List.any_eq_true] at hu'; obtain ⟨pB, _, hu'⟩ := hu'
                  rcases (Bool.and_eq_true _ _).mp hu' with ⟨hnr, h2eq⟩
                  intro x hno
                  have hex : ∀ y1 y2 : Nat, ∃ y3 : Nat,
                      triEval c0 (x : Int) (y1 : Int) (y2 : Int) + (y3 : Int) * (y3 : Int) * s = 0 := by
                    intro y1 y2
                    have h3 : ∃ y3, a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
                                    b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
                      by_contra hne; exact hno ⟨y1, y2, hne⟩
                    obtain ⟨y3, heq⟩ := h3
                    refine ⟨y3, ?_⟩
                    have hz : quadEval (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
                      rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly, heq]; exact Int.sub_self _
                    rw [hd, hc2] at hz
                    have hbr0 := triIsZero_sound br hbr (x : Int) (y1 : Int) (y2 : Int)
                    have hb0s := bivAsConst_sound b0 s hb0 (x : Int) (y1 : Int)
                    simp only [quadEval, quadIsZero_sound rest hrc.1, triIsZero_sound c1 hrc.2,
                        triEval, hbr0, hb0s, mul_zero, add_zero, zero_add] at hz
                    linarith
                  obtain ⟨u, hu3⟩ := hex pA.1 pA.2
                  obtain ⟨v, hv3⟩ := hex pB.1 pB.2
                  have h1nz : triEval c0 (x : Int) (pA.1 : Int) (pA.2 : Int) ≠ 0 := by
                    intro hz
                    exact polyNoNatRoot_sound _ hnr x (by rw [eval_bivEvalY, eval_r30TriEvalZConst]; exact hz)
                  have h2rel : triEval c0 (x : Int) (pB.1 : Int) (pB.2 : Int) =
                      2 * triEval c0 (x : Int) (pA.1 : Int) (pA.2 : Int) := by
                    have hz := polyIsZeroR28_sound _ h2eq (x : Int)
                    rw [Poly.eval_sub, Poly.eval_scale, eval_bivEvalY, eval_bivEvalY,
                        eval_r30TriEvalZConst, eval_r30TriEvalZConst] at hz
                    linarith
                  have hsq : 2 * ((u : Int) * (u : Int)) = (v : Int) * (v : Int) := by
                    rcases hs1 with rfl | rfl <;> linarith
                  have hnat : 2 * (u * u) = v * v := by exact_mod_cast hsq
                  have hupos : 0 < u := by
                    rcases Nat.eq_zero_or_pos u with rfl | hp
                    · simp at hu3; exact absurd hu3 h1nz
                    · exact hp
                  exact not_two_mul_sq_eq_sq u v hupos hnat
  · dsimp only
    cases hf : findNatOpt 4 (fun x =>
      match quadEvalXConstR30 (x : Int) (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) with
      | c0 :: c1 :: rest =>
        if !rest.all bivIsZero then false
        else match bivAsConst c1 with
          | some 1 => bivAllNonNegR28 (BivPoly.neg c0)
          | some (-1) => bivAllNonNegR28 c0
          | some 2 => bivAllNonNegR28 (BivPoly.neg c0) && (BivPoly.neg c0).all (fun p => p.all (fun c => c % 2 == 0))
          | some (-2) => bivAllNonNegR28 c0 && c0.all (fun p => p.all (fun c => c % 2 == 0))
          | _ => false
      | _ => false) with
    | none => trivial
    | some x =>
      have hx := findNatOpt_sound _ _ hf
      have bivEven : ∀ (b : BivPoly), b.all (fun p => p.all (fun c => c % 2 == 0)) = true →
          ∀ (u v : Int), BivPoly.eval b u v % 2 = 0 := by
        intro bp hbp u v
        have polyEven : ∀ (p : Poly), p.all (fun c => c % 2 == 0) = true → Poly.eval p u % 2 = 0 := by
          intro p hp; induction p with
          | nil => rfl
          | cons c r ihr =>
            simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
            simp only [Poly.eval]; rw [Int.add_emod, Int.mul_emod, hp.1, ihr hp.2]; simp
        induction bp with
        | nil => rfl
        | cons p r ihr =>
          simp only [List.all_cons, Bool.and_eq_true] at hbp
          simp only [BivPoly.eval]; rw [Int.add_emod, Int.mul_emod, polyEven p hbp.1, ihr hbp.2]; simp
      intro ⟨y1, y2, hno⟩
      cases ht : quadEvalXConstR30 (x : Int) (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) with
      | nil => rw [ht] at hx; cases hx
      | cons c0 r0 => cases r0 with
        | nil => rw [ht] at hx; cases hx
        | cons c1 rest =>
          rw [ht] at hx; dsimp only at hx; split at hx
          · cases hx
          · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
            cases hc1 : bivAsConst c1 with
            | none => rw [hc1] at hx; cases hx
            | some s =>
              rw [hc1] at hx
              have hc1s := bivAsConst_sound c1 s hc1 (y1 : Int) (y2 : Int)
              have finish : ∀ y3 : Nat, BivPoly.eval c0 (y1 : Int) (y2 : Int) + (y3 : Int) * s = 0 → False := by
                intro y3 hlin
                have hz : quadEval (quadSub (term3ToQuadPoly a) (term3ToQuadPoly b)) (x : Int) (y1 : Int) (y2 : Int) (y3 : Int) = 0 := by
                  rw [← eval_quadEvalXConstR30, ht]
                  have hr0 := triIsZero_sound rest hrest (y1 : Int) (y2 : Int) (y3 : Int)
                  simp only [triEval, hr0, hc1s, mul_zero, add_zero]; exact hlin
                rw [quadEval_sub, eval_term3ToQuadPoly, eval_term3ToQuadPoly] at hz
                exact hno ⟨y3, Int.ofNat.inj (Int.sub_eq_zero.mp hz)⟩
              match s with
              | Int.ofNat 1 =>
                have hnn := bivAllNonNegR28_sound _ hx y1 y2
                set y3 := (BivPoly.eval (BivPoly.neg c0) (y1 : Int) (y2 : Int)).toNat
                have hy3 : (y3 : Int) = -BivPoly.eval c0 (y1 : Int) (y2 : Int) := by
                  rw [← BivPoly.eval_neg]; exact Int.toNat_of_nonneg hnn
                exact finish y3 (by rw [hy3]; change _ + _ * 1 = 0; ring)
              | Int.negSucc 0 =>
                have hnn := bivAllNonNegR28_sound _ hx y1 y2
                set y3 := (BivPoly.eval c0 (y1 : Int) (y2 : Int)).toNat
                have hy3 : (y3 : Int) = BivPoly.eval c0 (y1 : Int) (y2 : Int) := Int.toNat_of_nonneg hnn
                exact finish y3 (by rw [hy3]; change _ + _ * (-1) = 0; ring)
              | Int.ofNat 2 =>
                rcases (Bool.and_eq_true _ _).mp hx with ⟨hnn, hev⟩
                have hnn' := bivAllNonNegR28_sound _ hnn y1 y2
                have hev' := bivEven _ hev (y1 : Int) (y2 : Int)
                set y3 := (BivPoly.eval (BivPoly.neg c0) (y1 : Int) (y2 : Int) / 2).toNat
                have hdiv : 2 * (y3 : Int) = -BivPoly.eval c0 (y1 : Int) (y2 : Int) := by
                  have hnn2 : 0 ≤ BivPoly.eval (BivPoly.neg c0) (y1 : Int) (y2 : Int) / 2 := by omega
                  change 2 * ((BivPoly.eval (BivPoly.neg c0) (y1 : Int) (y2 : Int) / 2).toNat : Int) = _
                  rw [Int.toNat_of_nonneg hnn2, ← BivPoly.eval_neg]; omega
                exact finish y3 (by change _ + (y3 : Int) * 2 = 0; linarith)
              | Int.negSucc 1 =>
                rcases (Bool.and_eq_true _ _).mp hx with ⟨hnn, hev⟩
                have hnn' := bivAllNonNegR28_sound _ hnn y1 y2
                have hev' := bivEven _ hev (y1 : Int) (y2 : Int)
                set y3 := (BivPoly.eval c0 (y1 : Int) (y2 : Int) / 2).toNat
                have hdiv : 2 * (y3 : Int) = BivPoly.eval c0 (y1 : Int) (y2 : Int) := by
                  have hnn2 : 0 ≤ BivPoly.eval c0 (y1 : Int) (y2 : Int) / 2 := by omega
                  change 2 * ((BivPoly.eval c0 (y1 : Int) (y2 : Int) / 2).toNat : Int) = _
                  rw [Int.toNat_of_nonneg hnn2]; omega
                exact finish y3 (by change _ + (y3 : Int) * (-2) = 0; linarith)
              | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc (_ + 2) => cases hx

private def verdictRound30 : Formula 0 → Verdict
  | .ex (.and (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))) (.eq a3 b3)) =>
      r30ExNotEqAndNotEqAndEq a1 b1 a2 b2 a3 b3
  | .not (.ex (.not (.ex (.not (.eq a b))))) => r30NotExNotExNotEqUnsat a b
  | .ex (.ex (.not (.ex (.not (.eq a b))))) => r30ExExNotExNotEq a b
  | .ex (.ex (.not (.ex (.ex (.not (.eq a b)))))) => r30ExExNotExExNotEq a b
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
      r30ExNotExExNotEqAndNotEq a1 b1 a2 b2
  | .ex (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
      r30ExExNotExNotEqAndNotEq a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) =>
      r30ExNotExExEqAndEq a1 b1 a2 b2
  | .not (.ex (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) =>
      r30NotExExExEqAndEq a1 b1 a2 b2
  | .not (.ex (.ex (.not (.ex (.eq a b))))) => r30NotExExNotExEq a b
  | _ => .unknown

private theorem verdictRound30_sound (φ : Formula 0) : (verdictRound30 φ).Holds φ := by
  match φ with
  | .ex (.and (.and (.not (.eq a1 b1)) (.not (.eq a2 b2))) (.eq a3 b3)) =>
      exact r30ExNotEqAndNotEqAndEq_sound a1 b1 a2 b2 a3 b3
  | .not (.ex (.not (.ex (.not (.eq a b))))) => exact r30NotExNotExNotEqUnsat_sound a b
  | .ex (.ex (.not (.ex (.not (.eq a b))))) => exact r30ExExNotExNotEq_sound a b
  | .ex (.ex (.not (.ex (.ex (.not (.eq a b)))))) => exact r30ExExNotExExNotEq_sound a b
  | .ex (.not (.ex (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
      exact r30ExNotExExNotEqAndNotEq_sound a1 b1 a2 b2
  | .ex (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
      exact r30ExExNotExNotEqAndNotEq_sound a1 b1 a2 b2
  | .ex (.not (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) =>
      exact r30ExNotExExEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2))))) =>
      exact r30NotExExExEqAndEq_sound a1 b1 a2 b2
  | .not (.ex (.ex (.not (.ex (.eq a b))))) => exact r30NotExExNotExEq_sound a b
  | .eq _ _ | .and _ _
  | .ex (.eq _ _)
  | .ex (.and (.eq _ _) _) | .ex (.and (.not _) _) | .ex (.and (.ex _) _)
  | .ex (.and (.and (.eq _ _) _) _) | .ex (.and (.and (.and _ _) _) _) | .ex (.and (.and (.ex _) _) _)
  | .ex (.and (.and (.not (.eq _ _)) (.eq _ _)) _) | .ex (.and (.and (.not (.eq _ _)) (.and _ _)) _) | .ex (.and (.and (.not (.eq _ _)) (.ex _)) _)
  | .ex (.and (.and (.not (.eq _ _)) (.not (.eq _ _))) (.not _)) | .ex (.and (.and (.not (.eq _ _)) (.not (.eq _ _))) (.and _ _)) | .ex (.and (.and (.not (.eq _ _)) (.not (.eq _ _))) (.ex _))
  | .ex (.and (.and (.not (.eq _ _)) (.not (.not _))) _) | .ex (.and (.and (.not (.eq _ _)) (.not (.and _ _))) _) | .ex (.and (.and (.not (.eq _ _)) (.not (.ex _))) _)
  | .ex (.and (.and (.not (.not _)) _) _) | .ex (.and (.and (.not (.and _ _)) _) _) | .ex (.and (.and (.not (.ex _)) _) _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.eq _ _)))) | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.and (.eq _ _) (.not _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.eq _ _) (.ex _)))))
  | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.eq _ _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.not (.not _)))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.not (.and _ _)))))) | .ex (.not (.ex (.ex (.and (.not (.eq _ _)) (.not (.ex _))))))
  | .ex (.not (.ex (.ex (.and (.not (.not _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.and _ _)) _)))) | .ex (.not (.ex (.ex (.and (.not (.ex _)) _))))
  | .ex (.not (.ex (.ex (.and (.and _ _) _)))) | .ex (.not (.ex (.ex (.and (.ex _) _))))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.eq _ _))))
  | .ex (.ex (.not (.ex (.not (.not _))))) | .ex (.ex (.not (.ex (.not (.and _ _))))) | .ex (.ex (.not (.ex (.not (.ex _)))))
  | .ex (.ex (.not (.ex (.ex (.eq _ _))))) | .ex (.ex (.not (.ex (.ex (.and _ _))))) | .ex (.ex (.not (.ex (.ex (.ex _)))))
  | .ex (.ex (.not (.ex (.ex (.not (.not _)))))) | .ex (.ex (.not (.ex (.ex (.not (.and _ _)))))) | .ex (.ex (.not (.ex (.ex (.not (.ex _))))))
  | .ex (.ex (.not (.ex (.and (.eq _ _) _)))) | .ex (.ex (.not (.ex (.and (.and _ _) _)))) | .ex (.ex (.not (.ex (.and (.ex _) _))))
  | .ex (.ex (.not (.ex (.and (.not (.eq _ _)) (.eq _ _))))) | .ex (.ex (.not (.ex (.and (.not (.eq _ _)) (.and _ _))))) | .ex (.ex (.not (.ex (.and (.not (.eq _ _)) (.ex _)))))
  | .ex (.ex (.not (.ex (.and (.not (.eq _ _)) (.not (.not _)))))) | .ex (.ex (.not (.ex (.and (.not (.eq _ _)) (.not (.and _ _)))))) | .ex (.ex (.not (.ex (.and (.not (.eq _ _)) (.not (.ex _))))))
  | .ex (.ex (.not (.ex (.and (.not (.not _)) _)))) | .ex (.ex (.not (.ex (.and (.not (.and _ _)) _)))) | .ex (.ex (.not (.ex (.and (.not (.ex _)) _))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _))))) | .not (.ex (.not (.ex (.not (.ex _)))))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.not _))))) | .not (.ex (.ex (.not (.ex (.and _ _))))) | .not (.ex (.ex (.not (.ex (.ex _)))))
  | .not (.ex (.ex (.ex (.eq _ _)))) | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.ex _))))
  | .not (.ex (.ex (.ex (.and (.eq _ _) (.not _))))) | .not (.ex (.ex (.ex (.and (.eq _ _) (.and _ _))))) | .not (.ex (.ex (.ex (.and (.eq _ _) (.ex _)))))
  | .not (.ex (.ex (.ex (.and (.not _) _)))) | .not (.ex (.ex (.ex (.and (.and _ _) _)))) | .not (.ex (.ex (.ex (.and (.ex _) _)))) =>
    simp [verdictRound30, Verdict.Holds, Verdict.HoldsP]

/-! ## Round 31 (`v31`): General Vieta-jumping decider for `∃y1 ∃y2. a = b` -/

private def vietaCheckOneU (linOther kMin t bigR u : Int) : Bool :=
  if u ≤ t then true
  else if bigR % u != 0 then true
  else
    let q := bigR / u
    let kt := u + linOther - q
    kt % t != 0 || decide (kt / t < kMin)

private def vietaCheckOneT (linSelf linOther r kMin t : Int) : Bool :=
  let bigR := r - t * t - linSelf * t
  if bigR < 0 then true
  else if bigR == 0 || decide (bigR > 200) then false
  else allNatLtR28 bigR.toNat (fun j => vietaCheckOneU linOther kMin t bigR (j + 1 : Int))

private def vietaCheckSide (linSelf linOther r kMin : Int) : Bool :=
  match findNatOpt 12 (fun t0 =>
    decide (0 < (t0 + 1 : Int) * (t0 + 1 : Int) + linSelf * (t0 + 1 : Int) - r) &&
    decide (0 ≤ 2 * (t0 + 1 : Int) + linSelf)) with
  | none => false
  | some t0 =>
    allNatLtR28 t0 (fun idx => vietaCheckOneT linSelf linOther r kMin (idx + 1 : Int))

private theorem vietaCheckSide_sound (linSelf linOther r kMin : Int)
    (h : vietaCheckSide linSelf linOther r kMin = true)
    (t u k : Int) (ht : 1 ≤ t) (hu : t < u) (hk : kMin ≤ k)
    (heq : u * u + t * t + linOther * u + linSelf * t - k * u * t = r) :
    0 < t * t + linSelf * t - r := by
  unfold vietaCheckSide at h
  cases hf : findNatOpt 12 (fun t0 =>
    decide (0 < (t0 + 1 : Int) * (t0 + 1 : Int) + linSelf * (t0 + 1 : Int) - r) &&
    decide (0 ≤ 2 * (t0 + 1 : Int) + linSelf)) with
  | none => rw [hf] at h; cases h
  | some t0 =>
    rw [hf] at h
    have ht0 := findNatOpt_sound _ _ hf
    rcases (Bool.and_eq_true _ _).mp ht0 with ⟨hpos, hlin⟩
    simp only [decide_eq_true_eq] at hpos hlin
    by_cases hge : (t0 + 1 : Int) ≤ t
    · set d : Int := t - (t0 + 1 : Int)
      have hd : 0 ≤ d := by omega
      have ht_eq : t = (t0 + 1 : Int) + d := by omega
      rw [ht_eq]
      nlinarith
    · have hlt : t.toNat - 1 < t0 := by omega
      have hok := allNatLtR28_sound t0 _ h (t.toNat - 1) hlt
      have hteq : (((t.toNat - 1 : Nat) : Int) + 1 : Int) = t := by omega
      rw [hteq] at hok
      unfold vietaCheckOneT at hok
      dsimp only at hok
      set bigR : Int := r - t * t - linSelf * t
      split at hok
      · omega
      · split at hok
        · cases hok
        · rename_i hneg hbad
          have hbigR_pos : 0 < bigR := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
            omega
          have hmul : u * (k * t - linOther - u) = -bigR := by
            simp only [bigR]; linarith
          have hmul' : u * (u + linOther - k * t) = bigR := by linarith
          have hpos_q : 1 ≤ u + linOther - k * t := by nlinarith
          have hu_le : u ≤ bigR := by nlinarith
          have hj_lt : (u.toNat - 1) < bigR.toNat := by omega
          have hju := allNatLtR28_sound bigR.toNat _ hok (u.toNat - 1) hj_lt
          have hueq : (((u.toNat - 1 : Nat) : Int) + 1 : Int) = u := by omega
          rw [hueq] at hju
          unfold vietaCheckOneU at hju
          have hnotle : ¬ (u ≤ t) := by omega
          simp only [hnotle, ↓reduceIte] at hju
          have hdvd : bigR % u = 0 := by
            have h' : bigR = u * (u + linOther - k * t) := hmul'.symm
            rw [h', Int.mul_emod_right]
          have hq_eq : bigR / u = u + linOther - k * t := by
            have h' : bigR = u * (u + linOther - k * t) := hmul'.symm
            rw [h', Int.mul_ediv_cancel_left _ (by omega)]
          have hnotbne : (bigR % u != 0) = false := by simp [hdvd]
          simp only [hnotbne, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hju
          have hkt : u + linOther - bigR / u = k * t := by rw [hq_eq]; ring
          rw [hkt] at hju
          rcases hju with hmod | hlt_k
          · exact absurd (Int.mul_emod_left k t) hmod
          · rw [Int.mul_ediv_cancel _ (by omega)] at hlt_k; omega

private def vietaJumpingCheck (α β r kMin : Int) : Bool :=
  let km2 := kMin - 2
  let ab := α + β
  let d0 := km2 - ab + r
  let d1 := 2 * km2 - ab
  decide (3 ≤ kMin) && decide (0 < r) &&
  (decide (0 < d0 && 0 ≤ d1) || decide (ab * ab < 4 * km2 * r)) &&
  decide (α ≤ 2) && decide (β ≤ 2) &&
  decide (0 < (2 - α) + r + 1) && decide (0 < (2 - β) + r + 1) &&
  vietaCheckSide β α r kMin &&
  vietaCheckSide α β r kMin

private theorem vietaJumpingCheck_sound (α β r kMin : Int) (h : vietaJumpingCheck α β r kMin = true)
    (m c k : Nat) (hm : 1 ≤ m) (hc : 1 ≤ c) (hk : kMin ≤ (k : Int)) :
    (m : Int) * (m : Int) + (c : Int) * (c : Int) + α * (m : Int) + β * (c : Int) -
      (k : Int) * (m : Int) * (c : Int) ≠ r := by
  unfold vietaJumpingCheck at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hk3, hr0⟩, hdiag⟩, ha2⟩, hb2⟩, ha_up⟩, hb_up⟩, hside_c⟩, hside_m⟩
  have hmain : ∀ s : Nat, ∀ m c : Nat, m + c = s → 1 ≤ m → 1 ≤ c →
      (m : Int) * (m : Int) + (c : Int) * (c : Int) + α * (m : Int) + β * (c : Int) -
        (k : Int) * (m : Int) * (c : Int) ≠ r := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro m c hsum hm hc heq
      rcases Nat.lt_trichotomy c m with hcm | hcm | hmc
      · -- Case `m > c`
        have hpos := vietaCheckSide_sound β α r kMin hside_c (c : Int) (m : Int) (k : Int)
          (by omega) (by omega) hk heq
        set m' : Int := (k : Int) * (c : Int) - α - (m : Int)
        have hprod : m' * (m : Int) = (c : Int) * (c : Int) + β * (c : Int) - r := by
          simp only [m']; linarith
        have hm'_pos : 1 ≤ m' := by nlinarith only [hpos, hprod, hm]
        have hm'_lt : m' < (m : Int) := by
          have hge : (c : Int) + 1 ≤ (m : Int) := by omega
          have hsq : ((c : Int) + 1) * ((c : Int) + 1) ≤ (m : Int) * (m : Int) := by nlinarith only [hge]
          have hc1 : 1 ≤ (c : Int) := by omega
          have hub : (c : Int) * (c : Int) + β * (c : Int) - r < ((c : Int) + 1) * ((c : Int) + 1) := by
            nlinarith only [hb2, hb_up, hc1]
          nlinarith only [hprod, hsq, hub, hm]
        set m'N : Nat := m'.toNat
        have hm'N : (m'N : Int) = m' := Int.toNat_of_nonneg (by omega)
        have heq' : (m'N : Int) * (m'N : Int) + (c : Int) * (c : Int) + α * (m'N : Int) + β * (c : Int) -
            (k : Int) * (m'N : Int) * (c : Int) = r := by
          rw [hm'N]; simp only [m']; linarith
        exact ih (m'N + c) (by omega) m'N c rfl (by omega) hc heq'
      · -- Case `m = c`
        subst hcm
        have hge : (c : Int) * (c : Int) * (kMin - 2) - (α + β) * (c : Int) + r ≤ 0 := by
          have hc1 : 1 ≤ (c : Int) := by omega
          have hcc : 0 ≤ (c : Int) * (c : Int) := by nlinarith only [hc1]
          nlinarith only [heq, hk, hcc]
        rcases hdiag with ⟨hd0, hd1⟩ | hdisc
        · set u : Int := (c : Int) - 1
          have hu : 0 ≤ u := by omega
          have hc_eq : (c : Int) = u + 1 := by omega
          rw [hc_eq] at hge
          have hkm2 : 0 ≤ kMin - 2 := by omega
          have hu2 : 0 ≤ u * u * (kMin - 2) := by
            have : 0 ≤ u * u := mul_self_nonneg u
            exact mul_nonneg this hkm2
          nlinarith only [hge, hd0, hd1, hu, hu2]
        · have hkm2 : 0 < kMin - 2 := by omega
          have hsq : 0 ≤ (2 * (kMin - 2) * (c : Int) - (α + β)) * (2 * (kMin - 2) * (c : Int) - (α + β)) :=
            mul_self_nonneg _
          nlinarith only [hge, hdisc, hkm2, hsq]
      · -- Case `c > m`
        have heq_sw : (c : Int) * (c : Int) + (m : Int) * (m : Int) + β * (c : Int) + α * (m : Int) -
            (k : Int) * (c : Int) * (m : Int) = r := by linarith
        have hpos := vietaCheckSide_sound α β r kMin hside_m (m : Int) (c : Int) (k : Int)
          (by omega) (by omega) hk heq_sw
        set c' : Int := (k : Int) * (m : Int) - β - (c : Int)
        have hprod : c' * (c : Int) = (m : Int) * (m : Int) + α * (m : Int) - r := by
          simp only [c']; linarith
        have hc'_pos : 1 ≤ c' := by nlinarith only [hpos, hprod, hc]
        have hc'_lt : c' < (c : Int) := by
          have hge : (m : Int) + 1 ≤ (c : Int) := by omega
          have hsq : ((m : Int) + 1) * ((m : Int) + 1) ≤ (c : Int) * (c : Int) := by nlinarith only [hge]
          have hm1 : 1 ≤ (m : Int) := by omega
          have hub : (m : Int) * (m : Int) + α * (m : Int) - r < ((m : Int) + 1) * ((m : Int) + 1) := by
            nlinarith only [ha2, ha_up, hm1]
          nlinarith only [hprod, hsq, hub, hc]
        set c'N : Nat := c'.toNat
        have hc'N : (c'N : Int) = c' := Int.toNat_of_nonneg (by omega)
        have heq' : (m : Int) * (m : Int) + (c'N : Int) * (c'N : Int) + α * (m : Int) + β * (c'N : Int) -
            (k : Int) * (m : Int) * (c'N : Int) = r := by
          rw [hc'N]; simp only [c']; linarith
        exact ih (m + c'N) (by omega) m c'N rfl hm (by omega) heq'
  exact hmain (m + c) m c rfl hm hc

/-- Check if `d : TriPoly` in `(a, c, b)` has the Vieta-jumping form
    `a² + (2 - s_b)*a*c + (2 - s_b)*c² + α*a + (α + β)*c - r - b*c*(a + c) = 0`! -/
private def triVietaCheck (d : TriPoly) : Bool :=
  match d with
  | d0 :: d1 :: rest =>
    if !rest.all bivIsZero then false
    else if !bivIsZero (BivPoly.sub d1 [[], [0, -1], [-1]]) then false
    else
      -- Extract `r, α, β, s_b` from `d0` (in `(a, c)`):
      let c0 := match d0 with | p :: _ => p | [] => []
      let c1 := match d0 with | _ :: p :: _ => p | _ => []
      let r := -(match c0 with | v :: _ => v | [] => 0)
      let α := match c0 with | _ :: v :: _ => v | _ => 0
      let αβ := match c1 with | v :: _ => v | [] => 0
      let twoSubSb := match c1 with | _ :: v :: _ => v | _ => 0
      let β := αβ - α
      let sB := 2 - twoSubSb
      let expected : BivPoly := [[-r, α, 1], [α + β, 2 - sB], [2 - sB]]
      if !bivIsZero (BivPoly.sub d0 expected) then false
      else if !bivUnsatSplit012 (triEvalY1Const 0 d) then false
      else if sB ≥ 3 then vietaJumpingCheck α β r sB
      else if sB == 2 then
        bivUnsatSplit012 (r30ExExNotExNotEq.triEvalZConst 0 d) &&
        vietaJumpingCheck α β r 3
      else false
  | _ => false

private theorem triVietaCheck_sound (d : TriPoly) (h : triVietaCheck d = true)
    (a c b : Nat) (hz : triEval d (a : Int) (c : Int) (b : Int) = 0) : False := by
  unfold triVietaCheck at h
  cases d with
  | nil => cases h
  | cons d0 r0 => cases r0 with
    | nil => cases h
    | cons d1 rest =>
      dsimp only at h
      split at h
      · cases h
      · rename_i hrest; simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        split at h
        · cases h
        · rename_i hd1; simp only [Bool.not_eq_true', Bool.not_eq_false] at hd1
          set c0 := match d0 with | p :: _ => p | [] => []
          set c1 := match d0 with | _ :: p :: _ => p | _ => []
          set r := -(match c0 with | v :: _ => v | [] => 0)
          set α := match c0 with | _ :: v :: _ => v | _ => 0
          set αβ := match c1 with | v :: _ => v | [] => 0
          set twoSubSb := match c1 with | _ :: v :: _ => v | _ => 0
          set β := αβ - α
          set sB := 2 - twoSubSb
          set expected : BivPoly := [[-r, α, 1], [α + β, 2 - sB], [2 - sB]]
          split at h
          · cases h
          · rename_i hd0; simp only [Bool.not_eq_true', Bool.not_eq_false] at hd0
            split at h
            · cases h
            · rename_i hc0u; simp only [Bool.not_eq_true', Bool.not_eq_false] at hc0u
              have hc_pos : 1 ≤ c := by
                cases c with
                | zero => exact False.elim (bivUnsatSplit012_sound _ hc0u a b (by rw [eval_triEvalY1Const]; exact hz))
                | succ _ => omega
              have hd1_eq : BivPoly.eval d1 (a : Int) (c : Int) = -((c : Int) * ((a : Int) + (c : Int))) := by
                have h0 := bivIsZero_sound _ hd1 (a : Int) (c : Int)
                rw [BivPoly.eval_sub] at h0
                simp only [BivPoly.eval, Poly.eval] at h0; linarith
              have hd0_eq : BivPoly.eval d0 (a : Int) (c : Int) =
                  ((a : Int) + (c : Int)) * ((a : Int) + (c : Int)) + (c : Int) * (c : Int) +
                  α * ((a : Int) + (c : Int)) + β * (c : Int) - sB * ((a : Int) + (c : Int)) * (c : Int) - r := by
                have h0 := bivIsZero_sound _ hd0 (a : Int) (c : Int)
                rw [BivPoly.eval_sub] at h0
                simp only [expected, BivPoly.eval, Poly.eval] at h0; linarith
              have hr0 := triIsZero_sound rest hrest (a : Int) (c : Int) (b : Int)
              simp only [triEval, hr0, mul_zero, add_zero] at hz
              rw [hd0_eq, hd1_eq] at hz
              split at h
              · rename_i hsb3
                set kN : Nat := ((b : Int) + sB).toNat
                have hkN : (kN : Int) = (b : Int) + sB := Int.toNat_of_nonneg (by omega)
                have hveq : ((a + c : Nat) : Int) * ((a + c : Nat) : Int) + (c : Int) * (c : Int) +
                    α * ((a + c : Nat) : Int) + β * (c : Int) - (kN : Int) * ((a + c : Nat) : Int) * (c : Int) = r := by
                  have hac : ((a + c : Nat) : Int) = (a : Int) + (c : Int) := by push_cast; ring
                  rw [hac, hkN]; linarith
                exact vietaJumpingCheck_sound α β r sB h (a + c) c kN (by omega) hc_pos (by omega) hveq
              · split at h
                · rename_i hsb2; simp only [beq_iff_eq] at hsb2
                  rcases (Bool.and_eq_true _ _).mp h with ⟨hb0u, hvj⟩
                  have hb_pos : 1 ≤ b := by
                    cases b with
                    | zero =>
                      have hz0 : BivPoly.eval (r30ExExNotExNotEq.triEvalZConst 0 (d0 :: d1 :: rest)) (a : Int) (c : Int) = 0 := by
                        rw [eval_r30TriEvalZConst]
                        simp only [triEval, hd0_eq, hd1_eq, zero_mul, add_zero]
                        simpa using hz
                      exact False.elim (bivUnsatSplit012_sound _ hb0u a c hz0)
                    | succ _ => omega
                  set kN : Nat := b + 2
                  have hkN : (kN : Int) = (b : Int) + sB := by push_cast [kN]; omega
                  have hveq : ((a + c : Nat) : Int) * ((a + c : Nat) : Int) + (c : Int) * (c : Int) +
                      α * ((a + c : Nat) : Int) + β * (c : Int) - (kN : Int) * ((a + c : Nat) : Int) * (c : Int) = r := by
                    have hac : ((a + c : Nat) : Int) = (a : Int) + (c : Int) := by push_cast; ring
                    rw [hac, hkN]; linarith
                  exact vietaJumpingCheck_sound α β r 3 hvj (a + c) c kN (by omega) hc_pos (by omega) hveq
                · cases h

private def triVietaBothSigns (d : TriPoly) : Bool :=
  triVietaCheck d || triVietaCheck (triNeg d)

private theorem triVietaBothSigns_sound (d : TriPoly) (h : triVietaBothSigns d = true)
    (a c b : Nat) (hz : triEval d (a : Int) (c : Int) (b : Int) = 0) : False := by
  unfold triVietaBothSigns at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact triVietaCheck_sound d h1 a c b hz
  · exact triVietaCheck_sound (triNeg d) h2 a c b (by rw [triEval_neg, hz]; rfl)

private def r31ExExVieta (a b : Term 2) : Verdict :=
  let mk := fun (t1 t2 : Term 2) => triSub (termToTriPoly t1) (termToTriPoly t2)
  let p0 := mk a b
  let p1 := mk (swapVar01Term2 a) (swapVar01Term2 b)
  let p2 := mk (swapVar02Term2 a) (swapVar02Term2 b)
  let p3 := mk (swapVar01Term2 (swapVar02Term2 a)) (swapVar01Term2 (swapVar02Term2 b))
  let p4 := mk (swapVar02Term2 (swapVar01Term2 a)) (swapVar02Term2 (swapVar01Term2 b))
  let p5 := mk (swapVar01Term2 (swapVar02Term2 (swapVar01Term2 a))) (swapVar01Term2 (swapVar02Term2 (swapVar01Term2 b)))
  if triVietaBothSigns p0 || triVietaBothSigns p1 || triVietaBothSigns p2 ||
     triVietaBothSigns p3 || triVietaBothSigns p4 || triVietaBothSigns p5 then .unsat
  else .unknown

private theorem r31ExExVieta_sound (a b : Term 2) :
    (r31ExExVieta a b).Holds (.ex (.ex (.eq a b))) := by
  unfold r31ExExVieta; dsimp only; split
  · rename_i h
    intro x ⟨y1, y2, heq⟩
    simp only [Bool.or_eq_true] at h
    rcases h with ((((h0 | h1) | h2) | h3) | h4) | h5
    · exact triVietaBothSigns_sound _ h0 x y1 y2 (by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, heq]; exact Int.sub_self _)
    · exact triVietaBothSigns_sound _ h1 x y2 y1 (by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar01Term2, eval_swapVar01Term2, heq]; exact Int.sub_self _)
    · exact triVietaBothSigns_sound _ h2 y2 y1 x (by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar02Term2, eval_swapVar02Term2, heq]; exact Int.sub_self _)
    · exact triVietaBothSigns_sound _ h3 y2 x y1 (by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar01Term2, eval_swapVar01Term2, eval_swapVar02Term2, eval_swapVar02Term2, heq]; exact Int.sub_self _)
    · exact triVietaBothSigns_sound _ h4 y1 y2 x (by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar02Term2, eval_swapVar02Term2, eval_swapVar01Term2, eval_swapVar01Term2, heq]; exact Int.sub_self _)
    · exact triVietaBothSigns_sound _ h5 y1 x y2 (by rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_swapVar01Term2, eval_swapVar01Term2, eval_swapVar02Term2, eval_swapVar02Term2, eval_swapVar01Term2, eval_swapVar01Term2, heq]; exact Int.sub_self _)
  · trivial

private def verdictRound31 : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) => r31ExExVieta a b
  | _ => .unknown

private theorem verdictRound31_sound (φ : Formula 0) : (verdictRound31 φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) => exact r31ExExVieta_sound a b
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) =>
    simp [verdictRound31, Verdict.Holds, Verdict.HoldsP]

private def verdictSize15Round3 (φ : Formula 0) : Verdict :=
  let φ' := prenexAndR3 6 (simplifyF2 φ)
  orElseV (verdictRound21 φ') fun () =>
  orElseV (verdictRound22 φ') fun () =>
  orElseV (verdictRound23 φ') fun () =>
  orElseV (verdictRound24 φ') fun () =>
  orElseV (verdictRound25 φ') fun () =>
  orElseV (verdictRound26 φ') fun () =>
  orElseV (verdictRound27 φ') fun () =>
  orElseV (verdictRound28 φ') fun () =>
  orElseV (verdictRound29 φ') fun () =>
  orElseV (verdictRound30 φ') fun () =>
    verdictRound31 φ'

private theorem verdictSize15Round3_sound (φ : Formula 0) :
    (verdictSize15Round3 φ).Holds φ := by
  unfold verdictSize15Round3
  have heq : ∀ m, Sat (prenexAndR3 6 (simplifyF2 φ)) m ↔ Sat φ m := fun m =>
    (eval_prenexAndR3 6 (simplifyF2 φ) (fun _ => m)).trans (simplifyF2_eval φ m)
  exact verdict_holds_of_equiv heq <|
    orElseV_sound (verdictRound21_sound _) <|
    orElseV_sound (verdictRound22_sound _) <|
    orElseV_sound (verdictRound23_sound _) <|
    orElseV_sound (verdictRound24_sound _) <|
    orElseV_sound (verdictRound25_sound _) <|
    orElseV_sound (verdictRound26_sound _) <|
    orElseV_sound (verdictRound27_sound _) <|
    orElseV_sound (verdictRound28_sound _) <|
    orElseV_sound (verdictRound29_sound _) <|
    orElseV_sound (verdictRound30_sound _) (verdictRound31_sound _)

end Size15Round3

/-- Round 21–30 Size 15 decider pipeline (0 `sorry`, 0 `WellFounded.fix`). -/
def size15Round3Decider : Decider :=
  ⟨Size15Round3.verdictSize15Round3, Size15Round3.verdictSize15Round3_sound⟩

end RayoFOA
