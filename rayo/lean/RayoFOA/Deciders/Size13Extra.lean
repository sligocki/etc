import RayoFOA.Deciders.SubstAndDom

/-!
# V5 Deciders for Size 13 (`Size13Extra`)

Four targeted, kernel-checked `Verdict` deciders designed from the size-13 V4
holdout distribution:
1. `exLinY1WitnessDecider k`: exact linear-in-`y1` witness finder for `∃y1. a = b`
   over `x ∈ 0..k` (handles arbitrarily large `y1 > exBound`).
2. `notExParamExtDecider`: extended universal parametric witnesses for
   `¬∃y1. a = b`, `¬∃y1 y2. a = b`, and `¬∃y1 y2 y3. a = b`, including arbitrary-degree
   linear elimination in any `y_i`, piecewise `x = 0 / x ≥ 1` splitting, and
   `x = 2k / 2k + 1` parity splitting.
3. `conjCancelSubstDecider`: `BivPoly`-normalized cancellation (`x = y1 + x`,
   `S(x) = y1 + x`, `0 = y1 + y1`, `SS(y1) = SS(x)`) and `x := t(y1)` / `y1 := t(x)`
   substitution for `∃y1. (f1 ∧ f2)`.
4. `forallExOvershootAndModDecider`: overshoot (`y1 = rhs(x) + 1`) and modular-gap
   refutation (`m ∈ {3, 4, 5, 8, 9}`) for `∀y1. ∃y2. a = b` (`¬∃y1. ¬∃y2. a = b`).
-/

namespace RayoFOA

/-! ## Shared helpers -/

private def term0ToPoly : Term 0 → Poly
  | .zero => []
  | .var _ => [0, 1]
  | .succ t => Poly.add [1] (term0ToPoly t)
  | .add a b => Poly.add (term0ToPoly a) (term0ToPoly b)
  | .mul a b => Poly.mul (term0ToPoly a) (term0ToPoly b)

private theorem eval_term0ToPoly (t : Term 0) (n : Nat) :
    Poly.eval (term0ToPoly t) n = (t.eval (fun _ => n) : Int) := by
  induction t with
  | zero => simp [term0ToPoly, Poly.eval, Term.eval]
  | var _ => simp [term0ToPoly, Poly.eval, Term.eval]
  | succ t ih => simp [term0ToPoly, Poly.eval_add, Poly.eval, Term.eval, ih]; omega
  | add a b iha ihb => simp [term0ToPoly, Poly.eval_add, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [term0ToPoly, Poly.eval_mul, Term.eval, iha, ihb]

/-- True if `Poly.eval p (n : Int) ≥ 0` for all `n : Nat` (sound via `c1 + c2 ≥ 0`
    and non-negative remaining coefficients). -/
private def polyIsNonnegNat (p : Poly) : Bool :=
  match p with
  | [] => true
  | c0 :: rest =>
    decide (c0 ≥ 0) &&
    match rest with
    | [] => true
    | [c1] => decide (c1 ≥ 0)
    | c1 :: c2 :: tail =>
      (decide (c1 ≥ 0) && decide (c2 ≥ 0) && tail.all (fun c => decide (c ≥ 0))) ||
      (decide (c1 < 0) && decide (c1 + c2 ≥ 0) && tail.all (fun c => decide (c ≥ 0)))

private theorem poly_eval_nonneg_of_all_ge_zero (cs : List Int)
    (h : cs.all (fun c => decide (c ≥ 0)) = true) (n : Nat) : 0 ≤ Poly.eval cs n := by
  induction cs with
  | nil => simp [Poly.eval]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Poly.eval]
    have hr := ih h.2
    have hmul : 0 ≤ (n : Int) * Poly.eval rest n := Int.mul_nonneg (Int.natCast_nonneg n) hr
    omega

private theorem eval_nonneg_of_polyIsNonnegNat (p : Poly) (h : polyIsNonnegNat p = true) (n : Nat) :
    0 ≤ Poly.eval p n := by
  cases p with
  | nil => simp [Poly.eval]
  | cons c0 rest =>
    simp only [polyIsNonnegNat, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc0, hrest⟩ := h
    cases rest with
    | nil => simp [Poly.eval]; omega
    | cons c1 rest2 =>
      cases rest2 with
      | nil =>
        simp only [decide_eq_true_eq] at hrest
        simp only [Poly.eval]
        have h1 : 0 ≤ (n : Int) * (c1 + (n : Int) * 0) :=
          Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
        exact Int.add_nonneg hc0 h1
      | cons c2 tail =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrest
        simp only [Poly.eval]
        rcases hrest with ⟨⟨hc1, hc2⟩, htail⟩ | ⟨⟨hc1, hc12⟩, htail⟩
        · have ht := poly_eval_nonneg_of_all_ge_zero tail htail n
          have h1 : 0 ≤ (n : Int) * Poly.eval tail n := Int.mul_nonneg (Int.natCast_nonneg n) ht
          have h2 : 0 ≤ (n : Int) * (c2 + (n : Int) * Poly.eval tail n) :=
            Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
          have h3 : 0 ≤ (n : Int) * (c1 + (n : Int) * (c2 + (n : Int) * Poly.eval tail n)) :=
            Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
          exact Int.add_nonneg hc0 h3
        · have ht := poly_eval_nonneg_of_all_ge_zero tail htail n
          have h1 : 0 ≤ (n : Int) * Poly.eval tail n := Int.mul_nonneg (Int.natCast_nonneg n) ht
          cases n with
          | zero => simp; omega
          | succ m =>
            have hge1 : (1 : Int) ≤ ((m + 1 : Nat) : Int) := by omega
            have hc2 : 0 ≤ c2 := by omega
            have hmul : 1 * c2 ≤ ((m + 1 : Nat) : Int) * c2 :=
              Int.mul_le_mul_of_nonneg_right hge1 hc2
            have hmul2 : 0 ≤ ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * Poly.eval tail (m + 1)) :=
              Int.mul_nonneg (Int.natCast_nonneg _) h1
            have hinner : 0 ≤ c1 + ((m + 1 : Nat) : Int) * (c2 + ((m + 1 : Nat) : Int) * Poly.eval tail (m + 1)) := by
              rw [Int.mul_add]; omega
            have hout : 0 ≤ ((m + 1 : Nat) : Int) * (c1 + ((m + 1 : Nat) : Int) * (c2 + ((m + 1 : Nat) : Int) * Poly.eval tail (m + 1))) :=
              Int.mul_nonneg (Int.natCast_nonneg _) hinner
            have hgoal : 0 ≤ c0 + ((m + 1 : Nat) : Int) * (c1 + ((m + 1 : Nat) : Int) * (c2 + ((m + 1 : Nat) : Int) * Poly.eval tail (m + 1))) :=
              Int.add_nonneg hc0 hout
            exact hgoal

private def polyIsZero (p : Poly) : Bool :=
  p.all (· == 0)

private theorem eval_eq_zero_of_polyIsZero (p : Poly) (h : polyIsZero p = true) (x : Int) :
    Poly.eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [polyIsZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, ih h.2]

private def polyIsConst (p : Poly) (c : Int) : Bool :=
  match p with
  | [] => c == 0
  | c0 :: rest => c0 == c && polyIsZero rest

private theorem eval_eq_const_of_polyIsConst (p : Poly) (c : Int)
    (h : polyIsConst p c = true) (x : Int) : Poly.eval p x = c := by
  cases p with
  | nil =>
    simp only [polyIsConst, beq_iff_eq] at h
    simp [Poly.eval, h]
  | cons c0 rest =>
    simp only [polyIsConst, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.eval, h.1, eval_eq_zero_of_polyIsZero rest h.2 x]

private def bivIsZero (ps : BivPoly) : Bool :=
  ps.all polyIsZero

private theorem eval_eq_zero_of_bivIsZero (ps : BivPoly) (h : bivIsZero ps = true) (x y : Int) :
    BivPoly.eval ps x y = 0 := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [bivIsZero, List.all_cons, Bool.and_eq_true] at h
    simp [BivPoly.eval, eval_eq_zero_of_polyIsZero p h.1 x, ih h.2]

private theorem fin2_eq (f g : Fin 2 → Nat) (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1

private theorem fin3_eq (f g : Fin 3 → Nat) (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩) (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private theorem fin4_eq (f g : Fin 4 → Nat) (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩) (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩)
    (h3 : f ⟨3, by omega⟩ = g ⟨3, by omega⟩) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

/-! ## 1. `exLinY1WitnessDecider k`: Exact linear-in-`y1` witness finder for `∃y1. a = b` -/

private def findLinY1Witness (a b : Term 1) (x : Nat) : Option Nat :=
  let d := BivPoly.sub a.toBivPoly b.toBivPoly
  match d with
  | p0 :: p1 :: rest =>
    if bivIsZero rest then
      let v0 := Poly.eval p0 x
      let v1 := Poly.eval p1 x
      if v1 != 0 && (-v0) % v1 == 0 then
        let q := (-v0) / v1
        if q ≥ 0 then
          let y := q.toNat
          if a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x)) then
            some y
          else none
        else none
      else none
    else none
  | _ => none

private theorem findLinY1Witness_sound (a b : Term 1) (x y : Nat)
    (h : findLinY1Witness a b x = some y) :
    a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  unfold findLinY1Witness at h
  dsimp only at h
  cases hd : BivPoly.sub a.toBivPoly b.toBivPoly with
  | nil => rw [hd] at h; simp at h
  | cons p0 tail =>
    rw [hd] at h
    cases tail with
    | nil => simp at h
    | cons p1 rest =>
      dsimp only at h
      split at h
      · split at h
        · split at h
          · split at h
            · rename_i heq
              simp only [Option.some.injEq] at h
              rw [← h]
              exact beq_iff_eq.mp heq
            · simp at h
          · simp at h
        · simp at h
      · simp at h

private def findExLinWitnessUpTo (a b : Term 1) : Nat → Option Nat
  | 0 => if (findLinY1Witness a b 0).isSome then some 0 else none
  | n + 1 =>
    match findExLinWitnessUpTo a b n with
    | some x => some x
    | none => if (findLinY1Witness a b (n + 1)).isSome then some (n + 1) else none

private theorem findExLinWitnessUpTo_sound (a b : Term 1) (k x : Nat)
    (h : findExLinWitnessUpTo a b k = some x) :
    Sat (.ex (.eq a b)) x := by
  induction k with
  | zero =>
    simp only [findExLinWitnessUpTo] at h
    split at h
    · rename_i hsome
      simp only [Option.some.injEq] at h
      subst h
      cases hval : findLinY1Witness a b 0 with
      | none => rw [hval] at hsome; simp at hsome
      | some y => exact ⟨y, findLinY1Witness_sound a b 0 y hval⟩
    · simp at h
  | succ n ih =>
    simp only [findExLinWitnessUpTo] at h
    cases hprev : findExLinWitnessUpTo a b n with
    | some x0 =>
      rw [hprev] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ih hprev
    | none =>
      rw [hprev] at h
      cases hval : findLinY1Witness a b (n + 1) with
      | none => rw [hval] at h; simp at h
      | some y =>
        rw [hval] at h
        simp only [Option.isSome_some, ite_true, Option.some.injEq] at h
        subst h
        exact ⟨y, findLinY1Witness_sound a b (n + 1) y hval⟩

def verdictExLinY1Witness (k : Nat) : Formula 0 → Verdict
  | .ex (.eq a b) =>
    match findExLinWitnessUpTo a b k with
    | some x => .witness x
    | none => .unknown
  | _ => .unknown

theorem verdictExLinY1Witness_sound (k : Nat) (φ : Formula 0) :
    (verdictExLinY1Witness k φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictExLinY1Witness]
    cases h : findExLinWitnessUpTo a b k with
    | none => trivial
    | some x => exact findExLinWitnessUpTo_sound a b k x h
  | .eq _ _ => trivial
  | .not _ => trivial
  | .and _ _ => trivial
  | .ex (.not _) => trivial
  | .ex (.and _ _) => trivial
  | .ex (.ex _) => trivial

def exLinY1WitnessDecider (k : Nat) : Decider :=
  ⟨verdictExLinY1Witness k, verdictExLinY1Witness_sound k⟩

/-! ## 2. `notExParamExtDecider`: Extended parametric witnesses for `¬∃`, `¬∃∃`, `¬∃∃∃` -/

/-- True if `a(x, y) - b(x, y) = p0(x) + (±1) * y` where `∓p0(x) ≥ 0` for all `x : Nat`. -/
private def bivLinearAlwaysSat (a b : Term 1) : Bool :=
  let d := BivPoly.sub a.toBivPoly b.toBivPoly
  match d with
  | [] => true
  | [p0] => polyIsZero p0
  | p0 :: p1 :: rest =>
    bivIsZero rest &&
    ((polyIsConst p1 1 && polyIsNonnegNat (Poly.neg p0)) ||
     (polyIsConst p1 (-1) && polyIsNonnegNat p0))

private theorem bivLinearAlwaysSat_sound (a b : Term 1) (h : bivLinearAlwaysSat a b = true) (x : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  unfold bivLinearAlwaysSat at h
  dsimp only at h
  have hsub : ∀ y : Nat,
      BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) x y =
      (a.eval (extendEnv y (fun _ => x)) : Int) - (b.eval (extendEnv y (fun _ => x)) : Int) := by
    intro y
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]
  cases hd : BivPoly.sub a.toBivPoly b.toBivPoly with
  | nil =>
    refine ⟨0, ?_⟩
    have hthis := hsub 0; rw [hd] at hthis; simp only [BivPoly.eval] at hthis; omega
  | cons p0 tail =>
    rw [hd] at h
    cases tail with
    | nil =>
      refine ⟨0, ?_⟩
      have hthis := hsub 0; rw [hd] at hthis
      simp only [BivPoly.eval, eval_eq_zero_of_polyIsZero p0 h x] at hthis
      omega
    | cons p1 rest =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hrest, hcases⟩ := h
      rcases hcases with ⟨hp1, hnn⟩ | ⟨hp1, hnn⟩
      · have hval : 0 ≤ Poly.eval (Poly.neg p0) x := eval_nonneg_of_polyIsNonnegNat _ hnn x
        rw [Poly.eval_neg] at hval
        refine ⟨(-Poly.eval p0 x).toNat, ?_⟩
        have hthis := hsub (-Poly.eval p0 x).toNat
        rw [hd] at hthis
        simp only [BivPoly.eval, eval_eq_const_of_polyIsConst p1 1 hp1 x,
          eval_eq_zero_of_bivIsZero rest hrest] at hthis
        have hto : ((-Poly.eval p0 x).toNat : Int) = -Poly.eval p0 x := Int.toNat_of_nonneg hval
        rw [hto] at hthis
        omega
      · have hval : 0 ≤ Poly.eval p0 x := eval_nonneg_of_polyIsNonnegNat _ hnn x
        refine ⟨(Poly.eval p0 x).toNat, ?_⟩
        have hthis := hsub (Poly.eval p0 x).toNat
        rw [hd] at hthis
        simp only [BivPoly.eval, eval_eq_const_of_polyIsConst p1 (-1) hp1 x,
          eval_eq_zero_of_bivIsZero rest hrest] at hthis
        have hto : ((Poly.eval p0 x).toNat : Int) = Poly.eval p0 x := Int.toNat_of_nonneg hval
        rw [hto] at hthis
        omega

private def checkR0 (a b : Term 1) (r : Term 0) : Bool :=
  polyIsZero (Poly.sub (term0ToPoly (substBoundAtTerm 0 (Nat.zero_le 0) r a))
                       (term0ToPoly (substBoundAtTerm 0 (Nat.zero_le 0) r b)))

private theorem checkR0_sound (a b : Term 1) (r : Term 0)
    (h : checkR0 a b r = true) (x : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  refine ⟨r.eval (fun _ => x), ?_⟩
  have h0 := eval_eq_zero_of_polyIsZero _ h x
  rw [Poly.eval_sub, eval_term0ToPoly, eval_term0ToPoly] at h0
  have ha := eval_substBoundAtTerm (d := 0) 0 (Nat.zero_le 0) r a (fun _ => x)
  have hb := eval_substBoundAtTerm (d := 0) 0 (Nat.zero_le 0) r b (fun _ => x)
  have hins : insertEnvAt 0 (Nat.zero_le 0) (r.eval (fun _ => x)) (fun _ => x) =
      extendEnv (r.eval (fun _ => x)) (fun _ => x) :=
    fin2_eq _ _ rfl rfl
  rw [hins] at ha hb
  rw [ha, hb] at h0
  omega

private theorem poly_eval_mod2_eq (p : Poly) (n : Nat) :
    Poly.eval p (n : Int) % 2 = Poly.eval p ((n % 2 : Nat) : Int) % 2 := by
  induction p with
  | nil => simp [Poly.eval]
  | cons c rest ih =>
    simp only [Poly.eval]
    have hmod : ((n : Int) % 2) = (((n % 2 : Nat) : Int) % 2) := by omega
    have h1 := Int.mul_emod (n : Int) (Poly.eval rest n) 2
    have h2 := Int.mul_emod ((n % 2 : Nat) : Int) (Poly.eval rest (n % 2)) 2
    rw [hmod, ih] at h1
    have hmul : ((n : Int) * Poly.eval rest n) % 2 =
        (((n % 2 : Nat) : Int) * Poly.eval rest (n % 2)) % 2 := h1.trans h2.symm
    have ha1 := Int.add_emod c ((n : Int) * Poly.eval rest n) 2
    have ha2 := Int.add_emod c (((n % 2 : Nat) : Int) * Poly.eval rest (n % 2)) 2
    rw [hmul] at ha1
    exact ha1.trans ha2.symm

private theorem bivDiv2_sound (a b : Term 1) (p0 p1 : Poly) (rest : BivPoly)
    (hd : BivPoly.sub a.toBivPoly b.toBivPoly = p0 :: p1 :: rest)
    (hrest : bivIsZero rest = true) (hp1 : polyIsConst p1 (-2) = true)
    (hnn : polyIsNonnegNat p0 = true)
    (he0 : Poly.eval p0 0 % 2 = 0) (he1 : Poly.eval p0 1 % 2 = 0) (x : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  have hval : 0 ≤ Poly.eval p0 x := eval_nonneg_of_polyIsNonnegNat p0 hnn x
  have heven : Poly.eval p0 x % 2 = 0 := by
    rw [poly_eval_mod2_eq p0 x]
    have hlt : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hlt with h0 | h1
    · rw [h0]; exact he0
    · rw [h1]; exact he1
  refine ⟨(Poly.eval p0 x / 2).toNat, ?_⟩
  have hsub : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) x ((Poly.eval p0 x / 2).toNat) =
      (a.eval (extendEnv (Poly.eval p0 x / 2).toNat (fun _ => x)) : Int) -
      (b.eval (extendEnv (Poly.eval p0 x / 2).toNat (fun _ => x)) : Int) := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]
  rw [hd] at hsub
  simp only [BivPoly.eval, eval_eq_const_of_polyIsConst p1 (-2) hp1 x,
    eval_eq_zero_of_bivIsZero rest hrest] at hsub
  have hq : 0 ≤ Poly.eval p0 x / 2 := Int.ediv_nonneg hval (by omega)
  have hto : ((Poly.eval p0 x / 2).toNat : Int) = Poly.eval p0 x / 2 := Int.toNat_of_nonneg hq
  rw [hto] at hsub
  omega

private def bivAlwaysSatExt (a b : Term 1) : Bool :=
  bivLinearAlwaysSat a b ||
  checkR0 a b .zero || checkR0 a b (.succ .zero) ||
  checkR0 a b (.var 0) || checkR0 a b (.succ (.var 0)) ||
  checkR0 a b (.mul (.var 0) (.var 0)) ||
  (match BivPoly.sub a.toBivPoly b.toBivPoly with
   | p0 :: p1 :: rest =>
     bivIsZero rest && polyIsConst p1 (-2) && polyIsNonnegNat p0 &&
     (Poly.eval p0 0 % 2 == 0) && (Poly.eval p0 1 % 2 == 0)
   | _ => false) ||
  (match BivPoly.sub b.toBivPoly a.toBivPoly with
   | p0 :: p1 :: rest =>
     bivIsZero rest && polyIsConst p1 (-2) && polyIsNonnegNat p0 &&
     (Poly.eval p0 0 % 2 == 0) && (Poly.eval p0 1 % 2 == 0)
   | _ => false)

private theorem bivAlwaysSatExt_sound (a b : Term 1) (h : bivAlwaysSatExt a b = true) (x : Nat) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  unfold bivAlwaysSatExt at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((hlin | hr0) | hr1) | hrx) | hrsx) | hrx2) | hd1) | hd2
  · exact bivLinearAlwaysSat_sound a b hlin x
  · exact checkR0_sound a b .zero hr0 x
  · exact checkR0_sound a b (.succ .zero) hr1 x
  · exact checkR0_sound a b (.var 0) hrx x
  · exact checkR0_sound a b (.succ (.var 0)) hrsx x
  · exact checkR0_sound a b (.mul (.var 0) (.var 0)) hrx2 x
  · cases hsub : BivPoly.sub a.toBivPoly b.toBivPoly with
    | nil => rw [hsub] at hd1; simp at hd1
    | cons p0 tail =>
      rw [hsub] at hd1
      cases tail with
      | nil => simp at hd1
      | cons p1 rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hd1
        exact bivDiv2_sound a b p0 p1 rest hsub hd1.1.1.1.1 hd1.1.1.1.2 hd1.1.1.2 hd1.1.2 hd1.2 x
  · cases hsub : BivPoly.sub b.toBivPoly a.toBivPoly with
    | nil => rw [hsub] at hd2; simp at hd2
    | cons p0 tail =>
      rw [hsub] at hd2
      cases tail with
      | nil => simp at hd2
      | cons p1 rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hd2
        obtain ⟨y, hy⟩ := bivDiv2_sound b a p0 p1 rest hsub hd2.1.1.1.1 hd2.1.1.1.2 hd2.1.1.2 hd2.1.2 hd2.2 x
        exact ⟨y, hy.symm⟩

/-- Replace free variable `x` (`Fin.last d`) with a closed-in-`x` term `rx : Term 0`. -/
private def substXWithTerm0 {d : Nat} (rx : Term 0) : Term d → Term d
  | .zero => .zero
  | .var i => if i.val == d then rx.liftX d else .var i
  | .succ t => .succ (substXWithTerm0 rx t)
  | .add a b => .add (substXWithTerm0 rx a) (substXWithTerm0 rx b)
  | .mul a b => .mul (substXWithTerm0 rx a) (substXWithTerm0 rx b)

private theorem eval_substXWithTerm0 {d : Nat} (rx : Term 0) (t : Term d) (env : Fin (d + 1) → Nat) :
    (substXWithTerm0 rx t).eval env =
    t.eval (fun i => if i.val = d then rx.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩) else env i) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substXWithTerm0]
    by_cases h : i.val = d
    · simp only [beq_iff_eq, h, ite_true, Term.eval_liftX, Term.eval]
    · simp only [beq_iff_eq, h, ite_false, Term.eval]
  | succ t ih => simp [substXWithTerm0, Term.eval, ih]
  | add a b iha ihb => simp [substXWithTerm0, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXWithTerm0, Term.eval, iha, ihb]

private def choiceTerms0 : List (Term 0) :=
  [ .zero
  , .succ .zero
  , .succ (.succ .zero)
  , .var 0
  , .succ (.var 0)
  ]

private def choiceTerms0Small : List (Term 0) :=
  [ .zero
  , .succ .zero
  , .succ (.succ .zero)
  , .var 0
  ]

private def ex2AlwaysSat (a b : Term 2) : Bool :=
  choiceTerms0.any (fun r =>
    bivAlwaysSatExt (substBoundAtTerm 0 (by omega) r a) (substBoundAtTerm 0 (by omega) r b) ||
    bivAlwaysSatExt (substBoundAtTerm 1 (by omega) r a) (substBoundAtTerm 1 (by omega) r b))

private theorem ex2AlwaysSat_sound (a b : Term 2) (h : ex2AlwaysSat a b = true) (x : Nat) :
    ∃ y1 y2 : Nat,
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  unfold ex2AlwaysSat at h
  simp only [List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨r, _, hr | hr⟩ := h
  · obtain ⟨y1, hy1⟩ := bivAlwaysSatExt_sound _ _ hr x
    let env1 : Fin 2 → Nat := extendEnv y1 (fun _ => x)
    have ha := eval_substBoundAtTerm (d := 1) 0 (by omega) r a env1
    have hb := eval_substBoundAtTerm (d := 1) 0 (by omega) r b env1
    have hrl : r.eval (fun _ => env1 ⟨1, by omega⟩) = r.eval (fun _ => x) := rfl
    have hins : insertEnvAt (d := 1) 0 (by omega) (r.eval (fun _ => x)) env1 =
        extendEnv (r.eval (fun _ => x)) env1 :=
      fin3_eq _ _ rfl rfl rfl
    rw [hrl, hins] at ha hb
    exact ⟨y1, r.eval (fun _ => x), by rw [← ha, ← hb]; exact hy1⟩
  · obtain ⟨y2, hy2⟩ := bivAlwaysSatExt_sound _ _ hr x
    let env1 : Fin 2 → Nat := extendEnv y2 (fun _ => x)
    have ha := eval_substBoundAtTerm (d := 1) 1 (by omega) r a env1
    have hb := eval_substBoundAtTerm (d := 1) 1 (by omega) r b env1
    have hrl : r.eval (fun _ => env1 ⟨1, by omega⟩) = r.eval (fun _ => x) := rfl
    have hins : insertEnvAt (d := 1) 1 (by omega) (r.eval (fun _ => x)) env1 =
        extendEnv y2 (extendEnv (r.eval (fun _ => x)) (fun _ => x)) :=
      fin3_eq _ _ rfl rfl rfl
    rw [hrl, hins] at ha hb
    exact ⟨r.eval (fun _ => x), y2, by rw [← ha, ← hb]; exact hy2⟩

private def ex3AlwaysSat (a b : Term 3) : Bool :=
  choiceTerms0Small.any fun r =>
    ex2AlwaysSat (substBoundAtTerm 0 (by omega) r a) (substBoundAtTerm 0 (by omega) r b) ||
    ex2AlwaysSat (substBoundAtTerm 1 (by omega) r a) (substBoundAtTerm 1 (by omega) r b) ||
    ex2AlwaysSat (substBoundAtTerm 2 (by omega) r a) (substBoundAtTerm 2 (by omega) r b)

private theorem ex3AlwaysSat_sound (a b : Term 3) (h : ex3AlwaysSat a b = true) (x : Nat) :
    ∃ y1 y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold ex3AlwaysSat at h
  simp only [List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨r, _, (hr | hr) | hr⟩ := h
  · obtain ⟨y1, y2, hy⟩ := ex2AlwaysSat_sound _ _ hr x
    let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => x))
    have ha := eval_substBoundAtTerm (d := 2) 0 (by omega) r a env
    have hb := eval_substBoundAtTerm (d := 2) 0 (by omega) r b env
    have hrl : r.eval (fun _ => env ⟨2, by omega⟩) = r.eval (fun _ => x) := rfl
    have hins : insertEnvAt (d := 2) 0 (by omega) (r.eval (fun _ => x)) env =
        extendEnv (r.eval (fun _ => x)) env :=
      fin4_eq _ _ rfl rfl rfl rfl
    rw [hrl, hins] at ha hb
    exact ⟨y1, y2, r.eval (fun _ => x), by rw [← ha, ← hb]; exact hy⟩
  · obtain ⟨y1, y3, hy⟩ := ex2AlwaysSat_sound _ _ hr x
    let env : Fin 3 → Nat := extendEnv y3 (extendEnv y1 (fun _ => x))
    have ha := eval_substBoundAtTerm (d := 2) 1 (by omega) r a env
    have hb := eval_substBoundAtTerm (d := 2) 1 (by omega) r b env
    have hrl : r.eval (fun _ => env ⟨2, by omega⟩) = r.eval (fun _ => x) := rfl
    have hins : insertEnvAt (d := 2) 1 (by omega) (r.eval (fun _ => x)) env =
        extendEnv y3 (extendEnv (r.eval (fun _ => x)) (extendEnv y1 (fun _ => x))) :=
      fin4_eq _ _ rfl rfl rfl rfl
    rw [hrl, hins] at ha hb
    exact ⟨y1, r.eval (fun _ => x), y3, by rw [← ha, ← hb]; exact hy⟩
  · obtain ⟨y2, y3, hy⟩ := ex2AlwaysSat_sound _ _ hr x
    let env : Fin 3 → Nat := extendEnv y3 (extendEnv y2 (fun _ => x))
    have ha := eval_substBoundAtTerm (d := 2) 2 (by omega) r a env
    have hb := eval_substBoundAtTerm (d := 2) 2 (by omega) r b env
    have hrl : r.eval (fun _ => env ⟨2, by omega⟩) = r.eval (fun _ => x) := rfl
    have hins : insertEnvAt (d := 2) 2 (by omega) (r.eval (fun _ => x)) env =
        extendEnv y3 (extendEnv y2 (extendEnv (r.eval (fun _ => x)) (fun _ => x))) :=
      fin4_eq _ _ rfl rfl rfl rfl
    rw [hrl, hins] at ha hb
    exact ⟨r.eval (fun _ => x), y2, y3, by rw [← ha, ← hb]; exact hy⟩

private def hasSmallSol1 (a b : Term 1) (x : Nat) : Bool :=
  (List.range 6).any fun y => a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x))

private theorem hasSmallSol1_sound (a b : Term 1) (x : Nat) (h : hasSmallSol1 a b x = true) :
    ∃ y : Nat, a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)) := by
  simp only [hasSmallSol1, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨y, _, hy⟩ := h
  exact ⟨y, hy⟩

private def hasSmallSol2 (a b : Term 2) (x : Nat) : Bool :=
  (List.range 5).any fun y1 =>
    (List.range 5).any fun y2 =>
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) ==
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))

private theorem hasSmallSol2_sound (a b : Term 2) (x : Nat) (h : hasSmallSol2 a b x = true) :
    ∃ y1 y2 : Nat,
      a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  simp only [hasSmallSol2, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨y1, _, y2, _, hy⟩ := h
  exact ⟨y1, y2, hy⟩

private def hasSmallSol3 (a b : Term 3) (x : Nat) : Bool :=
  (List.range 4).any fun y1 =>
    (List.range 4).any fun y2 =>
      (List.range 4).any fun y3 =>
        a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) ==
        b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))

private theorem hasSmallSol3_sound (a b : Term 3) (x : Nat) (h : hasSmallSol3 a b x = true) :
    ∃ y1 y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  simp only [hasSmallSol3, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨y1, _, y2, _, y3, _, hy⟩ := h
  exact ⟨y1, y2, y3, hy⟩

private def termSuccX : Term 0 := .succ (.var 0)
private def termTwoX : Term 0 := .add (.var 0) (.var 0)
private def termTwoXPlus1 : Term 0 := .succ (.add (.var 0) (.var 0))

/-- Extended parametric witness refuter for `¬∃y1. a = b`, `¬∃y1 y2. a = b`, and
    `¬∃y1 y2 y3. a = b`, with `x = 0 / x ≥ 1` and `x = 2k / 2k + 1` splitting. -/
def verdictNotExParamExt : Formula 0 → Verdict
  | .not (.ex (.eq a b)) =>
    if bivAlwaysSatExt a b ||
       (hasSmallSol1 a b 0 && bivAlwaysSatExt (substXWithTerm0 termSuccX a) (substXWithTerm0 termSuccX b)) ||
       (bivAlwaysSatExt (substXWithTerm0 termTwoX a) (substXWithTerm0 termTwoX b) &&
        bivAlwaysSatExt (substXWithTerm0 termTwoXPlus1 a) (substXWithTerm0 termTwoXPlus1 b)) then
      .unsat
    else .unknown
  | .not (.ex (.ex (.eq a b))) =>
    if ex2AlwaysSat a b ||
       (hasSmallSol2 a b 0 && ex2AlwaysSat (substXWithTerm0 termSuccX a) (substXWithTerm0 termSuccX b)) ||
       (ex2AlwaysSat (substXWithTerm0 termTwoX a) (substXWithTerm0 termTwoX b) &&
        ex2AlwaysSat (substXWithTerm0 termTwoXPlus1 a) (substXWithTerm0 termTwoXPlus1 b)) then
      .unsat
    else .unknown
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    if ex3AlwaysSat a b ||
       (hasSmallSol3 a b 0 && ex3AlwaysSat (substXWithTerm0 termSuccX a) (substXWithTerm0 termSuccX b)) then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictNotExParamExt_sound (φ : Formula 0) :
    (verdictNotExParamExt φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) =>
    simp only [verdictNotExParamExt]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro m hm
      rcases h with (hdir | ⟨h0, h1⟩) | ⟨hev, hod⟩
      · exact hm (bivAlwaysSatExt_sound a b hdir m)
      · cases m with
        | zero => exact hm (hasSmallSol1_sound a b 0 h0)
        | succ m' =>
          obtain ⟨y, hy⟩ := bivAlwaysSatExt_sound _ _ h1 m'
          let env0 : Fin 2 → Nat := extendEnv y (fun _ => m')
          have ha := eval_substXWithTerm0 termSuccX a env0
          have hb := eval_substXWithTerm0 termSuccX b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 2 => if i.val = 1 then termSuccX.eval (fun _ => env0 ⟨1, by omega⟩) else env0 i) =
              extendEnv y (fun _ => m' + 1) :=
            fin2_eq _ _ rfl rfl
          rw [henv] at hy
          exact hm ⟨y, hy⟩
      · by_cases hpar : m % 2 = 0
        · obtain ⟨y, hy⟩ := bivAlwaysSatExt_sound _ _ hev (m / 2)
          let env0 : Fin 2 → Nat := extendEnv y (fun _ => m / 2)
          have ha := eval_substXWithTerm0 termTwoX a env0
          have hb := eval_substXWithTerm0 termTwoX b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 2 => if i.val = 1 then termTwoX.eval (fun _ => env0 ⟨1, by omega⟩) else env0 i) =
              extendEnv y (fun _ => m) :=
            fin2_eq _ _ rfl (by simp [termTwoX, Term.eval, env0, extendEnv]; omega)
          rw [henv] at hy
          exact hm ⟨y, hy⟩
        · obtain ⟨y, hy⟩ := bivAlwaysSatExt_sound _ _ hod (m / 2)
          let env0 : Fin 2 → Nat := extendEnv y (fun _ => m / 2)
          have ha := eval_substXWithTerm0 termTwoXPlus1 a env0
          have hb := eval_substXWithTerm0 termTwoXPlus1 b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 2 => if i.val = 1 then termTwoXPlus1.eval (fun _ => env0 ⟨1, by omega⟩) else env0 i) =
              extendEnv y (fun _ => m) :=
            fin2_eq _ _ rfl (by simp [termTwoXPlus1, Term.eval, env0, extendEnv]; omega)
          rw [henv] at hy
          exact hm ⟨y, hy⟩
    · trivial
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExParamExt]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro m hm
      rcases h with (hdir | ⟨h0, h1⟩) | ⟨hev, hod⟩
      · exact hm (ex2AlwaysSat_sound a b hdir m)
      · cases m with
        | zero => exact hm (hasSmallSol2_sound a b 0 h0)
        | succ m' =>
          obtain ⟨y1, y2, hy⟩ := ex2AlwaysSat_sound _ _ h1 m'
          let env0 : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => m'))
          have ha := eval_substXWithTerm0 termSuccX a env0
          have hb := eval_substXWithTerm0 termSuccX b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 3 => if i.val = 2 then termSuccX.eval (fun _ => env0 ⟨2, by omega⟩) else env0 i) =
              extendEnv y2 (extendEnv y1 (fun _ => m' + 1)) :=
            fin3_eq _ _ rfl rfl rfl
          rw [henv] at hy
          exact hm ⟨y1, y2, hy⟩
      · by_cases hpar : m % 2 = 0
        · obtain ⟨y1, y2, hy⟩ := ex2AlwaysSat_sound _ _ hev (m / 2)
          let env0 : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => m / 2))
          have ha := eval_substXWithTerm0 termTwoX a env0
          have hb := eval_substXWithTerm0 termTwoX b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 3 => if i.val = 2 then termTwoX.eval (fun _ => env0 ⟨2, by omega⟩) else env0 i) =
              extendEnv y2 (extendEnv y1 (fun _ => m)) :=
            fin3_eq _ _ rfl rfl (by simp [termTwoX, Term.eval, env0, extendEnv]; omega)
          rw [henv] at hy
          exact hm ⟨y1, y2, hy⟩
        · obtain ⟨y1, y2, hy⟩ := ex2AlwaysSat_sound _ _ hod (m / 2)
          let env0 : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => m / 2))
          have ha := eval_substXWithTerm0 termTwoXPlus1 a env0
          have hb := eval_substXWithTerm0 termTwoXPlus1 b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 3 => if i.val = 2 then termTwoXPlus1.eval (fun _ => env0 ⟨2, by omega⟩) else env0 i) =
              extendEnv y2 (extendEnv y1 (fun _ => m)) :=
            fin3_eq _ _ rfl rfl (by simp [termTwoXPlus1, Term.eval, env0, extendEnv]; omega)
          rw [henv] at hy
          exact hm ⟨y1, y2, hy⟩
    · trivial
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    simp only [verdictNotExParamExt]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro m hm
      rcases h with hdir | ⟨h0, h1⟩
      · exact hm (ex3AlwaysSat_sound a b hdir m)
      · cases m with
        | zero => exact hm (hasSmallSol3_sound a b 0 h0)
        | succ m' =>
          obtain ⟨y1, y2, y3, hy⟩ := ex3AlwaysSat_sound _ _ h1 m'
          let env0 : Fin 4 → Nat := extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => m')))
          have ha := eval_substXWithTerm0 termSuccX a env0
          have hb := eval_substXWithTerm0 termSuccX b env0
          rw [ha, hb] at hy
          have henv : (fun i : Fin 4 => if i.val = 3 then termSuccX.eval (fun _ => env0 ⟨3, by omega⟩) else env0 i) =
              extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => m' + 1))) :=
            fin4_eq _ _ rfl rfl rfl rfl
          rw [henv] at hy
          exact hm ⟨y1, y2, y3, hy⟩
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.and _ _))))
  | .not (.ex (.ex (.ex (.ex _)))) => trivial

def notExParamExtDecider : Decider :=
  ⟨verdictNotExParamExt, verdictNotExParamExt_sound⟩

/-! ## 3. `conjCancelSubstDecider`: `BivPoly` cancellation & `x := t(y1)` / `y1 := t(x)` in `∃y1. (f1 ∧ f2)` -/

private def polyToTerm0 : Poly → Option (Term 0)
  | [] => some .zero
  | c :: rest =>
    if c < 0 then none
    else match polyToTerm0 rest with
      | none => none
      | some r =>
        let base := Term.numeral c.toNat
        if rest.isEmpty then some base
        else some (.add base (.mul (.var 0) r))

private theorem polyToTerm0_eval (p : Poly) (t : Term 0) (h : polyToTerm0 p = some t) (n : Nat) :
    (t.eval (fun _ => n) : Int) = Poly.eval p n := by
  induction p generalizing t with
  | nil =>
    simp only [polyToTerm0, Option.some.injEq] at h
    subst h; simp [Term.eval, Poly.eval]
  | cons c rest ih =>
    simp only [polyToTerm0] at h
    split at h
    · simp at h
    · rename_i hc
      cases hr : polyToTerm0 rest with
      | none => rw [hr] at h; simp at h
      | some r =>
        rw [hr] at h
        have ihr := ih r hr
        cases rest with
        | nil =>
          simp only [List.isEmpty_nil, ite_true, Option.some.injEq] at h
          rw [← h]
          simp only [Term.eval_numeral, Poly.eval]
          have hto : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
          omega
        | cons c' rest' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.some.injEq] at h
          rw [← h]
          simp only [Term.eval, Term.eval_numeral, Poly.eval] at ihr ⊢
          have hto : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
          rw [Int.natCast_add, Int.natCast_mul, hto, ihr]

private def polyIsSingleNonZero : Poly → Bool
  | [c] => c != 0
  | _ => false

private def extractCancelY1 (a b : Term 1) : Option (Term 0) :=
  let d := BivPoly.sub a.toBivPoly b.toBivPoly
  match d with
  | p0 :: p1 :: rest =>
    if bivIsZero rest then
      if polyIsZero p0 && polyIsSingleNonZero p1 then
        some .zero
      else if polyIsConst p1 1 then
        polyToTerm0 (Poly.neg p0)
      else if polyIsConst p1 (-1) then
        polyToTerm0 p0
      else none
    else none
  | _ => none

private theorem extractCancelY1_sound (a b : Term 1) (r : Term 0)
    (h : extractCancelY1 a b = some r) (x y : Nat)
    (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x))) :
    y = r.eval (fun _ => x) := by
  have hsub : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) x y = 0 := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
  unfold extractCancelY1 at h
  dsimp only at h
  cases hd : BivPoly.sub a.toBivPoly b.toBivPoly with
  | nil => rw [hd] at h; simp at h
  | cons p0 tail =>
    rw [hd] at h hsub
    cases tail with
    | nil => simp at h
    | cons p1 rest =>
      dsimp only at h
      split at h
      · rename_i hrest
        simp only [BivPoly.eval, eval_eq_zero_of_bivIsZero rest hrest] at hsub
        by_cases hzero : (polyIsZero p0 && polyIsSingleNonZero p1) = true
        · simp only [hzero, ite_true] at h
          injection h with hr
          rw [← hr]
          simp only [Bool.and_eq_true] at hzero
          rw [eval_eq_zero_of_polyIsZero p0 hzero.1 x] at hsub
          cases p1 with
          | nil => simp [polyIsSingleNonZero] at hzero
          | cons c rest1 =>
            cases rest1 with
            | nil =>
              have hc : c ≠ 0 := by simpa [polyIsSingleNonZero] using hzero.2
              simp only [Poly.eval, Int.mul_zero, Int.add_zero, Int.zero_add] at hsub
              rcases Int.mul_eq_zero.mp hsub with hy | hc0
              · simp [Term.eval]; omega
              · exact absurd hc0 hc
            | cons _ _ => simp [polyIsSingleNonZero] at hzero
        · simp only [hzero] at h
          by_cases hp1 : polyIsConst p1 1 = true
          · simp only [hp1, ite_true] at h
            rw [eval_eq_const_of_polyIsConst p1 1 hp1 x] at hsub
            have hr := polyToTerm0_eval (Poly.neg p0) r h x
            rw [Poly.eval_neg] at hr
            omega
          · simp only [hp1] at h
            by_cases hp1m : polyIsConst p1 (-1) = true
            · simp only [hp1m, ite_true] at h
              rw [eval_eq_const_of_polyIsConst p1 (-1) hp1m x] at hsub
              have hr := polyToTerm0_eval p0 r h x
              omega
            · simp only [hp1m] at h; simp at h
      · simp at h

private def swapXY : Term 1 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨1, by omega⟩
  | .var ⟨1, _⟩ => .var ⟨0, by omega⟩
  | .succ t => .succ (swapXY t)
  | .add a b => .add (swapXY a) (swapXY b)
  | .mul a b => .mul (swapXY a) (swapXY b)

private theorem eval_swapXY (t : Term 1) (x y : Nat) :
    (swapXY t).eval (extendEnv x (fun _ => y)) = t.eval (extendEnv y (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  | succ t ih => simp [swapXY, Term.eval, ih]
  | add a b iha ihb => simp [swapXY, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [swapXY, Term.eval, iha, ihb]

private def substXWithY1Term (r : Term 0) : Term 1 → Term 0
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => r
  | .succ t => .succ (substXWithY1Term r t)
  | .add a b => .add (substXWithY1Term r a) (substXWithY1Term r b)
  | .mul a b => .mul (substXWithY1Term r a) (substXWithY1Term r b)

private theorem eval_substXWithY1Term (r : Term 0) (t : Term 1) (y : Nat) :
    (substXWithY1Term r t).eval (fun _ => y) = t.eval (extendEnv y (fun _ => r.eval (fun _ => y))) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  | succ t ih => simp [substXWithY1Term, Term.eval, ih]
  | add a b iha ihb => simp [substXWithY1Term, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXWithY1Term, Term.eval, iha, ihb]

private def substXWithY1FormAux (r : Term 0) : Nat → Formula 1 → Option (Formula 0)
  | 0, _ => none
  | _ + 1, .eq a b => some (.eq (substXWithY1Term r a) (substXWithY1Term r b))
  | fuel + 1, .not f => (substXWithY1FormAux r fuel f).map .not
  | fuel + 1, .and a b =>
    match substXWithY1FormAux r fuel a, substXWithY1FormAux r fuel b with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | _ + 1, .ex _ => none

private def substXWithY1Form (r : Term 0) (f : Formula 1) : Option (Formula 0) :=
  substXWithY1FormAux r 16 f

private theorem eval_substXWithY1FormAux (r : Term 0) :
    ∀ (fuel : Nat) (f : Formula 1) (f' : Formula 0),
    substXWithY1FormAux r fuel f = some f' →
    ∀ (y : Nat), f'.eval (fun _ => y) ↔ f.eval (extendEnv y (fun _ => r.eval (fun _ => y)))
  | 0, _, _, h, _ => by simp [substXWithY1FormAux] at h
  | fuel + 1, .eq a b, f', h, y => by
    simp only [substXWithY1FormAux, Option.some.injEq] at h
    subst h
    simp [Formula.eval, eval_substXWithY1Term]
  | fuel + 1, .not g, f', h, y => by
    simp only [substXWithY1FormAux] at h
    cases hg : substXWithY1FormAux r fuel g with
    | none => rw [hg] at h; simp at h
    | some g' =>
      rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [Formula.eval]
      exact not_congr (eval_substXWithY1FormAux r fuel g g' hg y)
  | fuel + 1, .and a b, f', h, y => by
    simp only [substXWithY1FormAux] at h
    cases ha : substXWithY1FormAux r fuel a with
    | none => rw [ha] at h; simp at h
    | some a' =>
      rw [ha] at h
      cases hb : substXWithY1FormAux r fuel b with
      | none => rw [hb] at h; simp at h
      | some b' =>
        rw [hb] at h; simp only [Option.some.injEq] at h; subst h
        simp only [Formula.eval]
        exact and_congr (eval_substXWithY1FormAux r fuel a a' ha y)
                        (eval_substXWithY1FormAux r fuel b b' hb y)
  | _ + 1, .ex _, _, h, _ => by simp [substXWithY1FormAux] at h

private theorem eval_substXWithY1Form (r : Term 0) (f : Formula 1) (f' : Formula 0)
    (h : substXWithY1Form r f = some f') (y : Nat) :
    f'.eval (fun _ => y) ↔ f.eval (extendEnv y (fun _ => r.eval (fun _ => y))) :=
  eval_substXWithY1FormAux r 16 f f' h y

private def fastUnsat0 (φ : Formula 0) : Bool :=
  (verdictPolyQF φ == .unsat) || (verdictPolyPos φ == .unsat) ||
  (verdictPNF φ == .unsat) || (verdictMultiVarMod φ == .unsat)

private theorem fastUnsat0_sound (φ : Formula 0) (h : fastUnsat0 φ = true) :
    ∀ m, ¬ Sat φ m := by
  simp only [fastUnsat0, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h1 | h2) | h3) | h4
  · have hs := verdictPolyQF_sound φ; rw [h1] at hs; exact hs
  · have hs := verdictPolyPos_sound φ; rw [h2] at hs; exact hs
  · have hs := verdictPNF_sound φ; rw [h3] at hs; exact hs
  · have hs := verdictMultiVarMod_sound φ; rw [h4] at hs; exact hs

private def tryCancelSubstPair (eqf other : Formula 1) : Bool :=
  match eqf with
  | .eq a b =>
    (match extractCancelY1 a b with
     | some r => fastUnsat0 (other.substBoundAt 0 (Nat.zero_le 0) r)
     | none => false) ||
    (match extractCancelY1 (swapXY a) (swapXY b) with
     | some r =>
       match substXWithY1Form r other with
       | some sub => fastUnsat0 sub
       | none => false
     | none => false) ||
    -- `0 = y1 * y1` (either orientation) forces `y1 = 0`
    (((a == .zero && b == .mul (.var 0) (.var 0)) ||
      (b == .zero && a == .mul (.var 0) (.var 0))) &&
     fastUnsat0 (other.substBoundAt 0 (Nat.zero_le 0) .zero)) ||
    -- `0 = y1 * x` or `0 = x * y1` forces `x = 0 ∨ y1 = 0`
    (((a == .zero && (b == .mul (.var 0) (.var 1) || b == .mul (.var 1) (.var 0))) ||
      (b == .zero && (a == .mul (.var 0) (.var 1) || a == .mul (.var 1) (.var 0)))) &&
     fastUnsat0 (other.substBoundAt 0 (Nat.zero_le 0) .zero) &&
     (match substXWithY1Form .zero other with
      | some sub => fastUnsat0 sub
      | none => false))
  | _ => false

private theorem tryCancelSubstPair_sound (eqf other : Formula 1)
    (h : tryCancelSubstPair eqf other = true) (x y : Nat)
    (heq : eqf.eval (extendEnv y (fun _ => x)))
    (hoth : other.eval (extendEnv y (fun _ => x))) : False := by
  cases eqf with
  | eq a b =>
    simp only [tryCancelSubstPair, Bool.or_eq_true] at h
    rcases h with ((h1 | h2) | h3) | h4
    · cases hr : extractCancelY1 a b with
      | none => rw [hr] at h1; simp at h1
      | some r =>
        rw [hr] at h1
        have hy : y = r.eval (fun _ => x) := extractCancelY1_sound a b r hr x y heq
        have hsub : Sat (other.substBoundAt 0 (Nat.zero_le 0) r) x := by
          have hev := Formula.eval_substBoundAt (d := 0) 0 (Nat.zero_le 0) r other (fun _ => x)
          have hins : insertEnvAt (d := 0) 0 (Nat.zero_le 0) (r.eval (fun _ => x)) (fun _ => x) =
              extendEnv y (fun _ => x) :=
            fin2_eq _ _ (by simp [insertEnvAt, extendEnv, hy]) rfl
          rw [hins] at hev
          exact hev.mpr hoth
        exact fastUnsat0_sound _ h1 x hsub
    · cases hr : extractCancelY1 (swapXY a) (swapXY b) with
      | none => rw [hr] at h2; simp at h2
      | some r =>
        rw [hr] at h2
        dsimp only at h2
        cases hsubf : substXWithY1Form r other with
        | none => rw [hsubf] at h2; simp at h2
        | some sub =>
          rw [hsubf] at h2
          dsimp only at h2
          have heq' : (swapXY a).eval (extendEnv x (fun _ => y)) =
              (swapXY b).eval (extendEnv x (fun _ => y)) := by
            rw [eval_swapXY, eval_swapXY]; exact heq
          have hx : x = r.eval (fun _ => y) := extractCancelY1_sound (swapXY a) (swapXY b) r hr y x heq'
          have hsat : Sat sub y := by
            show sub.eval (fun _ => y)
            rw [eval_substXWithY1Form r other sub hsubf y, ← hx]
            exact hoth
          exact fastUnsat0_sound sub h2 y hsat
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h3
      obtain ⟨hpat, hunsat⟩ := h3
      have hy0 : y = 0 := by
        rcases hpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Formula.eval, Term.eval, extendEnv] at heq
          rcases Nat.mul_eq_zero.mp heq.symm with h0 | h0 <;> exact h0
        · simp only [Formula.eval, Term.eval, extendEnv] at heq
          rcases Nat.mul_eq_zero.mp heq with h0 | h0 <;> exact h0
      have hsub : Sat (other.substBoundAt 0 (Nat.zero_le 0) .zero) x := by
        have hev := Formula.eval_substBoundAt (d := 0) 0 (Nat.zero_le 0) .zero other (fun _ => x)
        have hins : insertEnvAt (d := 0) 0 (Nat.zero_le 0) ((Term.zero : Term 0).eval (fun _ => x)) (fun _ => x) =
            extendEnv y (fun _ => x) :=
          fin2_eq _ _ (by simp [insertEnvAt, extendEnv, Term.eval, hy0]) rfl
        rw [hins] at hev
        exact hev.mpr hoth
      exact fastUnsat0_sound _ hunsat x hsub
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h4
      obtain ⟨⟨hpat, hunsat_y⟩, hunsat_x⟩ := h4
      have hxy0 : y = 0 ∨ x = 0 := by
        rcases hpat with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · simp only [Formula.eval, Term.eval, extendEnv] at heq; exact Nat.mul_eq_zero.mp heq.symm
        · simp only [Formula.eval, Term.eval, extendEnv] at heq; exact (Nat.mul_eq_zero.mp heq.symm).symm
        · simp only [Formula.eval, Term.eval, extendEnv] at heq; exact Nat.mul_eq_zero.mp heq
        · simp only [Formula.eval, Term.eval, extendEnv] at heq; exact (Nat.mul_eq_zero.mp heq).symm
      rcases hxy0 with hy0 | hx0
      · have hsub : Sat (other.substBoundAt 0 (Nat.zero_le 0) .zero) x := by
          have hev := Formula.eval_substBoundAt (d := 0) 0 (Nat.zero_le 0) .zero other (fun _ => x)
          have hins : insertEnvAt (d := 0) 0 (Nat.zero_le 0) ((Term.zero : Term 0).eval (fun _ => x)) (fun _ => x) =
              extendEnv y (fun _ => x) :=
            fin2_eq _ _ (by simp [insertEnvAt, extendEnv, Term.eval, hy0]) rfl
          rw [hins] at hev
          exact hev.mpr hoth
        exact fastUnsat0_sound _ hunsat_y x hsub
      · cases hsubf : substXWithY1Form .zero other with
        | none => rw [hsubf] at hunsat_x; simp at hunsat_x
        | some sub =>
          rw [hsubf] at hunsat_x
          have hsat : Sat sub y := by
            show sub.eval (fun _ => y)
            rw [eval_substXWithY1Form .zero other sub hsubf y]
            simpa [Term.eval, hx0] using hoth
          exact fastUnsat0_sound sub hunsat_x y hsat
  | not _ | and _ _ | ex _ => simp [tryCancelSubstPair] at h

def verdictConjCancelSubst : Formula 0 → Verdict
  | .ex (.and f1 f2) =>
    if tryCancelSubstPair f1 f2 || tryCancelSubstPair f2 f1 then .unsat else .unknown
  | _ => .unknown

theorem verdictConjCancelSubst_sound (φ : Formula 0) :
    (verdictConjCancelSubst φ).Holds φ := by
  match φ with
  | .ex (.and f1 f2) =>
    simp only [verdictConjCancelSubst]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro m ⟨y, h1, h2⟩
      rcases h with hl | hr
      · exact tryCancelSubstPair_sound f1 f2 hl m y h1 h2
      · exact tryCancelSubstPair_sound f2 f1 hr m y h2 h1
    · trivial
  | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _) => trivial

def conjCancelSubstDecider : Decider :=
  ⟨verdictConjCancelSubst, verdictConjCancelSubst_sound⟩

/-! ## 4. `forallExOvershootAndModDecider`: Overshoot & modular-gap for `∀y1. ∃y2. a = b` -/

private def termIndepY1Y2 (t : Term 2) : Bool :=
  !t.usesVarAt 0 && !t.usesVarAt 1

private theorem eval_indep_of_termIndepY1Y2 (t : Term 2) (h : termIndepY1Y2 t = true)
    (x y1 y2 y1' y2' : Nat) :
    t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv y2' (extendEnv y1' (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [termIndepY1Y2, Bool.and_eq_true, Bool.not_eq_true', Term.usesVarAt, beq_eq_false_iff_ne] at h
    match i with
    | ⟨0, _⟩ => exact absurd rfl h.1
    | ⟨1, _⟩ => exact absurd rfl h.2
    | ⟨2, _⟩ => rfl
  | succ t ih =>
    simp only [termIndepY1Y2, Term.usesVarAt] at h
    simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termIndepY1Y2, Term.usesVarAt, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    simp [Term.eval,
      iha (by simp [termIndepY1Y2, h.1.1, h.2.1]),
      ihb (by simp [termIndepY1Y2, h.1.2, h.2.2])]
  | mul a b iha ihb =>
    simp only [termIndepY1Y2, Term.usesVarAt, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    simp [Term.eval,
      iha (by simp [termIndepY1Y2, h.1.1, h.2.1]),
      ihb (by simp [termIndepY1Y2, h.1.2, h.2.2])]

private def forallExModGap (m : Nat) (a b : Term 2) : Bool :=
  (List.range m).all fun rx =>
    (List.range m).any fun ry1 =>
      (List.range m).all fun ry2 =>
        let env := extendEnv ry2 (extendEnv ry1 (fun _ => rx))
        a.evalMod m env != b.evalMod m env

private theorem forallExModGap_sound (m : Nat) (hm : 0 < m) (a b : Term 2)
    (h : forallExModGap m a b = true) (x : Nat) :
    ¬ (∀ y1 : Nat, ∃ y2 : Nat,
        a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
        b.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  intro hall
  simp only [forallExModGap, List.all_eq_true, List.any_eq_true, List.mem_range, bne_iff_ne] at h
  obtain ⟨ry1, _, hry2_all⟩ := h (x % m) (Nat.mod_lt x hm)
  obtain ⟨y2, heq⟩ := hall ry1
  have hne := hry2_all (y2 % m) (Nat.mod_lt y2 hm)
  have hcongr : ∀ i : Fin 3,
      extendEnv (y2 % m) (extendEnv ry1 (fun _ => x % m)) i % m =
      extendEnv y2 (extendEnv ry1 (fun _ => x)) i % m := by
    intro ⟨i, hi⟩
    match i with
    | 0 => simp [extendEnv]
    | 1 => simp [extendEnv]
    | 2 => simp [extendEnv]
  have ha := Term.evalMod_congr m _ _ hcongr a
  have hb := Term.evalMod_congr m _ _ hcongr b
  rw [Term.evalMod_eq, Term.evalMod_eq] at ha hb
  rw [heq] at ha
  exact hne (by rw [Term.evalMod_eq, Term.evalMod_eq]; exact ha.trans hb.symm)

def verdictForallExOvershootAndMod : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if (termIndepY1Y2 b && a.geTerm (.var ⟨1, by omega⟩)) ||
       (termIndepY1Y2 a && b.geTerm (.var ⟨1, by omega⟩)) ||
       forallExModGap 4 a b || forallExModGap 8 a b ||
       forallExModGap 9 a b || forallExModGap 3 a b ||
       forallExModGap 5 a b then
      .unsat
    else .unknown
  | _ => .unknown

theorem verdictForallExOvershootAndMod_sound (φ : Formula 0) :
    (verdictForallExOvershootAndMod φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    simp only [verdictForallExOvershootAndMod]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      intro x hsat
      have hall : ∀ y1 : Nat, ∃ y2 : Nat,
          a.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
          b.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
        intro y1
        exact Classical.byContradiction fun hno => hsat ⟨y1, hno⟩
      rcases h with (((((⟨hind, hge⟩ | ⟨hind, hge⟩) | hm4) | hm8) | hm9) | hm3) | hm5
      · let c := b.eval (extendEnv 0 (extendEnv 0 (fun _ => x)))
        obtain ⟨y2, hy2⟩ := hall (c + 1)
        have h1 := Term.eval_geTerm a (.var ⟨1, by omega⟩) hge (extendEnv y2 (extendEnv (c + 1) (fun _ => x)))
        have h2 := eval_indep_of_termIndepY1Y2 b hind x (c + 1) y2 0 0
        simp only [Term.eval, extendEnv] at h1
        omega
      · let c := a.eval (extendEnv 0 (extendEnv 0 (fun _ => x)))
        obtain ⟨y2, hy2⟩ := hall (c + 1)
        have h1 := Term.eval_geTerm b (.var ⟨1, by omega⟩) hge (extendEnv y2 (extendEnv (c + 1) (fun _ => x)))
        have h2 := eval_indep_of_termIndepY1Y2 a hind x (c + 1) y2 0 0
        simp only [Term.eval, extendEnv] at h1
        omega
      · exact forallExModGap_sound 4 (by omega) a b hm4 x hall
      · exact forallExModGap_sound 8 (by omega) a b hm8 x hall
      · exact forallExModGap_sound 9 (by omega) a b hm9 x hall
      · exact forallExModGap_sound 3 (by omega) a b hm3 x hall
      · exact forallExModGap_sound 5 (by omega) a b hm5 x hall
    · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) => trivial

def forallExOvershootAndModDecider : Decider :=
  ⟨verdictForallExOvershootAndMod, verdictForallExOvershootAndMod_sound⟩

/-! ## 5. Bivariate-in-`(u, v)` linear elimination for `∃¬∃∃`, `∀∀∃`, `∃∀∃`, `∀∃∃` -/

/-- True if `BivPoly.eval bp u v ≥ 0` for all `u, v : Nat`. -/
private def bivIsNonnegNat (bp : BivPoly) : Bool :=
  match bp with
  | [] => true
  | p0 :: rest =>
    polyIsNonnegNat p0 &&
    match rest with
    | [] => true
    | [p1] => polyIsNonnegNat p1
    | p1 :: p2 :: tail =>
      (polyIsNonnegNat p1 && polyIsNonnegNat p2 && tail.all polyIsNonnegNat) ||
      (polyIsNonnegNat (Poly.add p1 p2) && polyIsNonnegNat p2 && tail.all polyIsNonnegNat)

private theorem biv_eval_nonneg_of_all (ps : BivPoly) (h : ps.all polyIsNonnegNat = true)
    (u v : Nat) : 0 ≤ BivPoly.eval ps u v := by
  induction ps with
  | nil => simp [BivPoly.eval]
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [BivPoly.eval]
    have hp := eval_nonneg_of_polyIsNonnegNat p h.1 u
    have hr := ih h.2
    have hmul : 0 ≤ (v : Int) * BivPoly.eval rest u v := Int.mul_nonneg (Int.natCast_nonneg v) hr
    omega

private theorem eval_nonneg_of_bivIsNonnegNat (bp : BivPoly) (h : bivIsNonnegNat bp = true)
    (u v : Nat) : 0 ≤ BivPoly.eval bp u v := by
  cases bp with
  | nil => simp [BivPoly.eval]
  | cons p0 rest =>
    simp only [bivIsNonnegNat, Bool.and_eq_true] at h
    have hp0 := eval_nonneg_of_polyIsNonnegNat p0 h.1 u
    cases rest with
    | nil => simp only [BivPoly.eval]; omega
    | cons p1 rest2 =>
      cases rest2 with
      | nil =>
        have hp1 := eval_nonneg_of_polyIsNonnegNat p1 h.2 u
        simp only [BivPoly.eval]
        have hmul : 0 ≤ (v : Int) * (Poly.eval p1 u + (v : Int) * 0) :=
          Int.mul_nonneg (Int.natCast_nonneg v) (by omega)
        exact Int.add_nonneg hp0 hmul
      | cons p2 tail =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        simp only [BivPoly.eval]
        rcases h.2 with ⟨⟨hp1, hp2⟩, htail⟩ | ⟨⟨hp12, hp2⟩, htail⟩
        · have h1 := eval_nonneg_of_polyIsNonnegNat p1 hp1 u
          have h2 := eval_nonneg_of_polyIsNonnegNat p2 hp2 u
          have ht := biv_eval_nonneg_of_all tail htail u v
          have hm1 : 0 ≤ (v : Int) * BivPoly.eval tail u v := Int.mul_nonneg (Int.natCast_nonneg v) ht
          have hm2 : 0 ≤ (v : Int) * (Poly.eval p2 u + (v : Int) * BivPoly.eval tail u v) :=
            Int.mul_nonneg (Int.natCast_nonneg v) (by omega)
          have hm3 : 0 ≤ (v : Int) * (Poly.eval p1 u + (v : Int) * (Poly.eval p2 u + (v : Int) * BivPoly.eval tail u v)) :=
            Int.mul_nonneg (Int.natCast_nonneg v) (by omega)
          exact Int.add_nonneg hp0 hm3
        · have h12 := eval_nonneg_of_polyIsNonnegNat (Poly.add p1 p2) hp12 u
          rw [Poly.eval_add] at h12
          have h2 := eval_nonneg_of_polyIsNonnegNat p2 hp2 u
          have ht := biv_eval_nonneg_of_all tail htail u v
          have hm1 : 0 ≤ (v : Int) * BivPoly.eval tail u v := Int.mul_nonneg (Int.natCast_nonneg v) ht
          cases v with
          | zero => simp; omega
          | succ v' =>
            have hge1 : (1 : Int) ≤ ((v' + 1 : Nat) : Int) := by omega
            have hmul : 1 * Poly.eval p2 u ≤ ((v' + 1 : Nat) : Int) * Poly.eval p2 u :=
              Int.mul_le_mul_of_nonneg_right hge1 h2
            have hm2 : 0 ≤ ((v' + 1 : Nat) : Int) * (((v' + 1 : Nat) : Int) * BivPoly.eval tail u (v' + 1)) :=
              Int.mul_nonneg (Int.natCast_nonneg _) hm1
            have hinner : 0 ≤ Poly.eval p1 u + ((v' + 1 : Nat) : Int) * (Poly.eval p2 u + ((v' + 1 : Nat) : Int) * BivPoly.eval tail u (v' + 1)) := by
              rw [Int.mul_add]; omega
            have hout : 0 ≤ ((v' + 1 : Nat) : Int) * (Poly.eval p1 u + ((v' + 1 : Nat) : Int) * (Poly.eval p2 u + ((v' + 1 : Nat) : Int) * BivPoly.eval tail u (v' + 1))) :=
              Int.mul_nonneg (Int.natCast_nonneg _) hinner
            exact Int.add_nonneg hp0 hout

private def trivEval : List BivPoly → Int → Int → Int → Int
  | [], _, _, _ => 0
  | b :: bs, u, v, z => BivPoly.eval b u v + z * trivEval bs u v z

private def trivAdd : List BivPoly → List BivPoly → List BivPoly
  | [], q => q
  | p, [] => p
  | x :: xs, y :: ys => BivPoly.add x y :: trivAdd xs ys

private def trivNeg : List BivPoly → List BivPoly
  | [] => []
  | x :: xs => BivPoly.neg x :: trivNeg xs

private def trivSub (p q : List BivPoly) : List BivPoly :=
  trivAdd p (trivNeg q)

private def trivScale (c : BivPoly) : List BivPoly → List BivPoly
  | [] => []
  | x :: xs => BivPoly.mul c x :: trivScale c xs

private def trivMul : List BivPoly → List BivPoly → List BivPoly
  | [], _ => []
  | x :: xs, q => trivAdd (trivScale x q) ([] :: trivMul xs q)

private def term2ToTrivClean : Term 2 → List BivPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [[1]]]
  | .var ⟨1, _⟩ => [[[], [1]]]
  | .var ⟨2, _⟩ => [[[0, 1]]]
  | .succ t => trivAdd [[[1]]] (term2ToTrivClean t)
  | .add a b => trivAdd (term2ToTrivClean a) (term2ToTrivClean b)
  | .mul a b => trivMul (term2ToTrivClean a) (term2ToTrivClean b)

private theorem trivEval_add (p q : List BivPoly) (u v z : Int) :
    trivEval (trivAdd p q) u v z = trivEval p u v z + trivEval q u v z := by
  induction p generalizing q with
  | nil => simp [trivAdd, trivEval]
  | cons a ps ih =>
    cases q with
    | nil => simp [trivAdd, trivEval]
    | cons b qs =>
      simp only [trivAdd, trivEval, BivPoly.eval_add, ih qs]
      rw [Int.mul_add]; omega

private theorem trivEval_neg (p : List BivPoly) (u v z : Int) :
    trivEval (trivNeg p) u v z = -trivEval p u v z := by
  induction p with
  | nil => simp [trivNeg, trivEval]
  | cons a ps ih =>
    simp only [trivNeg, trivEval, BivPoly.eval_neg, ih]
    rw [Int.mul_neg]; omega

private theorem trivEval_sub (p q : List BivPoly) (u v z : Int) :
    trivEval (trivSub p q) u v z = trivEval p u v z - trivEval q u v z := by
  simp only [trivSub, trivEval_add, trivEval_neg]; omega

private theorem trivEval_scale (c : BivPoly) (p : List BivPoly) (u v z : Int) :
    trivEval (trivScale c p) u v z = BivPoly.eval c u v * trivEval p u v z := by
  induction p with
  | nil => simp [trivScale, trivEval]
  | cons a ps ih =>
    simp only [trivScale, trivEval, BivPoly.eval_mul, ih]
    rw [Int.mul_add, Int.mul_left_comm]

private theorem trivEval_mul (p q : List BivPoly) (u v z : Int) :
    trivEval (trivMul p q) u v z = trivEval p u v z * trivEval q u v z := by
  induction p with
  | nil => simp [trivMul, trivEval]
  | cons a ps ih =>
    simp only [trivMul, trivEval_add, trivEval_scale, trivEval, ih]
    simp only [BivPoly.eval, Int.zero_add]
    rw [Int.add_mul, Int.mul_assoc]

private theorem trivEval_term2 (t : Term 2) (u v z : Nat) :
    trivEval (term2ToTrivClean t) u v z = (t.eval (extendEnv z (extendEnv v (fun _ => u))) : Int) := by
  induction t with
  | zero => simp [term2ToTrivClean, trivEval, Term.eval]
  | var i =>
    match i with
    | ⟨0, _⟩ => simp [term2ToTrivClean, trivEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | ⟨1, _⟩ => simp [term2ToTrivClean, trivEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | ⟨2, _⟩ => simp [term2ToTrivClean, trivEval, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih =>
    simp only [term2ToTrivClean, trivEval_add, ih, Term.eval]
    simp only [trivEval, BivPoly.eval, Poly.eval]
    omega
  | add a b iha ihb =>
    simp only [term2ToTrivClean, trivEval_add, iha, ihb, Term.eval, Int.natCast_add]
  | mul a b iha ihb =>
    simp only [term2ToTrivClean, trivEval_mul, iha, ihb, Term.eval, Int.natCast_mul]

private def bivIsConst (bp : BivPoly) (c : Int) : Bool :=
  match bp with
  | [] => c == 0
  | p0 :: rest => polyIsConst p0 c && bivIsZero rest

private theorem eval_eq_const_of_bivIsConst (bp : BivPoly) (c : Int)
    (h : bivIsConst bp c = true) (u v : Int) : BivPoly.eval bp u v = c := by
  cases bp with
  | nil => simp only [bivIsConst, beq_iff_eq] at h; simp [BivPoly.eval, h]
  | cons p0 rest =>
    simp only [bivIsConst, Bool.and_eq_true] at h
    simp [BivPoly.eval, eval_eq_const_of_polyIsConst p0 c h.1 u,
      eval_eq_zero_of_bivIsZero rest h.2 u v]

private def trivIsZero (ts : List BivPoly) : Bool :=
  ts.all bivIsZero

private theorem eval_eq_zero_of_trivIsZero (ts : List BivPoly) (h : trivIsZero ts = true)
    (u v z : Int) : trivEval ts u v z = 0 := by
  induction ts with
  | nil => rfl
  | cons b rest ih =>
    simp only [trivIsZero, List.all_cons, Bool.and_eq_true] at h
    simp [trivEval, eval_eq_zero_of_bivIsZero b h.1 u v, ih h.2]

/-- True if `∀ u v : Nat, ∃ z : Nat, a(u, v, z) = b(u, v, z)` via linear-in-`z` elimination
    (`b0(u, v) + (±1) * z = 0` with `∓b0(u, v) ≥ 0` on `Nat²`). -/
private def trivLinearInZAlwaysSat (a b : Term 2) : Bool :=
  match trivSub (term2ToTrivClean a) (term2ToTrivClean b) with
  | [] => true
  | [b0] => bivIsZero b0
  | b0 :: b1 :: rest =>
    trivIsZero rest &&
    ((bivIsConst b1 1 && bivIsNonnegNat (BivPoly.neg b0)) ||
     (bivIsConst b1 (-1) && bivIsNonnegNat b0))

private theorem trivLinearInZAlwaysSat_sound (a b : Term 2) (h : trivLinearInZAlwaysSat a b = true)
    (u v : Nat) :
    ∃ z : Nat,
      a.eval (extendEnv z (extendEnv v (fun _ => u))) =
      b.eval (extendEnv z (extendEnv v (fun _ => u))) := by
  unfold trivLinearInZAlwaysSat at h
  have hsub : ∀ z : Nat,
      trivEval (trivSub (term2ToTrivClean a) (term2ToTrivClean b)) u v z =
      (a.eval (extendEnv z (extendEnv v (fun _ => u))) : Int) -
      (b.eval (extendEnv z (extendEnv v (fun _ => u))) : Int) := by
    intro z
    rw [trivEval_sub, trivEval_term2, trivEval_term2]
  cases hd : trivSub (term2ToTrivClean a) (term2ToTrivClean b) with
  | nil =>
    refine ⟨0, ?_⟩
    have hthis := hsub 0; rw [hd] at hthis; simp only [trivEval] at hthis; omega
  | cons b0 tail =>
    rw [hd] at h
    cases tail with
    | nil =>
      refine ⟨0, ?_⟩
      have hthis := hsub 0; rw [hd] at hthis
      simp only [trivEval, eval_eq_zero_of_bivIsZero b0 h u v] at hthis
      omega
    | cons b1 rest =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hrest, hcases⟩ := h
      rcases hcases with ⟨hb1, hnn⟩ | ⟨hb1, hnn⟩
      · have hval : 0 ≤ BivPoly.eval (BivPoly.neg b0) u v :=
          eval_nonneg_of_bivIsNonnegNat _ hnn u v
        rw [BivPoly.eval_neg] at hval
        refine ⟨(-BivPoly.eval b0 u v).toNat, ?_⟩
        have hthis := hsub (-BivPoly.eval b0 u v).toNat
        rw [hd] at hthis
        simp only [trivEval, eval_eq_const_of_bivIsConst b1 1 hb1 u v,
          eval_eq_zero_of_trivIsZero rest hrest] at hthis
        have hto : ((-BivPoly.eval b0 u v).toNat : Int) = -BivPoly.eval b0 u v :=
          Int.toNat_of_nonneg hval
        rw [hto] at hthis
        omega
      · have hval : 0 ≤ BivPoly.eval b0 u v := eval_nonneg_of_bivIsNonnegNat _ hnn u v
        refine ⟨(BivPoly.eval b0 u v).toNat, ?_⟩
        have hthis := hsub (BivPoly.eval b0 u v).toNat
        rw [hd] at hthis
        simp only [trivEval, eval_eq_const_of_bivIsConst b1 (-1) hb1 u v,
          eval_eq_zero_of_trivIsZero rest hrest] at hthis
        have hto : ((BivPoly.eval b0 u v).toNat : Int) = BivPoly.eval b0 u v :=
          Int.toNat_of_nonneg hval
        rw [hto] at hthis
        omega

private def liftY2 : Term 1 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨1, by omega⟩
  | .var ⟨1, _⟩ => .var ⟨2, by omega⟩
  | .succ t => .succ (liftY2 t)
  | .add a b => .add (liftY2 a) (liftY2 b)
  | .mul a b => .mul (liftY2 a) (liftY2 b)

/-- Substitute `var k` (`k ∈ {0, 1}`) of a `Term 3` with a `Term 1` (depending on `(x, y1)`),
    lowering `Term 3` to `Term 2` (with remaining vars `var 0` = other inner var, `var 1 = y1`, `var 2 = x`). -/
private def substInner3 (k : Nat) (r : Term 1) : Term 3 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => if k == 0 then liftY2 r else .var ⟨0, by omega⟩
  | .var ⟨1, _⟩ => if k == 1 then liftY2 r else .var ⟨0, by omega⟩
  | .var ⟨2, _⟩ => .var ⟨1, by omega⟩
  | .var ⟨3, _⟩ => .var ⟨2, by omega⟩
  | .succ t => .succ (substInner3 k r t)
  | .add a b => .add (substInner3 k r a) (substInner3 k r b)
  | .mul a b => .mul (substInner3 k r a) (substInner3 k r b)

private theorem eval_liftY2 (r : Term 1) (x y1 z : Nat) :
    (liftY2 r).eval (extendEnv z (extendEnv y1 (fun _ => x))) =
    r.eval (extendEnv y1 (fun _ => x)) := by
  induction r with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  | succ t ih => simp [liftY2, Term.eval, ih]
  | add a b iha ihb => simp [liftY2, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [liftY2, Term.eval, iha, ihb]

private theorem eval_substInner3_0 (r : Term 1) (t : Term 3) (x y1 z : Nat) :
    (substInner3 0 r t).eval (extendEnv z (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv (r.eval (extendEnv y1 (fun _ => x))) (extendEnv z (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => simp [substInner3, eval_liftY2, Term.eval, extendEnv]
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  | succ t ih => simp [substInner3, Term.eval, ih]
  | add a b iha ihb => simp [substInner3, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substInner3, Term.eval, iha, ihb]

private theorem eval_substInner3_1 (r : Term 1) (t : Term 3) (x y1 z : Nat) :
    (substInner3 1 r t).eval (extendEnv z (extendEnv y1 (fun _ => x))) =
    t.eval (extendEnv z (extendEnv (r.eval (extendEnv y1 (fun _ => x))) (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => simp [substInner3, eval_liftY2, Term.eval, extendEnv]
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  | succ t ih => simp [substInner3, Term.eval, ih]
  | add a b iha ihb => simp [substInner3, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substInner3, Term.eval, iha, ihb]

private def choiceTerms1 : List (Term 1) :=
  [ .zero
  , .succ .zero
  , .var 0
  , .var 1
  , .succ (.var 0)
  , .succ (.var 1)
  ]

/-- Instantiate `x` (`var 3`) to constant `c` in `Term 3`, collapsing to `Term 2`
    in `(y1, y2, y3)`. -/
private def substX3Const (c : Nat) : Term 3 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨0, by omega⟩
  | .var ⟨1, _⟩ => .var ⟨1, by omega⟩
  | .var ⟨2, _⟩ => .var ⟨2, by omega⟩
  | .var ⟨3, _⟩ => (Term.numeral c).liftX 2
  | .succ t => .succ (substX3Const c t)
  | .add a b => .add (substX3Const c a) (substX3Const c b)
  | .mul a b => .mul (substX3Const c a) (substX3Const c b)

private theorem eval_substX3Const (c : Nat) (t : Term 3) (y1 y2 y3 : Nat) :
    (substX3Const c t).eval (extendEnv y3 (extendEnv y2 (fun _ => y1))) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => c)))) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => simp [substX3Const, Term.eval_liftX, Term.eval_numeral, Term.eval, extendEnv]
  | succ t ih => simp [substX3Const, Term.eval, ih]
  | add a b iha ihb => simp [substX3Const, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substX3Const, Term.eval, iha, ihb]

/-- Instantiate `(x, y1)` to constants `(cx, cy1)` in `Term 3`, collapsing to `Term 1`
    in `(y2, y3)`. -/
private def substXY1Const (cx cy1 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨0, by omega⟩
  | .var ⟨1, _⟩ => .var ⟨1, by omega⟩
  | .var ⟨2, _⟩ => (Term.numeral cy1).liftX 1
  | .var ⟨3, _⟩ => (Term.numeral cx).liftX 1
  | .succ t => .succ (substXY1Const cx cy1 t)
  | .add a b => .add (substXY1Const cx cy1 a) (substXY1Const cx cy1 b)
  | .mul a b => .mul (substXY1Const cx cy1 a) (substXY1Const cx cy1 b)

private theorem eval_substXY1Const (cx cy1 : Nat) (t : Term 3) (y2 y3 : Nat) :
    (substXY1Const cx cy1 t).eval (extendEnv y3 (fun _ => y2)) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv cy1 (fun _ => cx)))) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => simp [substXY1Const, Term.eval_liftX, Term.eval_numeral, Term.eval, extendEnv]
    | ⟨3, _⟩ => simp [substXY1Const, Term.eval_liftX, Term.eval_numeral, Term.eval, extendEnv]
  | succ t ih => simp [substXY1Const, Term.eval, ih]
  | add a b iha ihb => simp [substXY1Const, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXY1Const, Term.eval, iha, ihb]

/-- Unified higher-quantifier linear-elimination decider covering:
    - `∃y1. ¬(∃y2. a = b)` → `.unsat` (via `trivLinearInZAlwaysSat`)
    - `∃y1. ¬(∃y2. ∃y3. a = b)` → `.unsat` (fix `y2`/`y3` to `choiceTerms1`, solve linearly)
    - `¬(∃y1. ∃y2. ¬(∃y3. a = b))` (`∀y1 ∀y2 ∃y3`) → `.witness c` for `c ∈ {0, 1, 2}`
    - `∃y1. ¬(∃y2. ¬(∃y3. a = b))` (`∃y1 ∀y2 ∃y3`) → `.witness c` for `c ∈ {0, 1, 2}`
    - `¬(∃y1. ¬(∃y2. ∃y3. a = b))` (`∀y1 ∃y2 ∃y3`) → `.witness c` for `c ∈ {0, 1, 2}` -/
def verdictHigherLinearElim : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) =>
    if trivLinearInZAlwaysSat a b then .unsat else .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    if choiceTerms1.any (fun r =>
         trivLinearInZAlwaysSat (substInner3 0 r a) (substInner3 0 r b) ||
         trivLinearInZAlwaysSat (substInner3 1 r a) (substInner3 1 r b)) then
      .unsat
    else .unknown
  | .not (.ex (.ex (.not (.ex (.eq a b))))) =>
    if trivLinearInZAlwaysSat (substX3Const 0 a) (substX3Const 0 b) then .witness 0
    else if trivLinearInZAlwaysSat (substX3Const 1 a) (substX3Const 1 b) then .witness 1
    else if trivLinearInZAlwaysSat (substX3Const 2 a) (substX3Const 2 b) then .witness 2
    else .unknown
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    let checkX (cx : Nat) : Bool :=
      (List.range 3).any fun cy1 =>
        bivAlwaysSatExt (substXY1Const cx cy1 a) (substXY1Const cx cy1 b)
    if checkX 0 then .witness 0
    else if checkX 1 then .witness 1
    else if checkX 2 then .witness 2
    else .unknown
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    if ex2AlwaysSat (substX3Const 0 a) (substX3Const 0 b) then .witness 0
    else if ex2AlwaysSat (substX3Const 1 a) (substX3Const 1 b) then .witness 1
    else if ex2AlwaysSat (substX3Const 2 a) (substX3Const 2 b) then .witness 2
    else .unknown
  | _ => .unknown

theorem verdictHigherLinearElim_sound (φ : Formula 0) :
    (verdictHigherLinearElim φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    simp only [verdictHigherLinearElim]
    split
    · rename_i h
      intro x ⟨y1, hno⟩
      exact hno (trivLinearInZAlwaysSat_sound a b h x y1)
    · trivial
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    simp only [verdictHigherLinearElim]
    split
    · rename_i h
      simp only [List.any_eq_true, Bool.or_eq_true] at h
      obtain ⟨r, _, hr | hr⟩ := h
      · intro x ⟨y1, hno⟩
        obtain ⟨z, hz⟩ := trivLinearInZAlwaysSat_sound _ _ hr x y1
        rw [eval_substInner3_0, eval_substInner3_0] at hz
        exact hno ⟨z, r.eval (extendEnv y1 (fun _ => x)), hz⟩
      · intro x ⟨y1, hno⟩
        obtain ⟨z, hz⟩ := trivLinearInZAlwaysSat_sound _ _ hr x y1
        rw [eval_substInner3_1, eval_substInner3_1] at hz
        exact hno ⟨r.eval (extendEnv y1 (fun _ => x)), z, hz⟩
    · trivial
  | .not (.ex (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictHigherLinearElim]
    split
    · rename_i h0
      intro ⟨y1, y2, hno⟩
      obtain ⟨y3, hy3⟩ := trivLinearInZAlwaysSat_sound _ _ h0 y1 y2
      rw [eval_substX3Const, eval_substX3Const] at hy3
      exact hno ⟨y3, hy3⟩
    · split
      · rename_i _ h1
        intro ⟨y1, y2, hno⟩
        obtain ⟨y3, hy3⟩ := trivLinearInZAlwaysSat_sound _ _ h1 y1 y2
        rw [eval_substX3Const, eval_substX3Const] at hy3
        exact hno ⟨y3, hy3⟩
      · split
        · rename_i _ _ h2
          intro ⟨y1, y2, hno⟩
          obtain ⟨y3, hy3⟩ := trivLinearInZAlwaysSat_sound _ _ h2 y1 y2
          rw [eval_substX3Const, eval_substX3Const] at hy3
          exact hno ⟨y3, hy3⟩
        · trivial
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictHigherLinearElim]
    split
    · rename_i h0
      simp only [List.any_eq_true] at h0
      obtain ⟨cy1, _, hsat⟩ := h0
      refine ⟨cy1, fun ⟨y2, hno⟩ => ?_⟩
      obtain ⟨y3, hy3⟩ := bivAlwaysSatExt_sound _ _ hsat y2
      rw [eval_substXY1Const, eval_substXY1Const] at hy3
      exact hno ⟨y3, hy3⟩
    · split
      · rename_i _ h1
        simp only [List.any_eq_true] at h1
        obtain ⟨cy1, _, hsat⟩ := h1
        refine ⟨cy1, fun ⟨y2, hno⟩ => ?_⟩
        obtain ⟨y3, hy3⟩ := bivAlwaysSatExt_sound _ _ hsat y2
        rw [eval_substXY1Const, eval_substXY1Const] at hy3
        exact hno ⟨y3, hy3⟩
      · split
        · rename_i _ _ h2
          simp only [List.any_eq_true] at h2
          obtain ⟨cy1, _, hsat⟩ := h2
          refine ⟨cy1, fun ⟨y2, hno⟩ => ?_⟩
          obtain ⟨y3, hy3⟩ := bivAlwaysSatExt_sound _ _ hsat y2
          rw [eval_substXY1Const, eval_substXY1Const] at hy3
          exact hno ⟨y3, hy3⟩
        · trivial
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    simp only [verdictHigherLinearElim]
    split
    · rename_i h0
      intro ⟨y1, hno⟩
      obtain ⟨y2, y3, hy⟩ := ex2AlwaysSat_sound _ _ h0 y1
      rw [eval_substX3Const, eval_substX3Const] at hy
      exact hno ⟨y2, y3, hy⟩
    · split
      · rename_i _ h1
        intro ⟨y1, hno⟩
        obtain ⟨y2, y3, hy⟩ := ex2AlwaysSat_sound _ _ h1 y1
        rw [eval_substX3Const, eval_substX3Const] at hy
        exact hno ⟨y2, y3, hy⟩
      · split
        · rename_i _ _ h2
          intro ⟨y1, hno⟩
          obtain ⟨y2, y3, hy⟩ := ex2AlwaysSat_sound _ _ h2 y1
          rw [eval_substX3Const, eval_substX3Const] at hy
          exact hno ⟨y2, y3, hy⟩
        · trivial
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _)))))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.not _))))) | .not (.ex (.ex (.not (.ex (.and _ _))))) | .not (.ex (.ex (.not (.ex (.ex _)))))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex (.not _))))) | .not (.ex (.not (.ex (.ex (.and _ _))))) | .not (.ex (.not (.ex (.ex (.ex _))))) =>
    trivial

def higherLinearElimDecider : Decider :=
  ⟨verdictHigherLinearElim, verdictHigherLinearElim_sound⟩

/-! ## 6. `forallExNeqWitnessDecider`, `notExExModWitnessDecider`, `notExAndWitnessDecider`, `topAndRefuteDecider` -/

/-- Substitute `x` (`Fin.last d`) with constant `c` in `Term d`, keeping `d` bound vars. -/
private def substXConstTerm {d : Nat} (c : Nat) : Term (d + 1) → Term d
  | .zero => .zero
  | .var i =>
    if h : i.val < d + 1 then .var ⟨i.val, h⟩
    else (Term.numeral c).liftX d
  | .succ t => .succ (substXConstTerm c t)
  | .add a b => .add (substXConstTerm c a) (substXConstTerm c b)
  | .mul a b => .mul (substXConstTerm c a) (substXConstTerm c b)

private theorem eval_substXConstTerm {d : Nat} (c : Nat) (t : Term (d + 1)) (env : Fin (d + 1) → Nat) :
    (substXConstTerm c t).eval env =
    t.eval (fun i => if h : i.val < d + 1 then env ⟨i.val, h⟩ else c) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [substXConstTerm]
    by_cases h : i.val < d + 1
    · simp only [h, ↓reduceDIte, Term.eval]
    · simp only [h, ↓reduceDIte, Term.eval_liftX, Term.eval_numeral, Term.eval]
  | succ t ih => simp [substXConstTerm, Term.eval, ih]
  | add a b iha ihb => simp [substXConstTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXConstTerm, Term.eval, iha, ihb]

private def substXConstFormAux (c : Nat) : Nat → {d : Nat} → Formula (d + 1) → Option (Formula d)
  | 0, _, _ => none
  | _ + 1, _, .eq a b => some (.eq (substXConstTerm c a) (substXConstTerm c b))
  | fuel + 1, _, .not f => (substXConstFormAux c fuel f).map .not
  | fuel + 1, _, .and a b =>
    match substXConstFormAux c fuel a, substXConstFormAux c fuel b with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | fuel + 1, _, .ex f => (substXConstFormAux c fuel f).map .ex

private def substXConstForm {d : Nat} (c : Nat) (f : Formula (d + 1)) : Option (Formula d) :=
  substXConstFormAux c 16 f

private theorem eval_substXConstFormAux (c : Nat) :
    ∀ (fuel : Nat) {d : Nat} (f : Formula (d + 1)) (f' : Formula d),
    substXConstFormAux c fuel f = some f' →
    ∀ (env : Fin (d + 1) → Nat),
    (f'.eval env ↔ f.eval (fun i => if h : i.val < d + 1 then env ⟨i.val, h⟩ else c))
  | 0, _, _, _, h, _ => by simp [substXConstFormAux] at h
  | _ + 1, _, .eq a b, f', h, env => by
    simp only [substXConstFormAux, Option.some.injEq] at h
    subst h
    simp only [Formula.eval, eval_substXConstTerm]
  | fuel + 1, _, .not f, f', h, env => by
    simp only [substXConstFormAux] at h
    cases hf : substXConstFormAux c fuel f with
    | none => rw [hf] at h; simp at h
    | some g =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [Formula.eval]
      exact not_congr (eval_substXConstFormAux c fuel f g hf env)
  | fuel + 1, _, .and a b, f', h, env => by
    simp only [substXConstFormAux] at h
    cases ha : substXConstFormAux c fuel a with
    | none => rw [ha] at h; simp at h
    | some a' =>
      rw [ha] at h
      cases hb : substXConstFormAux c fuel b with
      | none => rw [hb] at h; simp at h
      | some b' =>
        rw [hb] at h; simp only [Option.some.injEq] at h; subst h
        simp only [Formula.eval]
        exact and_congr (eval_substXConstFormAux c fuel a a' ha env)
                        (eval_substXConstFormAux c fuel b b' hb env)
  | fuel + 1, d, .ex f, f', h, env => by
    simp only [substXConstFormAux] at h
    cases hf : substXConstFormAux c fuel f with
    | none => rw [hf] at h; simp at h
    | some g =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [Formula.eval]
      refine exists_congr fun w => ?_
      have ih := eval_substXConstFormAux c fuel f g hf (extendEnv w env)
      have henv : (fun i : Fin (d + 3) => if h : i.val < d + 2 then extendEnv w env ⟨i.val, h⟩ else c) =
          extendEnv w (fun i : Fin (d + 2) => if h : i.val < d + 1 then env ⟨i.val, h⟩ else c) := by
        funext ⟨j, hj⟩
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [extendEnv]
          by_cases hlt : j' < d + 1
          · have h1 : j' + 1 < d + 2 := by omega
            simp only [h1, hlt, ↓reduceDIte]
          · have h1 : ¬ (j' + 1 < d + 2) := by omega
            simp only [h1, hlt, ↓reduceDIte]
      rw [henv] at ih
      exact ih

private theorem eval_substXConstForm {d : Nat} (c : Nat) (f : Formula (d + 1)) (f' : Formula d)
    (h : substXConstForm c f = some f') (env : Fin (d + 1) → Nat) :
    (f'.eval env ↔ f.eval (fun i => if h : i.val < d + 1 then env ⟨i.val, h⟩ else c)) :=
  eval_substXConstFormAux c 16 f f' h env

/-- Instantiate `y2` (`var 0`) to `cy2` and `x` (`var 2`) to `cx` in `Term 2`, yielding `Term 0` in `y1`. -/
private def substXY2Const (cx cy2 : Nat) : Term 2 → Term 0
  | .zero => .zero
  | .var ⟨0, _⟩ => Term.numeral cy2
  | .var ⟨1, _⟩ => .var 0
  | .var ⟨2, _⟩ => Term.numeral cx
  | .succ t => .succ (substXY2Const cx cy2 t)
  | .add a b => .add (substXY2Const cx cy2 a) (substXY2Const cx cy2 b)
  | .mul a b => .mul (substXY2Const cx cy2 a) (substXY2Const cx cy2 b)

private theorem eval_substXY2Const (cx cy2 : Nat) (t : Term 2) (y1 : Nat) :
    (substXY2Const cx cy2 t).eval (fun _ => y1) =
    t.eval (extendEnv cy2 (extendEnv y1 (fun _ => cx))) := by
  induction t with
  | zero => rfl
  | var i =>
    match i with
    | ⟨0, _⟩ => simp [substXY2Const, Term.eval_numeral, Term.eval, extendEnv]
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => simp [substXY2Const, Term.eval_numeral, Term.eval, extendEnv]
  | succ t ih => simp [substXY2Const, Term.eval, ih]
  | add a b iha ihb => simp [substXY2Const, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXY2Const, Term.eval, iha, ihb]

/-- Proves `∀ y1, ∃ y2, a(cx, y1, y2) ≠ b(cx, y1, y2)` by showing `y2 = 0` and `y2 = 1`
    cannot simultaneously satisfy `a = b` for any `y1 : Nat`. -/
private def forallExNeqHoldsAt (a b : Term 2) (cx : Nat) : Bool :=
  let eq0 := Formula.eq (substXY2Const cx 0 a) (substXY2Const cx 0 b)
  let eq1 := Formula.eq (substXY2Const cx 1 a) (substXY2Const cx 1 b)
  let eq2 := Formula.eq (substXY2Const cx 2 a) (substXY2Const cx 2 b)
  fastUnsat0 (.and eq0 eq1) || fastUnsat0 (.and eq0 eq2) || fastUnsat0 (.and eq1 eq2)

private theorem forallExNeqHoldsAt_sound (a b : Term 2) (cx : Nat)
    (h : forallExNeqHoldsAt a b cx = true) :
    Sat (.not (.ex (.not (.ex (.not (.eq a b)))))) cx := by
  intro ⟨y1, hno⟩
  have h0 : a.eval (extendEnv 0 (extendEnv y1 (fun _ => cx))) =
      b.eval (extendEnv 0 (extendEnv y1 (fun _ => cx))) :=
    Classical.byContradiction fun hne => hno ⟨0, hne⟩
  have h1 : a.eval (extendEnv 1 (extendEnv y1 (fun _ => cx))) =
      b.eval (extendEnv 1 (extendEnv y1 (fun _ => cx))) :=
    Classical.byContradiction fun hne => hno ⟨1, hne⟩
  have h2 : a.eval (extendEnv 2 (extendEnv y1 (fun _ => cx))) =
      b.eval (extendEnv 2 (extendEnv y1 (fun _ => cx))) :=
    Classical.byContradiction fun hne => hno ⟨2, hne⟩
  unfold forallExNeqHoldsAt at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h01 | h02) | h12
  · exact fastUnsat0_sound _ h01 y1 ⟨by simpa [Formula.eval, eval_substXY2Const] using h0,
                                     by simpa [Formula.eval, eval_substXY2Const] using h1⟩
  · exact fastUnsat0_sound _ h02 y1 ⟨by simpa [Formula.eval, eval_substXY2Const] using h0,
                                     by simpa [Formula.eval, eval_substXY2Const] using h2⟩
  · exact fastUnsat0_sound _ h12 y1 ⟨by simpa [Formula.eval, eval_substXY2Const] using h1,
                                     by simpa [Formula.eval, eval_substXY2Const] using h2⟩

def verdictForallExNeqWitness : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.not (.eq a b))))) =>
    if forallExNeqHoldsAt a b 0 then .witness 0
    else if forallExNeqHoldsAt a b 1 then .witness 1
    else if forallExNeqHoldsAt a b 2 then .witness 2
    else .unknown
  | _ => .unknown

theorem verdictForallExNeqWitness_sound (φ : Formula 0) :
    (verdictForallExNeqWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.not (.eq a b))))) =>
    simp only [verdictForallExNeqWitness]
    split
    · rename_i h0; exact forallExNeqHoldsAt_sound a b 0 h0
    · split
      · rename_i _ h1; exact forallExNeqHoldsAt_sound a b 1 h1
      · split
        · rename_i _ _ h2; exact forallExNeqHoldsAt_sound a b 2 h2
        · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _))))) | .not (.ex (.not (.ex (.not (.ex _))))) =>
    trivial

def forallExNeqWitnessDecider : Decider :=
  ⟨verdictForallExNeqWitness, verdictForallExNeqWitness_sound⟩

/-- Modular-obstruction witness finder for `¬(∃y1 ∃y2. a = b)` at `x ∈ 0..8`,
    plus overshoot witness for `∃y1. ¬(∃y2. a = b)`. -/
private def findModWitness2 (a b : Term 2) : Nat → Option Nat
  | 0 => if checkEqModUnsat (substXConstTerm 0 a) (substXConstTerm 0 b) then some 0 else none
  | n + 1 =>
    match findModWitness2 a b n with
    | some c => some c
    | none =>
      if checkEqModUnsat (substXConstTerm (n + 1) a) (substXConstTerm (n + 1) b) then
        some (n + 1)
      else none

private theorem modWitness2_at_sound (a b : Term 2) (c : Nat)
    (h : checkEqModUnsat (substXConstTerm c a) (substXConstTerm c b) = true) :
    Sat (.not (.ex (.ex (.eq a b)))) c := by
  intro ⟨y1, y2, heq⟩
  have hne := checkEqModUnsat_sound (substXConstTerm c a) (substXConstTerm c b) h
    (extendEnv y2 (fun _ => y1))
  rw [eval_substXConstTerm, eval_substXConstTerm] at hne
  have henv : (fun i : Fin 3 => if h : i.val < 2 then extendEnv y2 (fun _ => y1) ⟨i.val, h⟩ else c) =
      extendEnv y2 (extendEnv y1 (fun _ => c)) :=
    fin3_eq _ _ rfl rfl rfl
  rw [henv] at hne
  exact hne heq

private theorem findModWitness2_sound (a b : Term 2) (k c : Nat)
    (h : findModWitness2 a b k = some c) :
    Sat (.not (.ex (.ex (.eq a b)))) c := by
  induction k with
  | zero =>
    simp only [findModWitness2] at h
    by_cases hok : checkEqModUnsat (substXConstTerm 0 a) (substXConstTerm 0 b) = true
    · simp only [hok, ite_true, Option.some.injEq] at h
      subst h
      exact modWitness2_at_sound a b 0 hok
    · simp only [hok] at h; simp at h
  | succ n ih =>
    simp only [findModWitness2] at h
    cases hp : findModWitness2 a b n with
    | some c0 =>
      rw [hp] at h; simp only [Option.some.injEq] at h; subst h
      exact ih hp
    | none =>
      rw [hp] at h
      by_cases hok : checkEqModUnsat (substXConstTerm (n + 1) a) (substXConstTerm (n + 1) b) = true
      · simp only [hok, ite_true, Option.some.injEq] at h
        subst h
        exact modWitness2_at_sound a b (n + 1) hok
      · simp only [hok] at h; simp at h

def verdictNotExExModAndOvershoot : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    match findModWitness2 a b 8 with
    | some c => .witness c
    | none => .unknown
  | .ex (.not (.ex (.eq a b))) =>
    if (termIndepY1Y2 b && a.geTerm (.var ⟨1, by omega⟩)) ||
       (termIndepY1Y2 a && b.geTerm (.var ⟨1, by omega⟩)) then
      .witness 0
    else .unknown
  | _ => .unknown

theorem verdictNotExExModAndOvershoot_sound (φ : Formula 0) :
    (verdictNotExExModAndOvershoot φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictNotExExModAndOvershoot]
    cases h : findModWitness2 a b 8 with
    | none => trivial
    | some c => exact findModWitness2_sound a b 8 c h
  | .ex (.not (.ex (.eq a b))) =>
    simp only [verdictNotExExModAndOvershoot]
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hind, hge⟩ | ⟨hind, hge⟩
      · let c := b.eval (extendEnv 0 (extendEnv 0 (fun _ => 0)))
        refine ⟨c + 1, fun ⟨y2, hy2⟩ => ?_⟩
        dsimp only [Formula.eval] at hy2
        have h1 := Term.eval_geTerm a (.var ⟨1, by omega⟩) hge (extendEnv y2 (extendEnv (c + 1) (fun _ => 0)))
        have h2 := eval_indep_of_termIndepY1Y2 b hind 0 (c + 1) y2 0 0
        simp only [Term.eval, extendEnv] at h1
        omega
      · let c := a.eval (extendEnv 0 (extendEnv 0 (fun _ => 0)))
        refine ⟨c + 1, fun ⟨y2, hy2⟩ => ?_⟩
        dsimp only [Formula.eval] at hy2
        have h1 := Term.eval_geTerm b (.var ⟨1, by omega⟩) hge (extendEnv y2 (extendEnv (c + 1) (fun _ => 0)))
        have h2 := eval_indep_of_termIndepY1Y2 a hind 0 (c + 1) y2 0 0
        simp only [Term.eval, extendEnv] at h1
        omega
    · trivial
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExExModAndOvershootDecider : Decider :=
  ⟨verdictNotExExModAndOvershoot, verdictNotExExModAndOvershoot_sound⟩

/-- Small-`x` (`c ∈ {0, 1}`) witness finder for `¬(∃y1. (f1 ∧ f2))` and `¬(∃y1 ∃y2. (f1 ∧ f2))`
    by substituting `x = c` and refuting the inner conjunction via `fastUnsat0` / `tryCancelSubstPair`. -/
private def checkNotExAndAt (c : Nat) (f1 f2 : Formula 1) : Bool :=
  match substXConstForm c f1, substXConstForm c f2 with
  | some g1, some g2 => fastUnsat0 (.and g1 g2)
  | _, _ => false

private theorem checkNotExAndAt_sound (c : Nat) (f1 f2 : Formula 1)
    (h : checkNotExAndAt c f1 f2 = true) :
    Sat (.not (.ex (.and f1 f2))) c := by
  intro ⟨y1, h1, h2⟩
  unfold checkNotExAndAt at h
  cases hg1 : substXConstForm c f1 with
  | none => rw [hg1] at h; simp at h
  | some g1 =>
    rw [hg1] at h
    cases hg2 : substXConstForm c f2 with
    | none => rw [hg2] at h; simp at h
    | some g2 =>
      rw [hg2] at h
      have henv : (fun i : Fin 2 => if h : i.val < 1 then (fun _ : Fin 1 => y1) ⟨i.val, h⟩ else c) =
          extendEnv y1 (fun _ => c) :=
        fin2_eq _ _ rfl rfl
      have hs1 : g1.eval (fun _ => y1) := by
        rw [eval_substXConstForm c f1 g1 hg1, henv]; exact h1
      have hs2 : g2.eval (fun _ => y1) := by
        rw [eval_substXConstForm c f2 g2 hg2, henv]; exact h2
      exact fastUnsat0_sound _ h y1 ⟨hs1, hs2⟩

private def checkNotExExAndAt (c : Nat) (f1 f2 : Formula 2) : Bool :=
  match substXConstForm c f1, substXConstForm c f2 with
  | some g1, some g2 => tryCancelSubstPair g1 g2 || tryCancelSubstPair g2 g1
  | _, _ => false

private theorem checkNotExExAndAt_sound (c : Nat) (f1 f2 : Formula 2)
    (h : checkNotExExAndAt c f1 f2 = true) :
    Sat (.not (.ex (.ex (.and f1 f2)))) c := by
  intro ⟨y1, y2, h1, h2⟩
  unfold checkNotExExAndAt at h
  cases hg1 : substXConstForm c f1 with
  | none => rw [hg1] at h; simp at h
  | some g1 =>
    rw [hg1] at h
    cases hg2 : substXConstForm c f2 with
    | none => rw [hg2] at h; simp at h
    | some g2 =>
      rw [hg2] at h
      have henv : (fun i : Fin 3 => if h : i.val < 2 then extendEnv y2 (fun _ => y1) ⟨i.val, h⟩ else c) =
          extendEnv y2 (extendEnv y1 (fun _ => c)) :=
        fin3_eq _ _ rfl rfl rfl
      have hs1 : g1.eval (extendEnv y2 (fun _ => y1)) := by
        rw [eval_substXConstForm c f1 g1 hg1, henv]; exact h1
      have hs2 : g2.eval (extendEnv y2 (fun _ => y1)) := by
        rw [eval_substXConstForm c f2 g2 hg2, henv]; exact h2
      simp only [Bool.or_eq_true] at h
      rcases h with hl | hr
      · exact tryCancelSubstPair_sound _ _ hl y1 y2 hs1 hs2
      · exact tryCancelSubstPair_sound _ _ hr y1 y2 hs2 hs1

def verdictNotExAndWitness : Formula 0 → Verdict
  | .not (.ex (.and f1 f2)) =>
    if checkNotExAndAt 0 f1 f2 then .witness 0
    else if checkNotExAndAt 1 f1 f2 then .witness 1
    else .unknown
  | .not (.ex (.ex (.and f1 f2))) =>
    if checkNotExExAndAt 0 f1 f2 then .witness 0
    else if checkNotExExAndAt 1 f1 f2 then .witness 1
    else .unknown
  | _ => .unknown

theorem verdictNotExAndWitness_sound (φ : Formula 0) :
    (verdictNotExAndWitness φ).Holds φ := by
  match φ with
  | .not (.ex (.and f1 f2)) =>
    simp only [verdictNotExAndWitness]
    split
    · rename_i h0; exact checkNotExAndAt_sound 0 f1 f2 h0
    · split
      · rename_i _ h1; exact checkNotExAndAt_sound 1 f1 f2 h1
      · trivial
  | .not (.ex (.ex (.and f1 f2))) =>
    simp only [verdictNotExAndWitness]
    split
    · rename_i h0; exact checkNotExExAndAt_sound 0 f1 f2 h0
    · split
      · rename_i _ h1; exact checkNotExExAndAt_sound 1 f1 f2 h1
      · trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExAndWitnessDecider : Decider :=
  ⟨verdictNotExAndWitness, verdictNotExAndWitness_sound⟩

/-! ## 7. `bivDivRefuteDecider`: `v ∣ 1`, `v ∣ 2`, and `(v + 1) ∣ 1` divisibility refutation -/

/-- Evaluate `BivPoly` at `y = -1` (producing a `Poly` in `x`). -/
private def bivEvalAtNegOne : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.sub p (bivEvalAtNegOne ps)

private theorem bivEvalAtNegOne_eq (bp : BivPoly) (x : Int) :
    Poly.eval (bivEvalAtNegOne bp) x = BivPoly.eval bp x (-1) := by
  induction bp with
  | nil => simp [bivEvalAtNegOne, Poly.eval, BivPoly.eval]
  | cons p ps ih =>
    simp only [bivEvalAtNegOne, Poly.eval_sub, BivPoly.eval, ih]
    omega

/-- Key divisibility lemma: `(y + 1) ∣ (BivPoly.eval bp x y - BivPoly.eval bp x (-1))`. -/
private theorem succ_dvd_bivEval_sub_negOne (bp : BivPoly) (x y : Int) :
    (y + 1) ∣ (BivPoly.eval bp x y - BivPoly.eval bp x (-1)) := by
  induction bp with
  | nil => simp [BivPoly.eval]
  | cons p ps ih =>
    simp only [BivPoly.eval]
    obtain ⟨k, hk⟩ := ih
    refine ⟨BivPoly.eval ps x (-1) + y * k, ?_⟩
    have h1 : BivPoly.eval ps x y = BivPoly.eval ps x (-1) + (y + 1) * k := by omega
    rw [h1]
    have hmul : y * (BivPoly.eval ps x (-1) + (y + 1) * k) =
        y * BivPoly.eval ps x (-1) + y * ((y + 1) * k) := Int.mul_add ..
    have hmul2 : (y + 1) * (BivPoly.eval ps x (-1) + y * k) =
        (y + 1) * BivPoly.eval ps x (-1) + (y + 1) * (y * k) := Int.mul_add ..
    have hmul3 : (y + 1) * BivPoly.eval ps x (-1) =
        y * BivPoly.eval ps x (-1) + 1 * BivPoly.eval ps x (-1) := Int.add_mul ..
    have hassoc : y * ((y + 1) * k) = (y + 1) * (y * k) := by
      rw [← Int.mul_assoc, Int.mul_comm y (y + 1), Int.mul_assoc]
    omega

/-- If `BivPoly.eval (a - b) x y = 0` and `(a - b)(x, 0) = ±1`, then `y = 1`. -/
private theorem y_eq_one_of_const_one (a b : Term 1) (x y : Nat)
    (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)))
    (h1 : (match BivPoly.sub a.toBivPoly b.toBivPoly with
          | p0 :: _ => polyIsConst p0 1 || polyIsConst p0 (-1)
          | [] => false) = true) : y = 1 := by
  have hsub : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) x y = 0 := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
  cases hd : BivPoly.sub a.toBivPoly b.toBivPoly with
  | nil => rw [hd] at h1; simp at h1
  | cons p0 rest =>
    rw [hd] at h1 hsub
    simp only [BivPoly.eval] at hsub
    simp only [Bool.or_eq_true] at h1
    rcases h1 with hp | hp
    · rw [eval_eq_const_of_polyIsConst p0 1 hp x] at hsub
      have hdvd : (y : Int) ∣ 1 := ⟨-BivPoly.eval rest x y, by rw [Int.mul_neg]; omega⟩
      have hle := Int.le_of_dvd (by omega) hdvd
      cases y with
      | zero => simp at hsub
      | succ y' => omega
    · rw [eval_eq_const_of_polyIsConst p0 (-1) hp x] at hsub
      have hdvd : (y : Int) ∣ 1 := ⟨BivPoly.eval rest x y, by omega⟩
      have hle := Int.le_of_dvd (by omega) hdvd
      cases y with
      | zero => simp at hsub
      | succ y' => omega

/-- If `BivPoly.eval (a - b) x y = 0` and `(a - b)(x, 0) = ±2`, then `y = 1 ∨ y = 2`. -/
private theorem y_eq_one_or_two_of_const_two (a b : Term 1) (x y : Nat)
    (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)))
    (h2 : (match BivPoly.sub a.toBivPoly b.toBivPoly with
          | p0 :: _ => polyIsConst p0 2 || polyIsConst p0 (-2)
          | [] => false) = true) : y = 1 ∨ y = 2 := by
  have hsub : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) x y = 0 := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
  cases hd : BivPoly.sub a.toBivPoly b.toBivPoly with
  | nil => rw [hd] at h2; simp at h2
  | cons p0 rest =>
    rw [hd] at h2 hsub
    simp only [BivPoly.eval] at hsub
    simp only [Bool.or_eq_true] at h2
    rcases h2 with hp | hp
    · rw [eval_eq_const_of_polyIsConst p0 2 hp x] at hsub
      have hdvd : (y : Int) ∣ 2 := ⟨-BivPoly.eval rest x y, by rw [Int.mul_neg]; omega⟩
      have hle := Int.le_of_dvd (by omega) hdvd
      cases y with
      | zero => simp at hsub
      | succ y' => omega
    · rw [eval_eq_const_of_polyIsConst p0 (-2) hp x] at hsub
      have hdvd : (y : Int) ∣ 2 := ⟨BivPoly.eval rest x y, by omega⟩
      have hle := Int.le_of_dvd (by omega) hdvd
      cases y with
      | zero => simp at hsub
      | succ y' => omega

/-- If `BivPoly.eval (a - b) x y = 0` and `(a - b)(x, -1) = ±1`, then `y = 0`. -/
private theorem y_eq_zero_of_negOne_const_one (a b : Term 1) (x y : Nat)
    (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x)))
    (h1 : let p := bivEvalAtNegOne (BivPoly.sub a.toBivPoly b.toBivPoly)
          polyIsConst p 1 || polyIsConst p (-1)) : y = 0 := by
  have hsub : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) x y = 0 := by
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly]; omega
  have hdvd := succ_dvd_bivEval_sub_negOne (BivPoly.sub a.toBivPoly b.toBivPoly) x y
  rw [hsub, ← bivEvalAtNegOne_eq] at hdvd
  simp only [Bool.or_eq_true] at h1
  rcases h1 with hp | hp
  · rw [eval_eq_const_of_polyIsConst _ 1 hp x] at hdvd
    have hdvd1 : ((y : Int) + 1) ∣ 1 := by
      obtain ⟨k, hk⟩ := hdvd; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    have hle := Int.le_of_dvd (by omega) hdvd1
    omega
  · rw [eval_eq_const_of_polyIsConst _ (-1) hp x] at hdvd
    have hdvd1 : ((y : Int) + 1) ∣ 1 := by
      obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by omega⟩
    have hle := Int.le_of_dvd (by omega) hdvd1
    omega

private def checkDivY1 (a b : Term 1) : Bool :=
  let d := BivPoly.sub a.toBivPoly b.toBivPoly
  let eqAt (c : Nat) : Formula 0 :=
    .eq (substBoundAtTerm 0 (Nat.zero_le 0) (Term.numeral c) a)
        (substBoundAtTerm 0 (Nat.zero_le 0) (Term.numeral c) b)
  let p0Is1 := match d with | p0 :: _ => polyIsConst p0 1 || polyIsConst p0 (-1) | [] => false
  let p0Is2 := match d with | p0 :: _ => polyIsConst p0 2 || polyIsConst p0 (-2) | [] => false
  let pm1 := bivEvalAtNegOne d
  let pm1Is1 := polyIsConst pm1 1 || polyIsConst pm1 (-1)
  (p0Is1 && fastUnsat0 (eqAt 1)) ||
  (p0Is2 && fastUnsat0 (eqAt 1) && fastUnsat0 (eqAt 2)) ||
  (pm1Is1 && fastUnsat0 (eqAt 0))

private theorem checkDivY1_sound (a b : Term 1) (h : checkDivY1 a b = true) (x y : Nat)
    (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x))) : False := by
  have evalAt : ∀ c : Nat, y = c →
      Sat (.eq (substBoundAtTerm 0 (Nat.zero_le 0) (Term.numeral c) a)
               (substBoundAtTerm 0 (Nat.zero_le 0) (Term.numeral c) b)) x := by
    intro c hyc
    show (substBoundAtTerm 0 (Nat.zero_le 0) (Term.numeral c) a).eval (fun _ => x) =
         (substBoundAtTerm 0 (Nat.zero_le 0) (Term.numeral c) b).eval (fun _ => x)
    rw [eval_substBoundAtTerm, eval_substBoundAtTerm]
    have hins : insertEnvAt (d := 0) 0 (Nat.zero_le 0) ((Term.numeral c).eval (fun _ => x)) (fun _ => x) =
        extendEnv y (fun _ => x) :=
      fin2_eq _ _ (by simp [insertEnvAt, extendEnv, Term.eval_numeral, hyc]) rfl
    rw [hins]; exact heq
  unfold checkDivY1 at h
  dsimp only at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h1, hu1⟩ | ⟨⟨h2, hu1⟩, hu2⟩) | ⟨hm1, hu0⟩
  · exact fastUnsat0_sound _ hu1 x (evalAt 1 (y_eq_one_of_const_one a b x y heq h1))
  · rcases y_eq_one_or_two_of_const_two a b x y heq h2 with hy1 | hy2
    · exact fastUnsat0_sound _ hu1 x (evalAt 1 hy1)
    · exact fastUnsat0_sound _ hu2 x (evalAt 2 hy2)
  · exact fastUnsat0_sound _ hu0 x (evalAt 0 (y_eq_zero_of_negOne_const_one a b x y heq (by simp only [Bool.or_eq_true]; exact hm1)))

def verdictBivDivRefute : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if checkDivY1 a b || checkDivY1 (swapXY a) (swapXY b) then .unsat else .unknown
  | _ => .unknown

theorem verdictBivDivRefute_sound (φ : Formula 0) :
    (verdictBivDivRefute φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictBivDivRefute]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨y, heq⟩
      rcases h with h1 | h2
      · exact checkDivY1_sound a b h1 x y heq
      · have heq' : (swapXY a).eval (extendEnv x (fun _ => y)) =
            (swapXY b).eval (extendEnv x (fun _ => y)) := by
          rw [eval_swapXY, eval_swapXY]; exact heq
        exact checkDivY1_sound (swapXY a) (swapXY b) h2 y x heq'
    · trivial
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) => trivial

def bivDivRefuteDecider : Decider :=
  ⟨verdictBivDivRefute, verdictBivDivRefute_sound⟩

/-! ## 8. `topAndRefuteDecider`: Top-level `f1 ∧ f2` refuter via forced `x = 0/1` or `x ≥ 1` -/

private def isZeroForcedEq1 (a b : Term 1) : Bool :=
  (a == .zero && (b == .add (.var 0) (.var 1) || b == .add (.var 1) (.var 0) ||
                  b == .mul (.var 1) (.succ (.var 0)) || b == .mul (.succ (.var 0)) (.var 1))) ||
  (b == .zero && (a == .add (.var 0) (.var 1) || a == .add (.var 1) (.var 0) ||
                  a == .mul (.var 1) (.succ (.var 0)) || a == .mul (.succ (.var 0)) (.var 1)))

private theorem isZeroForcedEq1_sound (a b : Term 1) (h : isZeroForcedEq1 a b = true)
    (x y : Nat) (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x))) :
    x = 0 := by
  unfold isZeroForcedEq1 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, ((rfl | rfl) | rfl) | rfl⟩ | ⟨rfl, ((rfl | rfl) | rfl) | rfl⟩
  · simp only [Term.eval, extendEnv] at heq; omega
  · simp only [Term.eval, extendEnv] at heq; omega
  · simp only [Term.eval, extendEnv] at heq; rcases Nat.mul_eq_zero.mp heq.symm with h0 | h0 <;> omega
  · simp only [Term.eval, extendEnv] at heq; rcases Nat.mul_eq_zero.mp heq.symm with h0 | h0 <;> omega
  · simp only [Term.eval, extendEnv] at heq; omega
  · simp only [Term.eval, extendEnv] at heq; omega
  · simp only [Term.eval, extendEnv] at heq; rcases Nat.mul_eq_zero.mp heq with h0 | h0 <;> omega
  · simp only [Term.eval, extendEnv] at heq; rcases Nat.mul_eq_zero.mp heq with h0 | h0 <;> omega

private def forcedExEqXConst (a b : Term 1) : Option Nat :=
  let d := BivPoly.sub (swapXY a).toBivPoly (swapXY b).toBivPoly
  let p0Is1 := match d with | p0 :: _ => polyIsConst p0 1 || polyIsConst p0 (-1) | [] => false
  let pm1 := bivEvalAtNegOne d
  let pm1Is1 := polyIsConst pm1 1 || polyIsConst pm1 (-1)
  if p0Is1 then some 1
  else if pm1Is1 then some 0
  else if isZeroForcedEq1 a b then some 0
  else match extractCancelY1 (swapXY a) (swapXY b) with
    | some .zero => some 0
    | some (.succ .zero) => some 1
    | _ => none

private theorem forcedExEqXConst_sound (a b : Term 1) (c : Nat)
    (h : forcedExEqXConst a b = some c) (x y : Nat)
    (heq : a.eval (extendEnv y (fun _ => x)) = b.eval (extendEnv y (fun _ => x))) : x = c := by
  have heq' : (swapXY a).eval (extendEnv x (fun _ => y)) =
      (swapXY b).eval (extendEnv x (fun _ => y)) := by
    rw [eval_swapXY, eval_swapXY]; exact heq
  unfold forcedExEqXConst at h
  dsimp only at h
  by_cases hp1 : (match (swapXY a).toBivPoly.sub (swapXY b).toBivPoly with
      | p0 :: _ => polyIsConst p0 1 || polyIsConst p0 (-1)
      | [] => false) = true
  · simp only [hp1, ite_true, Option.some.injEq] at h; subst h
    exact y_eq_one_of_const_one (swapXY a) (swapXY b) y x heq' hp1
  · simp only [hp1, Bool.false_eq_true, ite_false] at h
    by_cases hpm1 : (polyIsConst (bivEvalAtNegOne ((swapXY a).toBivPoly.sub (swapXY b).toBivPoly)) 1 ||
        polyIsConst (bivEvalAtNegOne ((swapXY a).toBivPoly.sub (swapXY b).toBivPoly)) (-1)) = true
    · simp only [hpm1, ite_true, Option.some.injEq] at h; subst h
      exact y_eq_zero_of_negOne_const_one (swapXY a) (swapXY b) y x heq' hpm1
    · simp only [hpm1, Bool.false_eq_true, ite_false] at h
      by_cases hzf : isZeroForcedEq1 a b = true
      · simp only [hzf, ite_true, Option.some.injEq] at h; subst h
        exact isZeroForcedEq1_sound a b hzf x y heq
      · simp only [hzf, Bool.false_eq_true, ite_false] at h
        cases hex : extractCancelY1 (swapXY a) (swapXY b) with
        | none => rw [hex] at h; simp at h
        | some r =>
          rw [hex] at h
          have hx := extractCancelY1_sound (swapXY a) (swapXY b) r hex y x heq'
          cases r with
          | zero => simp only [Option.some.injEq] at h; subst h; exact hx
          | succ r' =>
            cases r' with
            | zero => simp only [Option.some.injEq] at h; subst h; exact hx
            | var _ | succ _ | add _ _ | mul _ _ => simp at h
          | var _ | add _ _ | mul _ _ => simp at h

/-- If `∀ x, Sat f x → x = c`, return `some c` (covers common `x = 0` and `x = 1` atoms). -/
private def forcedXConst : Formula 0 → Option Nat
  | .eq .zero (.var _) | .eq (.var _) .zero => some 0
  | .eq (.succ .zero) (.var _) | .eq (.var _) (.succ .zero) => some 1
  | .not (.ex (.eq (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩))))
  | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) (.var ⟨1, _⟩))) => some 0
  | .ex (.eq a b) => forcedExEqXConst a b
  | _ => none

private theorem forcedXConst_sound (f : Formula 0) (c : Nat)
    (h : forcedXConst f = some c) (x : Nat) (hsat : Sat f x) : x = c := by
  match f with
  | .eq .zero (.var _) =>
    simp only [forcedXConst, Option.some.injEq] at h; subst h
    simp only [Sat, Formula.eval, Term.eval] at hsat; omega
  | .eq (.var _) .zero =>
    simp only [forcedXConst, Option.some.injEq] at h; subst h
    simp only [Sat, Formula.eval, Term.eval] at hsat; omega
  | .eq (.succ .zero) (.var _) =>
    simp only [forcedXConst, Option.some.injEq] at h; subst h
    simp only [Sat, Formula.eval, Term.eval] at hsat; omega
  | .eq (.var _) (.succ .zero) =>
    simp only [forcedXConst, Option.some.injEq] at h; subst h
    simp only [Sat, Formula.eval, Term.eval] at hsat; omega
  | .not (.ex (.eq (.var ⟨1, _⟩) (.succ (.var ⟨0, _⟩)))) =>
    simp only [forcedXConst, Option.some.injEq] at h; subst h
    cases x with
    | zero => rfl
    | succ x' => exact absurd ⟨x', rfl⟩ hsat
  | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) (.var ⟨1, _⟩))) =>
    simp only [forcedXConst, Option.some.injEq] at h; subst h
    cases x with
    | zero => rfl
    | succ x' => exact absurd ⟨x', rfl⟩ hsat
  | .ex (.eq a b) =>
    obtain ⟨y, heq⟩ := hsat
    exact forcedExEqXConst_sound a b c h x y heq
  | .eq .zero (.succ _) | .eq .zero (.add _ _) | .eq .zero (.mul _ _) | .eq .zero .zero
  | .eq (.var _) (.succ (.var _)) | .eq (.var _) (.succ (.succ _)) | .eq (.var _) (.succ (.add _ _))
  | .eq (.var _) (.succ (.mul _ _)) | .eq (.var _) (.var _) | .eq (.var _) (.add _ _) | .eq (.var _) (.mul _ _)
  | .eq (.succ .zero) .zero | .eq (.succ .zero) (.succ _) | .eq (.succ .zero) (.add _ _) | .eq (.succ .zero) (.mul _ _)
  | .eq (.succ (.var _)) _ | .eq (.succ (.succ _)) _ | .eq (.succ (.add _ _)) _ | .eq (.succ (.mul _ _)) _
  | .eq (.add _ _) _ | .eq (.mul _ _) _
  | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _)
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.eq .zero _)) | .not (.ex (.eq (.add _ _) _)) | .not (.ex (.eq (.mul _ _) _))
  | .not (.ex (.eq (.var ⟨0, _⟩) _))
  | .not (.ex (.eq (.var ⟨1, _⟩) .zero)) | .not (.ex (.eq (.var ⟨1, _⟩) (.var _)))
  | .not (.ex (.eq (.var ⟨1, _⟩) (.add _ _))) | .not (.ex (.eq (.var ⟨1, _⟩) (.mul _ _)))
  | .not (.ex (.eq (.var ⟨1, _⟩) (.succ .zero))) | .not (.ex (.eq (.var ⟨1, _⟩) (.succ (.var ⟨1, _⟩))))
  | .not (.ex (.eq (.var ⟨1, _⟩) (.succ (.succ _)))) | .not (.ex (.eq (.var ⟨1, _⟩) (.succ (.add _ _))))
  | .not (.ex (.eq (.var ⟨1, _⟩) (.succ (.mul _ _))))
  | .not (.ex (.eq (.succ .zero) _)) | .not (.ex (.eq (.succ (.var ⟨1, _⟩)) _))
  | .not (.ex (.eq (.succ (.succ _)) _)) | .not (.ex (.eq (.succ (.add _ _)) _))
  | .not (.ex (.eq (.succ (.mul _ _)) _))
  | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) .zero)) | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) (.var ⟨0, _⟩)))
  | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) (.succ _))) | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) (.add _ _)))
  | .not (.ex (.eq (.succ (.var ⟨0, _⟩)) (.mul _ _))) =>
    simp [forcedXConst] at h

/-- Prove `¬ Sat f c` at concrete constant `c : Nat`. -/
private def refuteAtConstX (f : Formula 0) (c : Nat) : Bool :=
  match f with
  | .eq a b => a.eval (fun _ => c) != b.eval (fun _ => c)
  | .not (.eq a b) => a.eval (fun _ => c) == b.eval (fun _ => c)
  | .ex (.eq a b) => fastUnsat0 (.eq (substXConstTerm c a) (substXConstTerm c b))
  | .not (.ex (.eq a b)) => hasSmallSol1 a b c
  | _ => false

private theorem refuteAtConstX_sound (f : Formula 0) (c : Nat)
    (h : refuteAtConstX f c = true) : ¬ Sat f c := by
  match f with
  | .eq a b =>
    simp only [refuteAtConstX, bne_iff_ne] at h; exact h
  | .not (.eq a b) =>
    simp only [refuteAtConstX, beq_iff_eq] at h; exact fun hne => hne h
  | .ex (.eq a b) =>
    simp only [refuteAtConstX] at h
    intro ⟨y, heq⟩
    have hsat : Sat (.eq (substXConstTerm c a) (substXConstTerm c b)) y := by
      show (substXConstTerm c a).eval (fun _ => y) = (substXConstTerm c b).eval (fun _ => y)
      rw [eval_substXConstTerm, eval_substXConstTerm]
      have henv : (fun i : Fin 2 => if h : i.val < 1 then (fun _ : Fin 1 => y) ⟨i.val, h⟩ else c) =
          extendEnv y (fun _ => c) :=
        fin2_eq _ _ rfl rfl
      rw [henv]; exact heq
    exact fastUnsat0_sound _ h y hsat
  | .not (.ex (.eq a b)) =>
    simp only [refuteAtConstX] at h
    intro hno
    exact hno (hasSmallSol1_sound a b c h)
  | .and _ _ | .not (.not _) | .not (.and _ _)
  | .ex (.not _) | .ex (.and _ _) | .ex (.ex _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _)) =>
    simp [refuteAtConstX] at h

/-- True if `Sat f x → x ≥ 1` (covers `¬(0 = x)`, `¬(0 = x + x)`, `¬(0 = x * x)`, `∃y1. x = S(y1)`). -/
private def forcesXPos : Formula 0 → Bool
  | .not (.eq a b) => a.eval (fun _ => 0) == b.eval (fun _ => 0)
  | .ex (.eq (.var 1) (.succ (.var 0)))
  | .ex (.eq (.succ (.var 0)) (.var 1)) => true
  | _ => false

private theorem forcesXPos_sound (f : Formula 0) (h : forcesXPos f = true) (x : Nat)
    (hsat : Sat f x) : 0 < x := by
  match f with
  | .not (.eq a b) =>
    simp only [forcesXPos, beq_iff_eq] at h
    cases x with
    | zero => exact absurd h hsat
    | succ _ => omega
  | .ex (.eq (.var 1) (.succ (.var 0))) =>
    obtain ⟨y, hy⟩ := hsat; simp only [Formula.eval, Term.eval, extendEnv] at hy; omega
  | .ex (.eq (.succ (.var 0)) (.var 1)) =>
    obtain ⟨y, hy⟩ := hsat; simp only [Formula.eval, Term.eval, extendEnv] at hy; omega
  | .eq _ _ | .and _ _ | .not (.not _) | .not (.and _ _) | .not (.ex _)
  | .ex (.not _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.eq .zero _) | .ex (.eq (.add _ _) _) | .ex (.eq (.mul _ _) _)
  | .ex (.eq (.var ⟨0, _⟩) _)
  | .ex (.eq (.var ⟨1, _⟩) .zero) | .ex (.eq (.var ⟨1, _⟩) (.var _))
  | .ex (.eq (.var ⟨1, _⟩) (.add _ _)) | .ex (.eq (.var ⟨1, _⟩) (.mul _ _))
  | .ex (.eq (.var ⟨1, _⟩) (.succ .zero)) | .ex (.eq (.var ⟨1, _⟩) (.succ (.var ⟨1, _⟩)))
  | .ex (.eq (.var ⟨1, _⟩) (.succ (.succ _))) | .ex (.eq (.var ⟨1, _⟩) (.succ (.add _ _)))
  | .ex (.eq (.var ⟨1, _⟩) (.succ (.mul _ _)))
  | .ex (.eq (.succ .zero) _) | .ex (.eq (.succ (.var ⟨1, _⟩)) _)
  | .ex (.eq (.succ (.succ _)) _) | .ex (.eq (.succ (.add _ _)) _)
  | .ex (.eq (.succ (.mul _ _)) _)
  | .ex (.eq (.succ (.var ⟨0, _⟩)) .zero) | .ex (.eq (.succ (.var ⟨0, _⟩)) (.var ⟨0, _⟩))
  | .ex (.eq (.succ (.var ⟨0, _⟩)) (.succ _)) | .ex (.eq (.succ (.var ⟨0, _⟩)) (.add _ _))
  | .ex (.eq (.succ (.var ⟨0, _⟩)) (.mul _ _)) =>
    simp [forcesXPos] at h

private def tryTopAndPair (f1 f2 : Formula 0) : Bool :=
  (match forcedXConst f1 with
   | some c => refuteAtConstX f2 c
   | none => false) ||
  (forcesXPos f1 &&
   match f2 with
   | .ex (.eq a b) => fastUnsat0 (.ex (.eq (substXWithTerm0 termSuccX a) (substXWithTerm0 termSuccX b)))
   | _ => false)

private theorem tryTopAndPair_sound (f1 f2 : Formula 0) (h : tryTopAndPair f1 f2 = true)
    (x : Nat) (h1 : Sat f1 x) (h2 : Sat f2 x) : False := by
  unfold tryTopAndPair at h
  simp only [Bool.or_eq_true] at h
  rcases h with ha | hb
  · cases hc : forcedXConst f1 with
    | none => rw [hc] at ha; simp at ha
    | some c =>
      rw [hc] at ha
      have hxc := forcedXConst_sound f1 c hc x h1
      rw [hxc] at h2
      exact refuteAtConstX_sound f2 c ha h2
  · simp only [Bool.and_eq_true] at hb
    have hpos := forcesXPos_sound f1 hb.1 x h1
    cases x with
    | zero => omega
    | succ x' =>
      cases f2 with
      | ex inner =>
        cases inner with
        | eq a b =>
          obtain ⟨y, hy⟩ := h2
          have hsat : Sat (.ex (.eq (substXWithTerm0 termSuccX a) (substXWithTerm0 termSuccX b))) x' := by
            refine ⟨y, ?_⟩
            let env0 : Fin 2 → Nat := extendEnv y (fun _ => x')
            show (substXWithTerm0 termSuccX a).eval env0 = (substXWithTerm0 termSuccX b).eval env0
            rw [eval_substXWithTerm0, eval_substXWithTerm0]
            have henv : (fun i : Fin 2 => if i.val = 1 then termSuccX.eval (fun _ => env0 ⟨1, by omega⟩) else env0 i) =
                extendEnv y (fun _ => x' + 1) :=
              fin2_eq _ _ rfl rfl
            rw [henv]; exact hy
          exact fastUnsat0_sound _ hb.2 x' hsat
        | not _ | and _ _ | ex _ => simp at hb
      | eq _ _ | not _ | and _ _ => simp at hb

def verdictTopAndRefute : Formula 0 → Verdict
  | .and f1 f2 =>
    if tryTopAndPair f1 f2 || tryTopAndPair f2 f1 then .unsat else .unknown
  | _ => .unknown

theorem verdictTopAndRefute_sound (φ : Formula 0) :
    (verdictTopAndRefute φ).Holds φ := by
  match φ with
  | .and f1 f2 =>
    simp only [verdictTopAndRefute]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      intro x ⟨h1, h2⟩
      rcases h with hl | hr
      · exact tryTopAndPair_sound f1 f2 hl x h1 h2
      · exact tryTopAndPair_sound f2 f1 hr x h2 h1
    · trivial
  | .eq _ _ | .not _ | .ex _ => trivial

def topAndRefuteDecider : Decider :=
  ⟨verdictTopAndRefute, verdictTopAndRefute_sound⟩

/-! ## V5 Standard Pipeline -/

/-- V5 standard pipeline: extends V4 with the size-13 deciders above. -/
def standardDecidersV5 (exBound k : Nat) : List Decider :=
  standardDecidersV4 exBound k ++
  [ exLinY1WitnessDecider k
  , notExParamExtDecider
  , conjCancelSubstDecider
  , forallExOvershootAndModDecider
  , higherLinearElimDecider
  , forallExNeqWitnessDecider
  , notExExModAndOvershootDecider
  , notExAndWitnessDecider
  , bivDivRefuteDecider
  , topAndRefuteDecider
  ]

end RayoFOA
