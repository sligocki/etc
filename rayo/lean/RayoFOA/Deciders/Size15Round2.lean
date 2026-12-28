import RayoFOA.Deciders.Size15New

/-!
# Size 15 Deciders — Round 2 (`RayoFOA.Deciders.Size15Round2`)

Modular continuation of `Size15New.lean` (Rounds 11–20), reusing `Size15New`
polynomial/simplifier helpers while compiling independently in a few seconds.
100% kernel-verified (`decide +kernel`, 0 `sorry`, 0 `WellFounded.fix`).
-/

namespace RayoFOA

namespace Size15Round2

open Size15New

/-! ## Round 11: Exact Remainder-Theorem Divisor Enumeration & Vieta Quadratic Roots -/

/-- Check if a `Poly` is identically a constant `c`. -/
private def polyAsConst : Poly → Option Int
  | [] => some 0
  | c :: cs => if Poly.trim cs == [] then some c else none

private theorem polyAsConst_sound (p : Poly) (c : Int) (h : polyAsConst p = some c) (x : Int) :
    Poly.eval p x = c := by
  cases p with
  | nil => cases h; rfl
  | cons a as =>
    simp only [polyAsConst] at h
    split at h
    · rename_i has; simp only [beq_iff_eq] at has; cases h
      have h0 : Poly.eval as x = 0 := by rw [← Poly.eval_trim, has]; rfl
      simp [Poly.eval, h0]
    · cases h

/-- Check if a `BivPoly` is identically a constant `c`. -/
private def bivAsConst : BivPoly → Option Int
  | [] => some 0
  | p :: ps => if bivIsZero ps then polyAsConst p else none

private theorem bivAsConst_sound (p : BivPoly) (c : Int) (h : bivAsConst p = some c) (x y : Int) :
    BivPoly.eval p x y = c := by
  cases p with
  | nil => cases h; rfl
  | cons a as =>
    simp only [bivAsConst] at h
    split at h
    · rename_i has
      have h0 := bivIsZero_sound as has x y
      have ha := polyAsConst_sound a c h x
      simp [BivPoly.eval, h0, ha]
    · cases h

/-- Evaluate `BivPoly` at `y = y0`, returning a `Poly` in `x`. -/
private def bivEvalY (y0 : Int) : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.add p (Poly.scale y0 (bivEvalY y0 ps))

private theorem eval_bivEvalY (y0 : Int) (p : BivPoly) (x : Int) :
    Poly.eval (bivEvalY y0 p) x = BivPoly.eval p x y0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [bivEvalY, Poly.eval_add, Poly.eval_scale, BivPoly.eval, ih]

/-- Evaluate `BivPoly` at `x = x0`, returning a `Poly` in `y`. -/
private def bivEvalX (x0 : Int) : BivPoly → Poly
  | [] => []
  | p :: ps => Poly.eval p x0 :: bivEvalX x0 ps

private theorem eval_bivEvalX (x0 : Int) (p : BivPoly) (y : Int) :
    Poly.eval (bivEvalX x0 p) y = BivPoly.eval p x0 y := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [bivEvalX, Poly.eval, BivPoly.eval, ih]

/-- Remainder Theorem in `y` for `BivPoly`: `(y1 - y2) ∣ (p(x, y1) - p(x, y2))`. -/
private theorem bivEval_sub_dvd_y (p : BivPoly) (x y1 y2 : Int) :
    (y1 - y2) ∣ (BivPoly.eval p x y1 - BivPoly.eval p x y2) := by
  induction p with
  | nil => simp [BivPoly.eval]
  | cons a as ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨BivPoly.eval as x y1 + y2 * k, ?_⟩
    simp only [BivPoly.eval]
    have hsub : BivPoly.eval as x y1 - BivPoly.eval as x y2 = (y1 - y2) * k := hk
    calc a.eval x + y1 * BivPoly.eval as x y1 - (a.eval x + y2 * BivPoly.eval as x y2)
        = (y1 - y2) * BivPoly.eval as x y1 + y2 * (BivPoly.eval as x y1 - BivPoly.eval as x y2) := by ring
      _ = (y1 - y2) * BivPoly.eval as x y1 + y2 * ((y1 - y2) * k) := by rw [hsub]
      _ = (y1 - y2) * (BivPoly.eval as x y1 + y2 * k) := by ring

/-- Remainder Theorem in `x` for `Poly`: `(x1 - x2) ∣ (p(x1) - p(x2))`. -/
private theorem polyEval_sub_dvd (p : Poly) (x1 x2 : Int) :
    (x1 - x2) ∣ (Poly.eval p x1 - Poly.eval p x2) := by
  induction p with
  | nil => simp [Poly.eval]
  | cons a as ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨Poly.eval as x1 + x2 * k, ?_⟩
    simp only [Poly.eval]
    calc a + x1 * Poly.eval as x1 - (a + x2 * Poly.eval as x2)
        = (x1 - x2) * Poly.eval as x1 + x2 * (Poly.eval as x1 - Poly.eval as x2) := by ring
      _ = (x1 - x2) * Poly.eval as x1 + x2 * ((x1 - x2) * k) := by rw [hk]
      _ = (x1 - x2) * (Poly.eval as x1 + x2 * k) := by ring

/-- Remainder Theorem in `x` for `BivPoly`: `(x1 - x2) ∣ (p(x1, y) - p(x2, y))`. -/
private theorem bivEval_sub_dvd_x (p : BivPoly) (x1 x2 y : Int) :
    (x1 - x2) ∣ (BivPoly.eval p x1 y - BivPoly.eval p x2 y) := by
  induction p with
  | nil => simp [BivPoly.eval]
  | cons a as ih =>
    obtain ⟨k1, hk1⟩ := polyEval_sub_dvd a x1 x2
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨k1 + y * k2, ?_⟩
    simp only [BivPoly.eval]
    calc Poly.eval a x1 + y * BivPoly.eval as x1 y - (Poly.eval a x2 + y * BivPoly.eval as x2 y)
        = (Poly.eval a x1 - Poly.eval a x2) + y * (BivPoly.eval as x1 y - BivPoly.eval as x2 y) := by ring
      _ = (x1 - x2) * k1 + y * ((x1 - x2) * k2) := by rw [hk1, hk2]
      _ = (x1 - x2) * (k1 + y * k2) := by ring

/-- Check if `P` holds for every `d` in `1..=n` with `d ∣ n` and `d ≥ s`. -/
private def allDivisorsGe (n s : Nat) (P : Nat → Bool) : Bool :=
  (List.range n).all fun k =>
    let d := k + 1
    if d < s || n % d != 0 then true else P (d - s)

private theorem allDivisorsGe_sound (n s : Nat) (P : Nat → Bool)
    (h : allDivisorsGe n s P = true) (v : Nat) (hn : 0 < n) (hdvd : (v + s) ∣ n) :
    P v = true := by
  have hvs_pos : 0 < v + s := by
    rcases hdvd with ⟨q, hq⟩
    by_contra h0; have : v + s = 0 := by omega
    rw [this] at hq; omega
  have hvs_le : v + s ≤ n := Nat.le_of_dvd hn hdvd
  unfold allDivisorsGe at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hmem := h (v + s - 1) (by omega)
  have hd : v + s - 1 + 1 = v + s := by omega
  rw [hd] at hmem
  have hmod : n % (v + s) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hcond : (v + s < s || n % (v + s) != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    exact ⟨by omega, hmod⟩
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hmem
  have hsub : v + s - s = v := by omega
  rw [hsub] at hmem
  exact hmem

private theorem nat_dvd_of_int_dvd_natAbs {a : Nat} {c : Int} (h : (a : Int) ∣ c) :
    a ∣ c.natAbs := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k.natAbs, ?_⟩
  have h1 : (c.natAbs : Nat) = ((a : Int) * k).natAbs := congrArg Int.natAbs hk
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  exact h1

/-- Exact Remainder-Theorem divisor enumeration refutation for `BivPoly` (`diff(x, y) = 0`). -/
private def bivDivUnsat (diff : BivPoly) : Bool :=
  (([0, 1, 2, 3] : List Nat).any fun s =>
    match polyAsConst (bivEvalY (-(s : Int)) diff) with
    | some c =>
      let n := c.natAbs
      n > 0 && n ≤ 64 && allDivisorsGe n s (fun y => polyNoNatRoot (bivEvalY (y : Int) diff))
    | none => false) ||
  (([0, 1, 2, 3] : List Nat).any fun s =>
    match polyAsConst (bivEvalX (-(s : Int)) diff) with
    | some c =>
      let n := c.natAbs
      n > 0 && n ≤ 64 && allDivisorsGe n s (fun x => polyNoNatRoot (bivEvalX (x : Int) diff))
    | none => false)

private theorem bivDivUnsat_sound (diff : BivPoly) (h : bivDivUnsat diff = true) (x y : Nat) :
    BivPoly.eval diff (x : Int) (y : Int) ≠ 0 := by
  intro hz
  unfold bivDivUnsat at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨s, _, hs⟩ | ⟨s, _, hs⟩
  · cases hc : polyAsConst (bivEvalY (-(s : Int)) diff) with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hpos, _⟩, hall⟩
      have hdvd : ((y : Int) - (-(s : Int))) ∣ (BivPoly.eval diff (x : Int) (y : Int) - BivPoly.eval diff (x : Int) (-(s : Int))) :=
        bivEval_sub_dvd_y diff (x : Int) (y : Int) (-(s : Int))
      have hev := polyAsConst_sound _ c hc (x : Int)
      rw [eval_bivEvalY] at hev
      rw [hz, hev] at hdvd
      have hdvd' : ((y + s : Nat) : Int) ∣ c := by
        have h1 : (y : Int) - -(s : Int) = ((y + s : Nat) : Int) := by omega
        rw [h1] at hdvd
        have h2 : (0 : Int) - c = -c := by omega
        rw [h2] at hdvd
        exact Int.dvd_neg.mp hdvd
      have hndvd : (y + s) ∣ c.natAbs := nat_dvd_of_int_dvd_natAbs hdvd'
      have hnr := allDivisorsGe_sound c.natAbs s _ hall y hpos hndvd
      have hne := polyNoNatRoot_sound _ hnr x
      rw [eval_bivEvalY] at hne
      exact hne hz
  · cases hc : polyAsConst (bivEvalX (-(s : Int)) diff) with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hpos, _⟩, hall⟩
      have hdvd : ((x : Int) - (-(s : Int))) ∣ (BivPoly.eval diff (x : Int) (y : Int) - BivPoly.eval diff (-(s : Int)) (y : Int)) :=
        bivEval_sub_dvd_x diff (x : Int) (-(s : Int)) (y : Int)
      have hev := polyAsConst_sound _ c hc (y : Int)
      rw [eval_bivEvalX] at hev
      rw [hz, hev] at hdvd
      have hdvd' : ((x + s : Nat) : Int) ∣ c := by
        have h1 : (x : Int) - -(s : Int) = ((x + s : Nat) : Int) := by omega
        rw [h1] at hdvd
        have h2 : (0 : Int) - c = -c := by omega
        rw [h2] at hdvd
        exact Int.dvd_neg.mp hdvd
      have hndvd : (x + s) ∣ c.natAbs := nat_dvd_of_int_dvd_natAbs hdvd'
      have hnr := allDivisorsGe_sound c.natAbs s _ hall x hpos hndvd
      have hne := polyNoNatRoot_sound _ hnr y
      rw [eval_bivEvalX] at hne
      exact hne hz

private def bivScale (c : Int) : BivPoly → BivPoly
  | [] => []
  | p :: ps => Poly.scale c p :: bivScale c ps

private theorem eval_bivScale (c : Int) (p : BivPoly) (x y : Int) :
    BivPoly.eval (bivScale c p) x y = c * BivPoly.eval p x y := by
  induction p with
  | nil => simp [bivScale, BivPoly.eval]
  | cons a as ih => simp only [bivScale, BivPoly.eval, Poly.eval_scale, ih]; ring

/-- Evaluate `TriPoly` at `y2 = y20`, returning a `BivPoly` in `(x, y1)`. -/
private def triEvalY2 (y20 : Int) : TriPoly → BivPoly
  | [] => []
  | p :: ps => BivPoly.add p (bivScale y20 (triEvalY2 y20 ps))

private theorem eval_triEvalY2 (y20 : Int) (p : TriPoly) (x y1 : Int) :
    BivPoly.eval (triEvalY2 y20 p) x y1 = triEval p x y1 y20 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [triEvalY2, BivPoly.eval_add, eval_bivScale, triEval, ih]

/-- Evaluate `TriPoly` at `y1 = y10`, returning a `BivPoly` in `(x, y2)`. -/
private def triEvalY1 (y10 : Int) : TriPoly → BivPoly
  | [] => []
  | p :: ps => bivEvalY y10 p :: triEvalY1 y10 ps

private theorem eval_triEvalY1 (y10 : Int) (p : TriPoly) (x y2 : Int) :
    BivPoly.eval (triEvalY1 y10 p) x y2 = triEval p x y10 y2 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [triEvalY1, BivPoly.eval, eval_bivEvalY, triEval, ih]

private theorem triEval_sub_dvd_y2 (p : TriPoly) (x y1 z1 z2 : Int) :
    (z1 - z2) ∣ (triEval p x y1 z1 - triEval p x y1 z2) := by
  induction p with
  | nil => simp [triEval]
  | cons a as ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨triEval as x y1 z1 + z2 * k, ?_⟩
    simp only [triEval]
    calc BivPoly.eval a x y1 + z1 * triEval as x y1 z1 - (BivPoly.eval a x y1 + z2 * triEval as x y1 z2)
        = (z1 - z2) * triEval as x y1 z1 + z2 * (triEval as x y1 z1 - triEval as x y1 z2) := by ring
      _ = (z1 - z2) * triEval as x y1 z1 + z2 * ((z1 - z2) * k) := by rw [hk]
      _ = (z1 - z2) * (triEval as x y1 z1 + z2 * k) := by ring

private theorem triEval_sub_dvd_y1 (p : TriPoly) (x z1 z2 y2 : Int) :
    (z1 - z2) ∣ (triEval p x z1 y2 - triEval p x z2 y2) := by
  induction p with
  | nil => simp [triEval]
  | cons a as ih =>
    obtain ⟨k1, hk1⟩ := bivEval_sub_dvd_y a x z1 z2
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨k1 + y2 * k2, ?_⟩
    simp only [triEval]
    calc BivPoly.eval a x z1 + y2 * triEval as x z1 y2 - (BivPoly.eval a x z2 + y2 * triEval as x z2 y2)
        = (BivPoly.eval a x z1 - BivPoly.eval a x z2) + y2 * (triEval as x z1 y2 - triEval as x z2 y2) := by ring
      _ = (z1 - z2) * k1 + y2 * ((z1 - z2) * k2) := by rw [hk1, hk2]
      _ = (z1 - z2) * (k1 + y2 * k2) := by ring

/-- Strong 2-var BivPoly UNSAT check combining `bivNoNatSol`, `bivDivUnsat`, and small moduli. -/
private def bivPolyModUnsat (diff : BivPoly) : Bool :=
  [2, 3, 4, 5, 7, 8, 9].any fun m =>
    (List.range m).all fun r1 =>
    (List.range m).all fun r2 =>
      (BivPoly.eval diff (r1 : Int) (r2 : Int)) % (m : Int) != 0

private theorem poly_eval_mod_congr (p : Poly) (m : Int) (x1 x2 : Int) (hx : x1 % m = x2 % m) :
    (Poly.eval p x1) % m = (Poly.eval p x2) % m := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [Poly.eval]
    rw [Int.add_emod, Int.mul_emod, hx, ih, ← Int.mul_emod, ← Int.add_emod]

private theorem biv_eval_mod_congr (p : BivPoly) (m : Int) (x1 x2 y1 y2 : Int)
    (hx : x1 % m = x2 % m) (hy : y1 % m = y2 % m) :
    (BivPoly.eval p x1 y1) % m = (BivPoly.eval p x2 y2) % m := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [BivPoly.eval]
    rw [Int.add_emod, Int.mul_emod, poly_eval_mod_congr a m x1 x2 hx, hy, ih,
      ← Int.mul_emod, ← Int.add_emod]

private theorem bivPolyModUnsat_sound (diff : BivPoly) (h : bivPolyModUnsat diff = true)
    (x y : Nat) : BivPoly.eval diff (x : Int) (y : Int) ≠ 0 := by
  unfold bivPolyModUnsat at h
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨m, hm_mem, hall⟩ := h
  have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
  have hne := hall (x % m) (Nat.mod_lt x hm) (y % m) (Nat.mod_lt y hm)
  intro hz
  have hcongr := biv_eval_mod_congr diff (m : Int) (x : Int) ((x % m : Nat) : Int)
    (y : Int) ((y % m : Nat) : Int)
    (by push_cast; exact Int.emod_emod (x : Int) (m : Int) |>.symm)
    (by push_cast; exact Int.emod_emod (y : Int) (m : Int) |>.symm)
  rw [hz, Int.zero_emod] at hcongr
  exact hne hcongr.symm

private def bivStrongUnsat (diff : BivPoly) : Bool :=
  bivNoNatSol diff || bivDivUnsat diff || bivPolyModUnsat diff

private theorem bivStrongUnsat_sound (diff : BivPoly) (h : bivStrongUnsat diff = true) (x y : Nat) :
    BivPoly.eval diff (x : Int) (y : Int) ≠ 0 := by
  unfold bivStrongUnsat at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · exact bivNoNatSol_sound diff h1 x y
  · exact bivDivUnsat_sound diff h2 x y
  · exact bivPolyModUnsat_sound diff h3 x y

/-- Exact Remainder-Theorem divisor enumeration refutation for `TriPoly` (`diff(x, y1, y2) = 0`). -/
private def triDivUnsat (diff : TriPoly) : Bool :=
  (([0, 1, 2, 3] : List Nat).any fun s =>
    match bivAsConst (triEvalY2 (-(s : Int)) diff) with
    | some c =>
      let n := c.natAbs
      n > 0 && n ≤ 64 && allDivisorsGe n s (fun y2 => bivStrongUnsat (triEvalY2 (y2 : Int) diff))
    | none => false) ||
  (([0, 1, 2, 3] : List Nat).any fun s =>
    match bivAsConst (triEvalY1 (-(s : Int)) diff) with
    | some c =>
      let n := c.natAbs
      n > 0 && n ≤ 64 && allDivisorsGe n s (fun y1 => bivStrongUnsat (triEvalY1 (y1 : Int) diff))
    | none => false) ||
  (([0, 1, 2, 3] : List Nat).any fun s =>
    match bivAsConst (triEvalX (-(s : Int)) diff) with
    | some c =>
      let n := c.natAbs
      n > 0 && n ≤ 64 && allDivisorsGe n s (fun x => bivStrongUnsat (triEvalX (x : Int) diff))
    | none => false)

private theorem triDivUnsat_sound (diff : TriPoly) (h : triDivUnsat diff = true) (x y1 y2 : Nat) :
    triEval diff (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
  intro hz
  unfold triDivUnsat at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (⟨s, _, hs⟩ | ⟨s, _, hs⟩) | ⟨s, _, hs⟩
  · cases hc : bivAsConst (triEvalY2 (-(s : Int)) diff) with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hpos, _⟩, hall⟩
      have hdvd := triEval_sub_dvd_y2 diff (x : Int) (y1 : Int) (y2 : Int) (-(s : Int))
      have hev := bivAsConst_sound _ c hc (x : Int) (y1 : Int)
      rw [eval_triEvalY2] at hev; rw [hz, hev] at hdvd
      have hdvd' : ((y2 + s : Nat) : Int) ∣ c := by
        have h1 : (y2 : Int) - -(s : Int) = ((y2 + s : Nat) : Int) := by omega
        rw [h1] at hdvd; exact Int.dvd_neg.mp (by simpa using hdvd)
      have hnr := allDivisorsGe_sound c.natAbs s _ hall y2 hpos (nat_dvd_of_int_dvd_natAbs hdvd')
      have hne := bivStrongUnsat_sound _ hnr x y1
      rw [eval_triEvalY2] at hne; exact hne hz
  · cases hc : bivAsConst (triEvalY1 (-(s : Int)) diff) with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hpos, _⟩, hall⟩
      have hdvd := triEval_sub_dvd_y1 diff (x : Int) (y1 : Int) (-(s : Int)) (y2 : Int)
      have hev := bivAsConst_sound _ c hc (x : Int) (y2 : Int)
      rw [eval_triEvalY1] at hev; rw [hz, hev] at hdvd
      have hdvd' : ((y1 + s : Nat) : Int) ∣ c := by
        have h1 : (y1 : Int) - -(s : Int) = ((y1 + s : Nat) : Int) := by omega
        rw [h1] at hdvd; exact Int.dvd_neg.mp (by simpa using hdvd)
      have hnr := allDivisorsGe_sound c.natAbs s _ hall y1 hpos (nat_dvd_of_int_dvd_natAbs hdvd')
      have hne := bivStrongUnsat_sound _ hnr x y2
      rw [eval_triEvalY1] at hne; exact hne hz
  · cases hc : bivAsConst (triEvalX (-(s : Int)) diff) with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hpos, _⟩, hall⟩
      have hdvd := triEval_sub_dvd_x diff (x : Int) (-(s : Int)) (y1 : Int) (y2 : Int)
      have hev := bivAsConst_sound _ c hc (y1 : Int) (y2 : Int)
      rw [eval_triEvalX] at hev; rw [hz, hev] at hdvd
      have hdvd' : ((x + s : Nat) : Int) ∣ c := by
        have h1 : (x : Int) - -(s : Int) = ((x + s : Nat) : Int) := by omega
        rw [h1] at hdvd; exact Int.dvd_neg.mp (by simpa using hdvd)
      have hnr := allDivisorsGe_sound c.natAbs s _ hall x hpos (nat_dvd_of_int_dvd_natAbs hdvd')
      have hne := bivStrongUnsat_sound _ hnr y1 y2
      rw [eval_triEvalX] at hne; exact hne hz

/-- Vieta quadratic factor root in `y2` for `TriPoly`:
    if `diff = c0 + c1*y2 + s*y2^2` (`s = ±1`) vanishes at `y2 = -k` (`k ∈ [1, 2, 3]`),
    then the other root is `R = k - s*c1`. If `R ≥ 0` everywhere, `∃ y2, diff = 0`! -/
private def triVietaRootExists (diff : TriPoly) : Bool :=
  match diff with
  | c0 :: c1 :: c2 :: rest =>
    if !rest.all bivIsZero then false
    else
      match bivAsConst c2 with
      | some s =>
        if s != 1 && s != -1 then false
        else
          ([1, 2, 3] : List Int).any fun k =>
            let val := BivPoly.add c0 (BivPoly.add (bivScale (-k) c1) [[s * k * k]])
            let r := if s == 1 then BivPoly.add [[k]] (BivPoly.neg c1)
                     else BivPoly.add [[k]] c1
            bivIsZero val && r.all Poly.allNonNeg
      | none => false
  | _ => false

private theorem triVietaRootExists_sound (diff : TriPoly) (h : triVietaRootExists diff = true)
    (x y1 : Nat) : ∃ y2 : Nat, triEval diff (x : Int) (y1 : Int) (y2 : Int) = 0 := by
  match diff with
  | [] | [_] | [_, _] => simp [triVietaRootExists] at h
  | c0 :: c1 :: c2 :: rest =>
    simp only [triVietaRootExists] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ z : Int, triEval rest (x : Int) (y1 : Int) z = 0 :=
        fun z => triIsZero_sound rest hrest (x : Int) (y1 : Int) z
      cases hc2 : bivAsConst c2 with
      | none => rw [hc2] at h; cases h
      | some s =>
        rw [hc2] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hs_ne
          have hs1 : s = 1 ∨ s = -1 := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Classical.not_not] at hs_ne
            by_cases h1 : s = 1
            · exact Or.inl h1
            · exact Or.inr (hs_ne h1)
          simp only [List.any_eq_true, Bool.and_eq_true] at h
          obtain ⟨k, _, hval, hrnn⟩ := h
          have hc2ev := bivAsConst_sound c2 s hc2 (x : Int) (y1 : Int)
          have hval0 := bivIsZero_sound _ hval (x : Int) (y1 : Int)
          simp only [BivPoly.eval_add, eval_bivScale, BivPoly.eval, Poly.eval] at hval0
          set r := if s == 1 then BivPoly.add [[k]] (BivPoly.neg c1) else BivPoly.add [[k]] c1
          have hr_ge : 0 ≤ BivPoly.eval r (x : Int) (y1 : Int) := biv_eval_nonneg_of_all r hrnn x y1
          refine ⟨(BivPoly.eval r (x : Int) (y1 : Int)).toNat, ?_⟩
          have htoNat : ((BivPoly.eval r (x : Int) (y1 : Int)).toNat : Int) =
              BivPoly.eval r (x : Int) (y1 : Int) := Int.toNat_of_nonneg hr_ge
          simp only [triEval, hrest0, mul_zero, add_zero, hc2ev, htoNat]
          rcases hs1 with rfl | rfl
          · have hr_eq : BivPoly.eval r (x : Int) (y1 : Int) = k - BivPoly.eval c1 (x : Int) (y1 : Int) := by
              simp [r, BivPoly.eval_add, BivPoly.eval_neg, BivPoly.eval, Poly.eval]; omega
            rw [hr_eq]
            have hc0_eq : BivPoly.eval c0 (x : Int) (y1 : Int) = k * BivPoly.eval c1 (x : Int) (y1 : Int) - k * k := by
              linarith
            rw [hc0_eq]; ring
          · have hr_eq : BivPoly.eval r (x : Int) (y1 : Int) = k + BivPoly.eval c1 (x : Int) (y1 : Int) := by
              simp [r, BivPoly.eval_add, BivPoly.eval, Poly.eval]
            rw [hr_eq]
            have hc0_eq : BivPoly.eval c0 (x : Int) (y1 : Int) = k * BivPoly.eval c1 (x : Int) (y1 : Int) + k * k := by
              linarith
            rw [hc0_eq]; ring

/-- Round 11 decider:
    - `∃EQ`: `bivDivUnsat` (exact Remainder-Theorem divisor enumeration)
    - `∃∃EQ`: `triDivUnsat` (exact Remainder-Theorem divisor enumeration + `bivStrongUnsat`)
    - `¬∃EQ`: `bivDivUnsat` → `.witness 0`
    - `¬∃∃EQ`: `triDivUnsat` → `.witness 0`, plus fixed-`x` (`0..16`) `bivStrongUnsat` → `.witness x`
    - `∃¬∃EQ`: `triVietaRootExists` (Vieta quadratic factor root) → `.unsat` -/
private def verdictRound11 : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if bivDivUnsat (BivPoly.sub a.toBivPoly b.toBivPoly) then .unsat else .unknown
  | .ex (.ex (.eq a b)) =>
    if triDivUnsat (triSub (termToTriPoly a) (termToTriPoly b)) then .unsat else .unknown
  | .not (.ex (.eq a b)) =>
    if bivDivUnsat (BivPoly.sub a.toBivPoly b.toBivPoly) then .witness 0 else .unknown
  | .not (.ex (.ex (.eq a b))) =>
    if triDivUnsat (triSub (termToTriPoly a) (termToTriPoly b)) then .witness 0
    else
      match findNatOpt 17 (fun x =>
        bivStrongUnsat (BivPoly.sub (termToBivPolyAt (fun _ => x) a)
                                    (termToBivPolyAt (fun _ => x) b))) with
      | some x => .witness x
      | none => .unknown
  | .ex (.not (.ex (.eq a b))) =>
    if triVietaRootExists (triSub (termToTriPoly a) (termToTriPoly b)) then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictRound11_sound (φ : Formula 0) : (verdictRound11 φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | eq a b =>
      simp only [verdictRound11]
      split
      · rename_i h; intro x ⟨y, hy⟩
        have hne := bivDivUnsat_sound _ h x y
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hne
        exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
      · trivial
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictRound11]
        split
        · rename_i h; intro x ⟨y1, y2, hy⟩
          have hne := triDivUnsat_sound _ h x y1 y2
          rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hne
          exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
        · trivial
      | _ => trivial
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictRound11]
          split
          · rename_i hv; intro x ⟨y1, hno⟩
            obtain ⟨y2, hy2⟩ := triVietaRootExists_sound _ hv x y1
            rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
            exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
          · trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictRound11]
        split
        · rename_i h; intro ⟨y, hy⟩
          have hne := bivDivUnsat_sound _ h 0 y
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hne
          exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
        · trivial
      | ex h =>
        cases h with
        | eq a b =>
          simp only [verdictRound11]
          split
          · rename_i hd; intro ⟨y1, y2, hy⟩
            have hne := triDivUnsat_sound _ hd 0 y1 y2
            rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hne
            exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
          · cases hf : findNatOpt 17 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              intro ⟨y1, y2, hy⟩
              have hne := bivStrongUnsat_sound _ hx y1 y2
              rw [BivPoly.eval_sub, eval_termToBivPolyAt, eval_termToBivPolyAt] at hne
              exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## Round 12: General Degree-2/4/6 Discriminant Sandwich & Non-Square Obstruction -/

/-- `Poly.eval (polyShift u0 p) u = Poly.eval p (u + u0)`. -/
private def polyShiftOne : Poly → Poly
  | [] => []
  | c :: cs =>
    let s := polyShiftOne cs
    Poly.add [c] (Poly.add s (0 :: s))

private theorem eval_polyShiftOne (p : Poly) (u : Int) :
    Poly.eval (polyShiftOne p) u = Poly.eval p (u + 1) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyShiftOne, Poly.eval_add, Poly.eval, ih]; ring

private def polyShift : Nat → Poly → Poly
  | 0, p => p
  | n + 1, p => polyShift n (polyShiftOne p)

private theorem eval_polyShift (n : Nat) (p : Poly) (u : Int) :
    Poly.eval (polyShift n p) u = Poly.eval p (u + (n : Int)) := by
  induction n generalizing p u with
  | zero => simp [polyShift]
  | succ n ih =>
    simp only [polyShift, ih, eval_polyShiftOne]
    have h1 : u + (n : Int) + 1 = u + ((n + 1 : Nat) : Int) := by push_cast; ring
    rw [h1]

private def polyPosConst : Poly → Bool
  | [] => false
  | c :: cs => c > 0 && Poly.allNonNeg cs

private theorem polyPosConst_sound (p : Poly) (h : polyPosConst p = true) (u : Nat) :
    0 < Poly.eval p (u : Int) := by
  cases p with
  | nil => cases h
  | cons c cs =>
    simp only [polyPosConst, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcs := poly_eval_nonneg_of_allNonNeg cs h.2 u
    have hm : 0 ≤ (u : Int) * Poly.eval cs (u : Int) := Int.mul_nonneg (Int.natCast_nonneg u) hcs
    simp only [Poly.eval]; omega

private def polyPosFrom (u0 : Nat) (p : Poly) : Bool :=
  polyPosConst (polyShift u0 p)

private theorem polyPosFrom_sound (u0 : Nat) (p : Poly) (h : polyPosFrom u0 p = true)
    (u : Nat) (hu : u0 ≤ u) : 0 < Poly.eval p (u : Int) := by
  have hp := polyPosConst_sound _ h (u - u0)
  rw [eval_polyShift] at hp
  have he : ((u - u0 : Nat) : Int) + (u0 : Int) = (u : Int) := by omega
  rw [he] at hp; exact hp

private def polyNonNegFrom (u0 : Nat) (p : Poly) : Bool :=
  Poly.allNonNeg (polyShift u0 p)

private theorem polyNonNegFrom_sound (u0 : Nat) (p : Poly) (h : polyNonNegFrom u0 p = true)
    (u : Nat) (hu : u0 ≤ u) : 0 ≤ Poly.eval p (u : Int) := by
  have hp := poly_eval_nonneg_of_allNonNeg _ h (u - u0)
  rw [eval_polyShift] at hp
  have he : ((u - u0 : Nat) : Int) + (u0 : Int) = (u : Int) := by omega
  rw [he] at hp; exact hp

private def isSqMod (m : Nat) (r : Int) : Bool :=
  (List.range m).any fun z => ((z * z : Nat) : Int) % (m : Int) == r % (m : Int)

private theorem isSqMod_of_sq (m : Nat) (hm : 0 < m) (z : Int) :
    isSqMod m (z * z) = true := by
  unfold isSqMod
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨(z % (m : Int)).toNat, ?_, ?_⟩
  · have h1 := Int.emod_nonneg z (by omega : (m : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos z (by omega : (0 : Int) < (m : Int))
    omega
  · have h1 := Int.emod_nonneg z (by omega : (m : Int) ≠ 0)
    have hto : (((z % (m : Int)).toNat : Nat) : Int) = z % (m : Int) := Int.toNat_of_nonneg h1
    push_cast
    rw [hto, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private def polyDeltaNonSqMod (delta : Poly) : Bool :=
  ([3, 4, 5, 7, 8, 9, 11, 13, 16] : List Nat).any fun m =>
    (List.range m).all fun r => !isSqMod m (Poly.eval delta (r : Int))

private theorem polyDeltaNonSqMod_sound (delta : Poly) (h : polyDeltaNonSqMod delta = true)
    (u : Nat) (z : Int) : z * z ≠ Poly.eval delta (u : Int) := by
  unfold polyDeltaNonSqMod at h
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨m, hm_mem, hall⟩ := h
  have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
  have hns := hall (u % m) (Nat.mod_lt u hm)
  intro hsq
  have hcongr := poly_eval_mod_congr delta (m : Int) (u : Int) ((u % m : Nat) : Int)
    (by push_cast; exact (Int.emod_emod (u : Int) (m : Int)).symm)
  have hsq1 := isSqMod_of_sq m hm z
  rw [hsq] at hsq1
  unfold isSqMod at hsq1 hns
  rw [hcongr] at hsq1
  rw [hsq1] at hns; cases hns

/-- Approximate polynomial square root for even-degree `delta` (deg 2, 4, or 6) with square LC. -/
private def approxPolySqrt (delta : Poly) : Option Poly :=
  match Poly.trim delta with
  | [_, d1, d2] =>
    if d2 ≤ 0 then none
    else
      let r : Int := (Nat.sqrt d2.natAbs : Int)
      if r * r == d2 then some [d1 / (2 * r), r] else none
  | [_, _, d2, d3, d4] =>
    if d4 ≤ 0 then none
    else
      let r : Int := (Nat.sqrt d4.natAbs : Int)
      if r * r == d4 then
        let p1 := d3 / (2 * r)
        let p0 := (d2 - p1 * p1) / (2 * r)
        some [p0, p1, r]
      else none
  | [_, _, _, d3, d4, d5, d6] =>
    if d6 ≤ 0 then none
    else
      let r : Int := (Nat.sqrt d6.natAbs : Int)
      if r * r == d6 then
        let p2 := d5 / (2 * r)
        let p1 := (d4 - p2 * p2) / (2 * r)
        let p0 := (d3 - 2 * p1 * p2) / (2 * r)
        some [p0, p1, p2, r]
      else none
  | _ => none

private def polySameParity (p b : Poly) : Bool :=
  (Poly.eval p 0 - Poly.eval b 0) % 2 == 0 &&
  (Poly.eval p 1 - Poly.eval b 1) % 2 == 0

private theorem polySameParity_sound (p b : Poly) (h : polySameParity p b = true) (u : Nat) :
    (Poly.eval p (u : Int) - Poly.eval b (u : Int)) % 2 = 0 := by
  unfold polySameParity at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hdiff : Poly.eval p (u : Int) - Poly.eval b (u : Int) = Poly.eval (Poly.sub p b) (u : Int) := by
    rw [Poly.eval_sub]
  rw [hdiff]
  have hcongr := poly_eval_mod_congr (Poly.sub p b) 2 (u : Int) ((u % 2 : Nat) : Int)
    (by push_cast; exact (Int.emod_emod (u : Int) 2).symm)
  rw [hcongr, Poly.eval_sub]
  have hlt : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases hlt with h0 | h1
  · rw [h0]; exact h.1
  · rw [h1]; exact h.2

private theorem not_sq_eq_prime_mul_sq (p k : Nat) (hp : Nat.Prime p) (hdvd : p ∣ k) (hndvd : ¬ (p * p ∣ k))
    (z q : Nat) (hq : 0 < q) : z * z ≠ k * (q * q) := by
  induction z using Nat.strong_induction_on generalizing q with
  | ind z ih =>
    intro heq
    have hz2 : p ∣ z * z := by
      obtain ⟨m, rfl⟩ := hdvd
      exact ⟨m * (q * q), by rw [heq]; ring⟩
    have hz : p ∣ z := (hp.dvd_mul.mp hz2).elim id id
    obtain ⟨z', rfl⟩ := hz
    obtain ⟨m, hm⟩ := hdvd
    have hpm : ¬ (p ∣ m) := by
      intro ⟨r, hr⟩; apply hndvd; exact ⟨r, by rw [hm, hr]; ring⟩
    have h1 : p * (z' * z') = m * (q * q) := by
      have h0 : p * (p * (z' * z')) = p * (m * (q * q)) := by
        calc p * (p * (z' * z')) = (p * z') * (p * z') := by ring
          _ = k * (q * q) := heq
          _ = (p * m) * (q * q) := by rw [hm]
          _ = p * (m * (q * q)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h0
    have hq2 : p ∣ q * q := by
      have hmq2 : p ∣ m * (q * q) := ⟨z' * z', h1.symm⟩
      exact (hp.dvd_mul.mp hmq2).resolve_left hpm
    have hq' : p ∣ q := (hp.dvd_mul.mp hq2).elim id id
    obtain ⟨q', rfl⟩ := hq'
    have hq'pos : 0 < q' := by
      rcases Nat.eq_zero_or_pos q' with rfl | hpos
      · simp at hq
      · exact hpos
    have hz'lt : z' < p * z' := by
      have hz'pos : 0 < z' := by
        rcases Nat.eq_zero_or_pos z' with rfl | hpos
        · simp only [mul_zero] at h1
          have hmpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos'
            · simp only [mul_zero] at hm; rw [hm] at hndvd; exact absurd (dvd_zero _) hndvd
            · exact hpos'
          have hpos2 : 0 < m * (p * q' * (p * q')) := Nat.mul_pos hmpos (Nat.mul_pos hq hq)
          rw [← h1] at hpos2; exact absurd hpos2 (Nat.lt_irrefl 0)
        · exact hpos
      have hp1 : 1 < p := hp.one_lt
      nlinarith
    have h2 : z' * z' = k * (q' * q') := by
      have h0 : p * (z' * z') = p * (k * (q' * q')) := by
        calc p * (z' * z') = m * ((p * q') * (p * q')) := h1
          _ = p * ((p * m) * (q' * q')) := by ring
          _ = p * (k * (q' * q')) := by rw [hm]
      exact Nat.eq_of_mul_eq_mul_left hp.pos h0
    exact ih z' hz'lt q' hq'pos h2

private def sqFreeList : List (Nat × Nat) :=
  [(2, 2), (3, 3), (5, 5), (2, 6), (7, 7), (2, 10), (11, 11), (13, 13), (2, 14), (3, 15)]

private def polyDivByInt (k : Int) : Poly → Option Poly
  | [] => some []
  | c :: cs =>
    if c % k == 0 then (polyDivByInt k cs).map ((c / k) :: ·) else none

private def checkDeltaSqFreeAt (delta : Poly) (u0 : Nat) : Bool :=
  sqFreeList.any fun (_, k) =>
    match polyDivByInt (k : Int) delta with
    | none => false
    | some d' =>
      match approxPolySqrt d' with
      | none => false
      | some q =>
        Poly.trim (Poly.sub delta (Poly.scale (k : Int) (Poly.mul q q))) == [] &&
        polyPosFrom u0 q

private theorem checkDeltaSqFreeAt_sound (delta : Poly) (u0 : Nat)
    (h : checkDeltaSqFreeAt delta u0 = true) (u : Nat) (hu : u0 ≤ u) (z : Int) :
    z * z ≠ Poly.eval delta (u : Int) := by
  unfold checkDeltaSqFreeAt at h
  simp only [List.any_eq_true] at h
  obtain ⟨⟨p, k⟩, hmem, hk⟩ := h
  cases hd : polyDivByInt (k : Int) delta with
  | none => rw [hd] at hk; cases hk
  | some d' =>
    rw [hd] at hk; dsimp only at hk
    cases hsq : approxPolySqrt d' with
    | none => rw [hsq] at hk; cases hk
    | some q =>
      rw [hsq] at hk; dsimp only at hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      have hdiff0 : Poly.eval (Poly.sub delta (Poly.scale (k : Int) (Poly.mul q q))) (u : Int) = 0 := by
        rw [← Poly.eval_trim, hk.1]; rfl
      rw [Poly.eval_sub, Poly.eval_scale, Poly.eval_mul] at hdiff0
      have hdeq : Poly.eval delta (u : Int) = (k : Int) * (Poly.eval q (u : Int) * Poly.eval q (u : Int)) := by
        omega
      have hqpos := polyPosFrom_sound u0 q hk.2 u hu
      have hpk : Nat.Prime p ∧ p ∣ k ∧ ¬ (p * p ∣ k) := by
        simp only [sqFreeList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      intro hzeq
      rw [hdeq] at hzeq
      have hnat : z.natAbs * z.natAbs = k * ((Poly.eval q (u : Int)).toNat * (Poly.eval q (u : Int)).toNat) := by
        have h2 : ((Poly.eval q (u : Int)).toNat : Int) = Poly.eval q (u : Int) :=
          Int.toNat_of_nonneg (by omega)
        have h3 : ((z.natAbs * z.natAbs : Nat) : Int) =
            ((k * ((Poly.eval q (u : Int)).toNat * (Poly.eval q (u : Int)).toNat) : Nat) : Int) := by
          push_cast; rw [abs_mul_abs_self, h2]; exact hzeq
        exact Int.ofNat.inj h3
      exact not_sq_eq_prime_mul_sq p k hpk.1 hpk.2.1 hpk.2.2 z.natAbs (Poly.eval q (u : Int)).toNat (by omega) hnat

/-- Check if `z^2 = delta(u)` with `z ≡ B(u) (mod 2)` has NO solution for any `u ≥ u0`. -/
private def checkDeltaSandwichAt (delta B : Poly) (u0 : Nat) : Bool :=
  polyPosFrom u0 (Poly.neg delta) ||
  checkDeltaSqFreeAt delta u0 ||
  match approxPolySqrt delta with
  | none => false
  | some baseP =>
    ([-2, -1, 0, 1, 2] : List Int).any fun adj =>
      let p := Poly.add baseP [adj]
      let p2 := Poly.mul p p
      let lo := Poly.sub delta p2
      if !(polyNonNegFrom u0 p && polyPosFrom u0 lo) then false
      else
        let p1 := Poly.add p [1]
        let hi1 := Poly.sub (Poly.mul p1 p1) delta
        if polyPosFrom u0 hi1 then true
        else if polySameParity p B then
          let p2' := Poly.add p [2]
          let hi2 := Poly.sub (Poly.mul p2' p2') delta
          polyPosFrom u0 hi2
        else false

private theorem checkDeltaSandwichAt_sound (delta B : Poly) (u0 : Nat)
    (h : checkDeltaSandwichAt delta B u0 = true) (u : Nat) (hu : u0 ≤ u)
    (z : Int) (hpar : (z - Poly.eval B (u : Int)) % 2 = 0) :
    z * z ≠ Poly.eval delta (u : Int) := by
  intro hsq
  unfold checkDeltaSandwichAt at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | hsw
  · rcases (Bool.or_eq_true _ _).mp h1 with hneg | hsf
    · have hp := polyPosFrom_sound u0 (Poly.neg delta) hneg u hu
      rw [Poly.eval_neg] at hp
      have hnn : 0 ≤ z * z := mul_self_nonneg z
      omega
    · exact checkDeltaSqFreeAt_sound delta u0 hsf u hu z hsq
  · cases hbase : approxPolySqrt delta with
    | none => rw [hbase] at hsw; cases hsw
    | some baseP =>
      rw [hbase] at hsw; dsimp only at hsw
      simp only [List.any_eq_true] at hsw
      obtain ⟨adj, _, hadj⟩ := hsw
      set p := Poly.add baseP [adj]
      set p2 := Poly.mul p p
      set lo := Poly.sub delta p2
      split at hadj
      · cases hadj
      · rename_i hlo_not
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false] at hlo_not
        have hlo_and : polyNonNegFrom u0 p = true ∧ polyPosFrom u0 lo = true := by
          cases h1 : polyNonNegFrom u0 p <;> cases h2 : polyPosFrom u0 lo <;> simp_all
        have hp_nn := polyNonNegFrom_sound u0 p hlo_and.1 u hu
        have hlo_pos := polyPosFrom_sound u0 lo hlo_and.2 u hu
        simp only [lo, p2, Poly.eval_sub, Poly.eval_mul] at hlo_pos
        set pv := Poly.eval p (u : Int)
        have hlt_abs : pv < |z| := by
          by_contra hle
          have h1 : |z| ≤ pv := by omega
          have h2 : |z| * |z| ≤ pv * pv := mul_le_mul h1 h1 (abs_nonneg z) hp_nn
          have h3 : |z| * |z| = z * z := by rw [abs_mul_abs_self]
          omega
        split at hadj
        · rename_i hhi1
          have hhi_pos := polyPosFrom_sound u0 _ hhi1 u hu
          simp only [Poly.eval_sub, Poly.eval_mul, Poly.eval_add, Poly.eval, mul_zero, add_zero] at hhi_pos
          have h1 : pv + 1 ≤ |z| := by omega
          have h2 : (pv + 1) * (pv + 1) ≤ |z| * |z| := mul_le_mul h1 h1 (by omega) (abs_nonneg z)
          have h3 : |z| * |z| = z * z := by rw [abs_mul_abs_self]
          change (pv + 1) * (pv + 1) - Poly.eval delta (u : Int) > 0 at hhi_pos
          omega
        · split at hadj
          · rename_i _ hsame
            have hhi_pos := polyPosFrom_sound u0 _ hadj u hu
            simp only [Poly.eval_sub, Poly.eval_mul, Poly.eval_add, Poly.eval, mul_zero, add_zero] at hhi_pos
            change (pv + 2) * (pv + 2) - Poly.eval delta (u : Int) > 0 at hhi_pos
            have hlt2 : |z| < pv + 2 := by
              by_contra hge
              have h1 : pv + 2 ≤ |z| := by omega
              have h2 : (pv + 2) * (pv + 2) ≤ |z| * |z| := mul_le_mul h1 h1 (by omega) (abs_nonneg z)
              have h3 : |z| * |z| = z * z := by rw [abs_mul_abs_self]
              omega
            have habs_eq : |z| = pv + 1 := by omega
            have hsp := polySameParity_sound p B hsame u
            have hzeq : z = pv + 1 ∨ z = -(pv + 1) := by
              rcases le_or_gt 0 z with hz0 | hz0
              · left; rw [abs_of_nonneg hz0] at habs_eq; exact habs_eq
              · right; rw [abs_of_neg hz0] at habs_eq; omega
            rcases hzeq with rfl | rfl <;> omega
          · cases hadj

/-- Extract `(C, B, A)` from a `BivPoly` of `y`-degree `≤ 2`. -/
private def extractQuadBiv (d : BivPoly) : Option (Poly × Poly × Poly) :=
  match d with
  | [c, b, a] => some (c, b, a)
  | c :: b :: a :: rest =>
    if rest.all (fun q => Poly.trim q == []) then some (c, b, a) else none
  | _ => none

private theorem extractQuadBiv_sound (d : BivPoly) (c b a : Poly)
    (h : extractQuadBiv d = some (c, b, a)) (u v : Int) :
    BivPoly.eval d u v = Poly.eval c u + v * Poly.eval b u + v * v * Poly.eval a u := by
  match d with
  | [] | [_] | [_, _] => simp [extractQuadBiv] at h
  | [c0, b0, a0] =>
    simp only [extractQuadBiv, Option.some.injEq] at h
    injection h with hc h1; injection h1 with hb ha; subst hc; subst hb; subst ha
    simp only [BivPoly.eval]; ring
  | c0 :: b0 :: a0 :: r :: rest =>
    simp only [extractQuadBiv] at h
    split at h
    · rename_i hall
      injection h with hp; injection hp with hc h1; injection h1 with hb ha
      subst hc; subst hb; subst ha
      have hr0 : BivPoly.eval (r :: rest) u v = 0 := bivIsZero_sound (r :: rest) hall u v
      change Poly.eval c0 u + v * (Poly.eval b0 u + v * (Poly.eval a0 u + v * BivPoly.eval (r :: rest) u v)) = _
      rw [hr0]; ring
    · cases h

/-- Return `some u0` (`u0 ∈ 0..4`) proving `∀ u ≥ u0, ∀ v : Nat, BivPoly.eval d u v ≠ 0`. -/
private def bivQuadUpperBoundU (d : BivPoly) : Option Nat :=
  match extractQuadBiv d with
  | none => none
  | some (c, b, a) =>
    let delta := Poly.sub (Poly.mul b b) (Poly.scale 4 (Poly.mul a c))
    if polyDeltaNonSqMod delta then some 0
    else findNatOpt 5 (fun u0 => checkDeltaSandwichAt delta b u0)

private theorem bivQuadUpperBoundU_sound (d : BivPoly) (u0 : Nat)
    (h : bivQuadUpperBoundU d = some u0) (u v : Nat) (hu : u0 ≤ u) :
    BivPoly.eval d (u : Int) (v : Int) ≠ 0 := by
  unfold bivQuadUpperBoundU at h
  cases he : extractQuadBiv d with
  | none => rw [he] at h; cases h
  | some val =>
    rcases val with ⟨c, b, a⟩
    rw [he] at h; dsimp only at h
    set delta := Poly.sub (Poly.mul b b) (Poly.scale 4 (Poly.mul a c))
    intro hz
    have hq := extractQuadBiv_sound d c b a he (u : Int) (v : Int)
    rw [hz] at hq
    set z : Int := 2 * Poly.eval a (u : Int) * (v : Int) + Poly.eval b (u : Int)
    have hsq : z * z = Poly.eval delta (u : Int) := by
      simp only [z, delta, Poly.eval_sub, Poly.eval_mul, Poly.eval_scale]
      have h0 : Poly.eval c (u : Int) + (v : Int) * Poly.eval b (u : Int) +
          (v : Int) * (v : Int) * Poly.eval a (u : Int) = 0 := hq.symm
      calc (2 * Poly.eval a (u : Int) * (v : Int) + Poly.eval b (u : Int)) *
           (2 * Poly.eval a (u : Int) * (v : Int) + Poly.eval b (u : Int))
          = Poly.eval b (u : Int) * Poly.eval b (u : Int) - 4 * (Poly.eval a (u : Int) * Poly.eval c (u : Int)) +
            4 * Poly.eval a (u : Int) * (Poly.eval c (u : Int) + (v : Int) * Poly.eval b (u : Int) +
              (v : Int) * (v : Int) * Poly.eval a (u : Int)) := by ring
        _ = Poly.eval b (u : Int) * Poly.eval b (u : Int) - 4 * (Poly.eval a (u : Int) * Poly.eval c (u : Int)) := by
            rw [h0]; ring
    have hpar : (z - Poly.eval b (u : Int)) % 2 = 0 := by
      have h1 : z - Poly.eval b (u : Int) = 2 * (Poly.eval a (u : Int) * (v : Int)) := by simp [z]; ring
      rw [h1]; omega
    split at h
    · rename_i hmod
      exact polyDeltaNonSqMod_sound delta hmod u z hsq
    · have hsw := findNatOpt_sound _ _ h
      exact checkDeltaSandwichAt_sound delta b u0 hsw u hu z hpar hsq

/-- Convert `Term 1` into transposed `BivPoly` (with `var 0` as outer `u`, `var 1` as inner `v`). -/
private def termToBivPolyT : Term 1 → BivPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[0, 1]]
  | .var ⟨1, _⟩ => [[], [1]]
  | .succ t => BivPoly.add (termToBivPolyT t) [[1]]
  | .add a b => BivPoly.add (termToBivPolyT a) (termToBivPolyT b)
  | .mul a b => BivPoly.mul (termToBivPolyT a) (termToBivPolyT b)

private theorem eval_termToBivPolyT (t : Term 1) (x y : Nat) :
    BivPoly.eval (termToBivPolyT t) (y : Int) (x : Int) =
    (t.eval (extendEnv y (fun _ => x)) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => simp [termToBivPolyT, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1 => simp [termToBivPolyT, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [termToBivPolyT, BivPoly.eval_add, ih, BivPoly.eval, Poly.eval, Term.eval]
  | add a b iha ihb => simp [termToBivPolyT, BivPoly.eval_add, iha, ihb, Term.eval]
  | mul a b iha ihb => simp [termToBivPolyT, BivPoly.eval_mul, iha, ihb, Term.eval]

/-- Check if `∃ y. a = b` is UNSAT or bounded via degree-2/4/6 discriminant sandwich
    in EITHER `y` (giving `x < u0` or UNSAT) or `x` (giving `y < u0` and checking each `y`). -/
private def verdictRound12 : Formula 0 → Verdict
  | .ex (.eq a b) =>
    let d := BivPoly.sub a.toBivPoly b.toBivPoly
    match bivQuadUpperBoundU d with
    | some 0 => .unsat
    | some (u0 + 1) =>
      if (List.range (u0 + 1)).all (fun u => polyNoNatRoot (bivEvalX (u : Int) d)) then .unsat
      else .allLe u0
    | none =>
      let dt := BivPoly.sub (termToBivPolyT a) (termToBivPolyT b)
      match bivQuadUpperBoundU dt with
      | some u0 =>
        if (List.range u0).all (fun y0 => polyNoNatRoot (bivEvalX (y0 : Int) dt)) then .unsat
        else .unknown
      | none => .unknown
  | .not (.ex (.eq a b)) =>
    let d := BivPoly.sub a.toBivPoly b.toBivPoly
    match bivQuadUpperBoundU d with
    | some u0 => .witness u0
    | none =>
      let dt := BivPoly.sub (termToBivPolyT a) (termToBivPolyT b)
      match bivQuadUpperBoundU dt with
      | some u0 =>
        if (List.range u0).all (fun y0 => polyNoNatRoot (bivEvalX (y0 : Int) dt)) then .witness 0
        else .unknown
      | none => .unknown
  | _ => .unknown

private theorem verdictRound12_sound (φ : Formula 0) : (verdictRound12 φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | eq a b =>
      simp only [verdictRound12]
      set d := BivPoly.sub a.toBivPoly b.toBivPoly
      cases h1 : bivQuadUpperBoundU d with
      | some u0 =>
        cases u0 with
        | zero =>
          dsimp only
          intro x ⟨y, hy⟩
          have hne := bivQuadUpperBoundU_sound d 0 h1 x y (Nat.zero_le x)
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hne
          exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
        | succ u0' =>
          dsimp only
          split
          · rename_i hall
            simp only [List.all_eq_true, List.mem_range] at hall
            intro x ⟨y, hy⟩
            have hz : BivPoly.eval d (x : Int) (y : Int) = 0 := by
              simp only [d, BivPoly.eval_sub, Term.eval_toBivPoly, Formula.eval] at hy ⊢
              rw [hy]; exact Int.sub_self _
            by_cases hlt : x < u0' + 1
            · have hnr := polyNoNatRoot_sound _ (hall x hlt) y
              rw [eval_bivEvalX] at hnr; exact hnr hz
            · exact bivQuadUpperBoundU_sound d (u0' + 1) h1 x y (by omega) hz
          · intro x ⟨y, hy⟩
            by_contra hgt
            have hne := bivQuadUpperBoundU_sound d (u0' + 1) h1 x y (by omega)
            rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hne
            exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
      | none =>
        dsimp only
        set dt := BivPoly.sub (termToBivPolyT a) (termToBivPolyT b)
        cases h2 : bivQuadUpperBoundU dt with
        | none => trivial
        | some u0 =>
          dsimp only
          split
          · rename_i hall
            simp only [List.all_eq_true, List.mem_range] at hall
            intro x ⟨y, hy⟩
            have hz : BivPoly.eval dt (y : Int) (x : Int) = 0 := by
              simp only [dt, BivPoly.eval_sub, eval_termToBivPolyT, Formula.eval] at hy ⊢
              rw [hy]; exact Int.sub_self _
            by_cases hlt : y < u0
            · have hnr := polyNoNatRoot_sound _ (hall y hlt) x
              rw [eval_bivEvalX] at hnr; exact hnr hz
            · exact bivQuadUpperBoundU_sound dt u0 h2 y x (by omega) hz
          · trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | eq a b =>
        simp only [verdictRound12]
        set d := BivPoly.sub a.toBivPoly b.toBivPoly
        cases h1 : bivQuadUpperBoundU d with
        | some u0 =>
          dsimp only
          intro ⟨y, hy⟩
          have hne := bivQuadUpperBoundU_sound d u0 h1 u0 y (Nat.le_refl u0)
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hne
          exact hne (by simp only [Formula.eval] at hy; rw [hy]; exact Int.sub_self _)
        | none =>
          dsimp only
          set dt := BivPoly.sub (termToBivPolyT a) (termToBivPolyT b)
          cases h2 : bivQuadUpperBoundU dt with
          | none => trivial
          | some u0 =>
            dsimp only
            split
            · rename_i hall
              simp only [List.all_eq_true, List.mem_range] at hall
              intro ⟨y, hy⟩
              have hz : BivPoly.eval dt (y : Int) ((0 : Nat) : Int) = 0 := by
                simp only [dt, BivPoly.eval_sub, eval_termToBivPolyT, Formula.eval] at hy ⊢
                rw [hy]; exact Int.sub_self _
              by_cases hlt : y < u0
              · have hnr := polyNoNatRoot_sound _ (hall y hlt) 0
                rw [eval_bivEvalX] at hnr; exact hnr hz
              · exact bivQuadUpperBoundU_sound dt u0 h2 y 0 (by omega) hz
            · trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## Round 13: Alternating Modular-Gap & Multiplicative Overshoot Deciders -/

/-- Check if `t.eval env ≥ 1` for ALL `env` (syntactic lower bound `≥ 1`). -/
private def termPosAll {d : Nat} : Term d → Bool
  | .zero => false
  | .var _ => false
  | .succ _ => true
  | .add a b => termPosAll a || termPosAll b
  | .mul a b => termPosAll a && termPosAll b

private theorem termPosAll_sound {d : Nat} (t : Term d) (h : termPosAll t = true)
    (env : Fin (d + 1) → Nat) : 1 ≤ t.eval env := by
  induction t with
  | zero => cases h
  | var _ => cases h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [termPosAll, Bool.or_eq_true] at h
    rcases h with ha | hb
    · have := iha ha; simp [Term.eval]; omega
    · have := ihb hb; simp [Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termPosAll, Bool.and_eq_true] at h
    have ha := iha h.1; have hb := ihb h.2
    simp only [Term.eval]
    exact Nat.mul_pos ha hb

/-- Check if `t` does NOT mention `var k` for any `k < n`. -/
private def termNoVarsBelow {d : Nat} (n : Nat) : Term d → Bool
  | .zero => true
  | .var i => n ≤ i.val
  | .succ t => termNoVarsBelow n t
  | .add a b => termNoVarsBelow n a && termNoVarsBelow n b
  | .mul a b => termNoVarsBelow n a && termNoVarsBelow n b

private theorem termNoVarsBelow_indep {d : Nat} (n : Nat) (t : Term d)
    (h : termNoVarsBelow n t = true) (e1 e2 : Fin (d + 1) → Nat)
    (he : ∀ i : Fin (d + 1), n ≤ i.val → e1 i = e2 i) :
    t.eval e1 = t.eval e2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [termNoVarsBelow, decide_eq_true_eq] at h
    exact he i h
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termNoVarsBelow, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termNoVarsBelow, Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

/-- Check if `t.eval env ≥ env ⟨k, _⟩` for ALL `env`. -/
private def termGeVarAt {d : Nat} (k : Nat) : Term d → Bool
  | .zero => false
  | .var i => i.val == k
  | .succ t => termGeVarAt k t
  | .add a b => termGeVarAt k a || termGeVarAt k b
  | .mul a b => (termGeVarAt k a && termPosAll b) || (termGeVarAt k b && termPosAll a)

private theorem termGeVarAt_sound {d : Nat} (k : Nat) (hk : k < d + 1) (t : Term d)
    (h : termGeVarAt k t = true) (env : Fin (d + 1) → Nat) :
    env ⟨k, hk⟩ ≤ t.eval env := by
  induction t with
  | zero => cases h
  | var i =>
    simp only [termGeVarAt, beq_iff_eq] at h
    have hi : i = ⟨k, hk⟩ := Fin.ext h
    subst hi; exact Nat.le_refl _
  | succ t ih => have := ih h; simp [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVarAt, Bool.or_eq_true] at h
    rcases h with ha | hb
    · have := iha ha; simp [Term.eval]; omega
    · have := ihb hb; simp [Term.eval]; omega
  | mul a b iha ihb =>
    simp only [termGeVarAt, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h1 := iha ha; have h2 := termPosAll_sound b hb env
      simp only [Term.eval]
      calc env ⟨k, hk⟩ = env ⟨k, hk⟩ * 1 := (Nat.mul_one _).symm
        _ ≤ a.eval env * b.eval env := Nat.mul_le_mul h1 h2
    · have h1 := ihb hb; have h2 := termPosAll_sound a ha env
      simp only [Term.eval]
      calc env ⟨k, hk⟩ = 1 * env ⟨k, hk⟩ := (Nat.one_mul _).symm
        _ ≤ a.eval env * b.eval env := Nat.mul_le_mul h2 h1

/-- Multiplicative overshoot in `var 1`: `other` is independent of `var 0, var 1`,
    `other ≥ 1` (syntactically), and `side = p * q` where `p ≥ var 1` or `q ≥ var 1`
    (so setting `var 1 := other + 1` forces either `side = 0 ≠ other` or `side ≥ other + 1 > other`). -/
private def hasMulOvershoot1Side {d : Nat} (side other : Term (d + 2)) : Bool :=
  termNoVarsBelow 2 other &&
  (termGeVarAt 1 side ||
   (termPosAll other &&
    match side with
    | .mul p q => termGeVarAt 1 p || termGeVarAt 1 q
    | _ => false))

private theorem hasMulOvershoot1Side_sound {d : Nat} (side other : Term (d + 2))
    (h : hasMulOvershoot1Side side other = true) (env : Fin (d + 1) → Nat) :
    ∃ y2 : Nat, ∀ y3 : Nat,
      side.eval (extendEnv y3 (extendEnv y2 env)) ≠ other.eval (extendEnv y3 (extendEnv y2 env)) := by
  unfold hasMulOvershoot1Side at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨hno, hge | ⟨hpos, hmul⟩⟩
  · set y2 := other.eval (extendEnv 0 (extendEnv 0 env)) + 1
    refine ⟨y2, fun y3 heq => ?_⟩
    have h1 := termGeVarAt_sound 1 (by omega) side hge (extendEnv y3 (extendEnv y2 env))
    have h2 : other.eval (extendEnv y3 (extendEnv y2 env)) =
        other.eval (extendEnv 0 (extendEnv 0 env)) :=
      termNoVarsBelow_indep 2 other hno _ _ (fun ⟨iv, hi⟩ hge2 => by
        match iv with
        | 0 | 1 => simp at hge2
        | j + 2 => rfl)
    simp only [extendEnv] at h1
    omega
  · set y2 := other.eval (extendEnv 0 (extendEnv 0 env)) + 1
    refine ⟨y2, fun y3 heq => ?_⟩
    have h2 : other.eval (extendEnv y3 (extendEnv y2 env)) =
        other.eval (extendEnv 0 (extendEnv 0 env)) :=
      termNoVarsBelow_indep 2 other hno _ _ (fun ⟨iv, hi⟩ hge2 => by
        match iv with
        | 0 | 1 => simp at hge2
        | j + 2 => rfl)
    have hp := termPosAll_sound other hpos (extendEnv y3 (extendEnv y2 env))
    cases side with
    | mul p q =>
      simp only [Bool.or_eq_true] at hmul
      simp only [Term.eval] at heq
      rcases hmul with hgp | hgq
      · have h1 := termGeVarAt_sound 1 (by omega) p hgp (extendEnv y3 (extendEnv y2 env))
        simp only [extendEnv] at h1
        cases hq : q.eval (extendEnv y3 (extendEnv y2 env)) with
        | zero => rw [hq, Nat.mul_zero] at heq; omega
        | succ q' =>
          have hm : y2 * 1 ≤ p.eval (extendEnv y3 (extendEnv y2 env)) * (q' + 1) :=
            Nat.mul_le_mul h1 (by omega)
          rw [hq] at heq; omega
      · have h1 := termGeVarAt_sound 1 (by omega) q hgq (extendEnv y3 (extendEnv y2 env))
        simp only [extendEnv] at h1
        cases hp' : p.eval (extendEnv y3 (extendEnv y2 env)) with
        | zero => rw [hp', Nat.zero_mul] at heq; omega
        | succ p' =>
          have hm : 1 * y2 ≤ (p' + 1) * q.eval (extendEnv y3 (extendEnv y2 env)) :=
            Nat.mul_le_mul (by omega) h1
          rw [hp'] at heq; omega
    | zero | var _ | succ _ | add _ _ => cases hmul

private def hasMulOvershoot1 {d : Nat} (a b : Term (d + 2)) : Bool :=
  hasMulOvershoot1Side a b || hasMulOvershoot1Side b a

private theorem hasMulOvershoot1_sound {d : Nat} (a b : Term (d + 2))
    (h : hasMulOvershoot1 a b = true) (env : Fin (d + 1) → Nat) :
    ∃ y2 : Nat, ∀ y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 env)) ≠ b.eval (extendEnv y3 (extendEnv y2 env)) := by
  unfold hasMulOvershoot1 at h
  rcases (Bool.or_eq_true _ _).mp h with hl | hr
  · exact hasMulOvershoot1Side_sound a b hl env
  · obtain ⟨y2, hy2⟩ := hasMulOvershoot1Side_sound b a hr env
    exact ⟨y2, fun y3 heq => hy2 y3 heq.symm⟩

private theorem evalMod_congr_eq {d : Nat} (m : Nat) (a b : Term d)
    (e1 e2 : Fin (d + 1) → Nat) (he : ∀ i, e1 i % m = e2 i % m)
    (hne : evalMod m e2 a ≠ evalMod m e2 b) : a.eval e1 ≠ b.eval e1 := by
  intro heq
  have ha := evalMod_sound m e1 a
  have hb := evalMod_sound m e1 b
  have hca := evalMod_ext m e1 e2 a he
  have hcb := evalMod_ext m e1 e2 b he
  exact hne (by rw [← hca, ← hcb, ha, hb, heq])

/-- Round 13 decider:
    - `∃¬∃¬∃EQ` (`∃y1 ∀y2 ∃y3. a = b`): `hasMulOvershoot1` + global modular gap (`m ∈ [2,3,4,5,7,8]`) → `.unsat`
    - `¬∃¬∃¬∃EQ` (`∀y1 ∃y2 ∀y3. a ≠ b`): `hasMulOvershoot1` → `.witness 0`, plus fixed-`x` (`0..4`) modular gap (`m ∈ [2,3,4,5,7,8]`) → `.witness x`
    - `∃∃¬∃¬∃EQ` (`∃y1 ∃y2 ∀y3 ∃y4. a = b`): `hasMulOvershoot1` + global modular gap (`m ∈ [2,3,4]`) → `.unsat`
    - `¬∃¬∃EQ` (`∀y1 ∃y2. a = b`): global modular gap (`m ∈ [2,3,4,5,7,8,9]`) → `.unsat`
    - `¬∃¬∃∃EQ` (`∀y1 ∃y2 ∃y3. a = b`): global modular gap (`m ∈ [2,3,4,5,7]`) → `.unsat`
    - `∃¬∃EQ`: fixed-`x` (`0..4`) modular gap (`m ∈ [2,3,4,5,7,8,9]`) → `.witness x`
    - `∃¬∃∃EQ`: fixed-`x` (`0..4`) modular gap (`m ∈ [2,3,4,5,7]`) → `.witness x`
    - `∃∃¬∃∃EQ`: fixed-`x` (`0..2`) modular gap (`m ∈ [2,3,4]`) → `.witness x`
    - `¬∃∃∃EQ`: fixed-`x` (`0..8`) modular obstruction (`m ∈ [2,3,4,5]`) → `.witness x` -/
private def verdictRound13 : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    if hasMulOvershoot1 a b then .unsat
    else if ([2, 3, 4, 5, 7, 8] : List Nat).any (fun m =>
      (List.range m).all fun rx =>
      (List.range m).all fun r1 =>
      (List.range m).any fun r2 =>
      (List.range m).all fun r3 =>
        evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => rx)))) a !=
        evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => rx)))) b) then .unsat
    else .unknown
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    if hasMulOvershoot1 a b then .witness 0
    else
      match findNatOpt 5 (fun x =>
        ([2, 3, 4, 5, 7, 8] : List Nat).any fun m =>
          (List.range m).all fun r1 =>
          (List.range m).any fun r2 =>
          (List.range m).all fun r3 =>
            evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m)))) a !=
            evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m)))) b) with
      | some x => .witness x
      | none => .unknown
  | .ex (.ex (.not (.ex (.not (.ex (.eq a b)))))) =>
    if hasMulOvershoot1 a b then .unsat
    else if ([2, 3, 4] : List Nat).any (fun m =>
      (List.range m).all fun rx =>
      (List.range m).all fun r1 =>
      (List.range m).all fun r2 =>
      (List.range m).any fun r3 =>
      (List.range m).all fun r4 =>
        evalMod m (extendEnv r4 (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => rx))))) a !=
        evalMod m (extendEnv r4 (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => rx))))) b) then .unsat
    else .unknown
  | .not (.ex (.not (.ex (.eq a b)))) =>
    if ([2, 3, 4, 5, 7, 8, 9] : List Nat).any (fun m =>
      (List.range m).all fun rx =>
      (List.range m).any fun r1 =>
      (List.range m).all fun r2 =>
        evalMod m (extendEnv r2 (extendEnv r1 (fun _ => rx))) a !=
        evalMod m (extendEnv r2 (extendEnv r1 (fun _ => rx))) b) then .unsat
    else .unknown
  | .not (.ex (.not (.ex (.ex (.eq a b))))) =>
    if ([2, 3, 4, 5, 7] : List Nat).any (fun m =>
      (List.range m).all fun rx =>
      (List.range m).any fun r1 =>
      (List.range m).all fun r2 =>
      (List.range m).all fun r3 =>
        evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => rx)))) a !=
        evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => rx)))) b) then .unsat
    else .unknown
  | .ex (.not (.ex (.eq a b))) =>
    match findNatOpt 5 (fun x =>
      ([2, 3, 4, 5, 7, 8, 9] : List Nat).any fun m =>
        (List.range m).any fun r1 =>
        (List.range m).all fun r2 =>
          evalMod m (extendEnv r2 (extendEnv r1 (fun _ => x % m))) a !=
          evalMod m (extendEnv r2 (extendEnv r1 (fun _ => x % m))) b) with
    | some x => .witness x
    | none => .unknown
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    match findNatOpt 5 (fun x =>
      ([2, 3, 4, 5, 7] : List Nat).any fun m =>
        (List.range m).any fun r1 =>
        (List.range m).all fun r2 =>
        (List.range m).all fun r3 =>
          evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m)))) a !=
          evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m)))) b) with
    | some x => .witness x
    | none => .unknown
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) =>
    match findNatOpt 3 (fun x =>
      ([2, 3, 4] : List Nat).any fun m =>
        (List.range m).any fun r1 =>
        (List.range m).any fun r2 =>
        (List.range m).all fun r3 =>
        (List.range m).all fun r4 =>
          evalMod m (extendEnv r4 (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m))))) a !=
          evalMod m (extendEnv r4 (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m))))) b) with
    | some x => .witness x
    | none => .unknown
  | .not (.ex (.ex (.ex (.eq a b)))) =>
    match findNatOpt 9 (fun x =>
      ([2, 3, 4, 5] : List Nat).any fun m =>
        (List.range m).all fun r1 =>
        (List.range m).all fun r2 =>
        (List.range m).all fun r3 =>
          evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m)))) a !=
          evalMod m (extendEnv r3 (extendEnv r2 (extendEnv r1 (fun _ => x % m)))) b) with
    | some x => .witness x
    | none => .unknown
  | _ => .unknown

private theorem verdictRound13_sound (φ : Formula 0) : (verdictRound13 φ).Holds φ := by
  cases φ with
  | ex f =>
    cases f with
    | not g =>
      cases g with
      | ex h =>
        cases h with
        | not i =>
          cases i with
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictRound13]
              split
              · rename_i ho; intro x ⟨y1, hno⟩
                obtain ⟨y2, hy2⟩ := hasMulOvershoot1_sound a b ho (extendEnv y1 (fun _ => x))
                exact hno ⟨y2, fun ⟨y3, heq⟩ => hy2 y3 heq⟩
              · split
                · rename_i _ hany
                  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hany
                  obtain ⟨m, hm_mem, hall⟩ := hany
                  have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
                  intro x ⟨y1, hno⟩
                  obtain ⟨r2, hr2, hne⟩ := hall (x % m) (Nat.mod_lt x hm) (y1 % m) (Nat.mod_lt y1 hm)
                  refine hno ⟨r2, fun ⟨y3, heq⟩ => ?_⟩
                  exact evalMod_congr_eq m a b _ _
                    (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 => simp [extendEnv])
                    (hne (y3 % m) (Nat.mod_lt y3 hm)) heq
                · trivial
            | _ => trivial
          | _ => trivial
        | eq a b =>
          simp only [verdictRound13]
          cases hf : findNatOpt 5 _ with
          | none => trivial
          | some x =>
            have hx := findNatOpt_sound _ _ hf
            simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hx
            obtain ⟨m, hm_mem, r1, hr1, hall⟩ := hx
            have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
            refine ⟨r1, fun ⟨y2, heq⟩ => ?_⟩
            exact evalMod_congr_eq m a b _ _
              (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 => simp [extendEnv])
              (hall (y2 % m) (Nat.mod_lt y2 hm)) heq
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictRound13]
            cases hf : findNatOpt 5 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hx
              obtain ⟨m, hm_mem, r1, hr1, hall⟩ := hx
              have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
              refine ⟨r1, fun ⟨y2, y3, heq⟩ => ?_⟩
              exact evalMod_congr_eq m a b _ _
                (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 => simp [extendEnv])
                (hall (y2 % m) (Nat.mod_lt y2 hm) (y3 % m) (Nat.mod_lt y3 hm)) heq
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | not j =>
            cases j with
            | ex k =>
              cases k with
              | eq a b =>
                simp only [verdictRound13]
                split
                · rename_i ho; intro x ⟨y1, y2, hno⟩
                  obtain ⟨y3, hy3⟩ := hasMulOvershoot1_sound a b ho (extendEnv y2 (extendEnv y1 (fun _ => x)))
                  exact hno ⟨y3, fun ⟨y4, heq⟩ => hy3 y4 heq⟩
                · split
                  · rename_i _ hany
                    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hany
                    obtain ⟨m, hm_mem, hall⟩ := hany
                    have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
                    intro x ⟨y1, y2, hno⟩
                    obtain ⟨r3, hr3, hne⟩ :=
                      hall (x % m) (Nat.mod_lt x hm) (y1 % m) (Nat.mod_lt y1 hm) (y2 % m) (Nat.mod_lt y2 hm)
                    refine hno ⟨r3, fun ⟨y4, heq⟩ => ?_⟩
                    exact evalMod_congr_eq m a b _ _
                      (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 | 4 => simp [extendEnv])
                      (hne (y4 % m) (Nat.mod_lt y4 hm)) heq
                  · trivial
              | _ => trivial
            | _ => trivial
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictRound13]
              cases hf : findNatOpt 3 _ with
              | none => trivial
              | some x =>
                have hx := findNatOpt_sound _ _ hf
                simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hx
                obtain ⟨m, hm_mem, r1, hr1, r2, hr2, hall⟩ := hx
                have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
                refine ⟨r1, r2, fun ⟨y3, y4, heq⟩ => ?_⟩
                exact evalMod_congr_eq m a b _ _
                  (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 | 4 => simp [extendEnv])
                  (hall (y3 % m) (Nat.mod_lt y3 hm) (y4 % m) (Nat.mod_lt y4 hm)) heq
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | not j =>
            cases j with
            | ex k =>
              cases k with
              | eq a b =>
                simp only [verdictRound13]
                split
                · rename_i ho; intro ⟨y1, hno⟩
                  obtain ⟨y2, hy2⟩ := hasMulOvershoot1_sound a b ho (extendEnv y1 (fun _ => 0))
                  exact hno ⟨y2, fun ⟨y3, heq⟩ => hy2 y3 heq⟩
                · cases hf : findNatOpt 5 _ with
                  | none => trivial
                  | some x =>
                    have hx := findNatOpt_sound _ _ hf
                    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hx
                    obtain ⟨m, hm_mem, hall⟩ := hx
                    have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
                    intro ⟨y1, hno⟩
                    obtain ⟨r2, hr2, hne⟩ := hall (y1 % m) (Nat.mod_lt y1 hm)
                    refine hno ⟨r2, fun ⟨y3, heq⟩ => ?_⟩
                    exact evalMod_congr_eq m a b _ _
                      (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 => simp [extendEnv])
                      (hne (y3 % m) (Nat.mod_lt y3 hm)) heq
              | _ => trivial
            | _ => trivial
          | eq a b =>
            simp only [verdictRound13]
            split
            · rename_i hany
              simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hany
              obtain ⟨m, hm_mem, hall⟩ := hany
              have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
              intro x hno
              obtain ⟨r1, hr1, hne⟩ := hall (x % m) (Nat.mod_lt x hm)
              refine hno ⟨r1, fun ⟨y2, heq⟩ => ?_⟩
              exact evalMod_congr_eq m a b _ _
                (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 => simp [extendEnv])
                (hne (y2 % m) (Nat.mod_lt y2 hm)) heq
            · trivial
          | ex j =>
            cases j with
            | eq a b =>
              simp only [verdictRound13]
              split
              · rename_i hany
                simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hany
                obtain ⟨m, hm_mem, hall⟩ := hany
                have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
                intro x hno
                obtain ⟨r1, hr1, hne⟩ := hall (x % m) (Nat.mod_lt x hm)
                refine hno ⟨r1, fun ⟨y2, y3, heq⟩ => ?_⟩
                exact evalMod_congr_eq m a b _ _
                  (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 => simp [extendEnv])
                  (hne (y2 % m) (Nat.mod_lt y2 hm) (y3 % m) (Nat.mod_lt y3 hm)) heq
              · trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | ex h =>
        cases h with
        | ex i =>
          cases i with
          | eq a b =>
            simp only [verdictRound13]
            cases hf : findNatOpt 9 _ with
            | none => trivial
            | some x =>
              have hx := findNatOpt_sound _ _ hf
              simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hx
              obtain ⟨m, hm_mem, hall⟩ := hx
              have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
              intro ⟨y1, y2, y3, heq⟩
              exact evalMod_congr_eq m a b _ _
                (fun ⟨iv, hi⟩ => by match iv with | 0 | 1 | 2 | 3 => simp [extendEnv])
                (hall (y1 % m) (Nat.mod_lt y1 hm) (y2 % m) (Nat.mod_lt y2 hm) (y3 % m) (Nat.mod_lt y3 hm)) heq
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## Round 14: Additive Cancellation, `∃y. ¬(a=b)` Tautology, `1 = p*q` / `0 = p+q` Splitting & Re-Simplify -/

private def addSuccs {d : Nat} : Nat → Term d → Term d
  | 0, t => t
  | n + 1, t => .succ (addSuccs n t)

private theorem eval_addSuccs {d : Nat} (n : Nat) (t : Term d) (env : Fin (d + 1) → Nat) :
    (addSuccs n t).eval env = t.eval env + n := by
  induction n with
  | zero => simp [addSuccs]
  | succ n ih => simp [addSuccs, Term.eval, ih]; omega

private def flattenAdd {d : Nat} : Term d → Nat × List (Term d)
  | .zero => (0, [])
  | .succ t => let (k, ts) := flattenAdd t; (k + 1, ts)
  | .add a b => let (k1, ts1) := flattenAdd a; let (k2, ts2) := flattenAdd b; (k1 + k2, ts1 ++ ts2)
  | t => (0, [t])

private def sumTerms {d : Nat} (env : Fin (d + 1) → Nat) : List (Term d) → Nat
  | [] => 0
  | t :: ts => t.eval env + sumTerms env ts

private theorem sumTerms_append {d : Nat} (env : Fin (d + 1) → Nat) (l1 l2 : List (Term d)) :
    sumTerms env (l1 ++ l2) = sumTerms env l1 + sumTerms env l2 := by
  induction l1 with
  | nil => simp [sumTerms]
  | cons t ts ih => simp [sumTerms, ih]; omega

private theorem eval_flattenAdd {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    t.eval env = (flattenAdd t).1 + sumTerms env (flattenAdd t).2 := by
  induction t with
  | zero => simp [flattenAdd, Term.eval, sumTerms]
  | var _ => simp [flattenAdd, Term.eval, sumTerms]
  | succ t ih => simp only [flattenAdd, Term.eval]; omega
  | add a b iha ihb =>
    simp only [flattenAdd, Term.eval, sumTerms_append]; omega
  | mul _ _ => simp [flattenAdd, Term.eval, sumTerms]

private def rebuildSum {d : Nat} : List (Term d) → Term d
  | [] => .zero
  | [t] => t
  | t :: ts => .add t (rebuildSum ts)

private theorem eval_rebuildSum {d : Nat} (ts : List (Term d)) (env : Fin (d + 1) → Nat) :
    (rebuildSum ts).eval env = sumTerms env ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => simp [rebuildSum, sumTerms]
    | cons t2 ts2 => simp [rebuildSum, Term.eval, sumTerms, ih]

private def removeOneTerm {d : Nat} (x : Term d) : List (Term d) → Option (List (Term d))
  | [] => none
  | y :: ys =>
    if y == x then some ys
    else (removeOneTerm x ys).map (y :: ·)

private theorem removeOneTerm_sound {d : Nat} (x : Term d) (ys ys' : List (Term d))
    (h : removeOneTerm x ys = some ys') (env : Fin (d + 1) → Nat) :
    sumTerms env ys = x.eval env + sumTerms env ys' := by
  induction ys generalizing ys' with
  | nil => cases h
  | cons y rest ih =>
    simp only [removeOneTerm] at h
    split at h
    · rename_i hy; simp only [beq_iff_eq] at hy; subst hy; cases h
      simp [sumTerms]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      have := ih r' hr'
      simp [sumTerms]; omega

private def cancelTermLists {d : Nat} : List (Term d) → List (Term d) → List (Term d) × List (Term d)
  | [], ys => ([], ys)
  | x :: xs, ys =>
    match removeOneTerm x ys with
    | some ys' => cancelTermLists xs ys'
    | none =>
      let (xs', ys') := cancelTermLists xs ys
      (x :: xs', ys')

private theorem cancelTermLists_sound {d : Nat} (xs ys : List (Term d)) (env : Fin (d + 1) → Nat) :
    sumTerms env xs + sumTerms env (cancelTermLists xs ys).2 =
    sumTerms env ys + sumTerms env (cancelTermLists xs ys).1 := by
  induction xs generalizing ys with
  | nil => simp [cancelTermLists, sumTerms]
  | cons x rest ih =>
    simp only [cancelTermLists]
    cases hr : removeOneTerm x ys with
    | some ys' =>
      have hrem := removeOneTerm_sound x ys ys' hr env
      have ih' := ih ys'
      simp only [sumTerms, hrem]; omega
    | none =>
      have ih' := ih ys
      simp only [sumTerms]; omega

private def cancelEqTerms {d : Nat} (a b : Term d) : Term d × Term d :=
  let (k1, l1) := flattenAdd a
  let (k2, l2) := flattenAdd b
  let (l1', l2') := cancelTermLists l1 l2
  let m := min k1 k2
  (addSuccs (k1 - m) (rebuildSum l1'), addSuccs (k2 - m) (rebuildSum l2'))

private theorem eval_cancelEqTerms {d : Nat} (a b : Term d) (env : Fin (d + 1) → Nat) :
    ((cancelEqTerms a b).1.eval env = (cancelEqTerms a b).2.eval env) ↔
    (a.eval env = b.eval env) := by
  unfold cancelEqTerms
  simp only [eval_addSuccs, eval_rebuildSum]
  have ha := eval_flattenAdd a env
  have hb := eval_flattenAdd b env
  have hcan := cancelTermLists_sound (flattenAdd a).2 (flattenAdd b).2 env
  omega

private def termPosR2 {d : Nat} : Term d → Bool
  | .zero => false
  | .var _ => false
  | .succ _ => true
  | .add a b => termPosR2 a || termPosR2 b
  | .mul a b => termPosR2 a && termPosR2 b

private theorem termPosR2_sound {d : Nat} (t : Term d) (h : termPosR2 t = true) (env : Fin (d + 1) → Nat) :
    1 ≤ t.eval env := by
  induction t with
  | zero => cases h
  | var _ => cases h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [termPosR2, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termPosR2, Bool.and_eq_true] at h
    simp only [Term.eval]
    have h1 := iha h.1; have h2 := ihb h.2; nlinarith

private def termGeVar0R2 {d : Nat} : Term (d + 1) → Bool
  | .zero => false
  | .var ⟨0, _⟩ => true
  | .var ⟨_ + 1, _⟩ => false
  | .succ t => termGeVar0R2 t
  | .add a b => termGeVar0R2 a || termGeVar0R2 b
  | .mul a b => (termGeVar0R2 a && termGeVar0R2 b) ||
                (termGeVar0R2 a && termPosR2 b) ||
                (termPosR2 a && termGeVar0R2 b)

private theorem termGeVar0R2_sound {d : Nat} (t : Term (d + 1)) (h : termGeVar0R2 t = true)
    (env : Fin (d + 2) → Nat) : env 0 ≤ t.eval env := by
  induction t with
  | zero => cases h
  | var i =>
    rcases i with ⟨iv, hi⟩
    cases iv with
    | zero => exact Nat.le_refl _
    | succ _ => cases h
  | succ t ih => simp only [Term.eval]; have := ih h; omega
  | add a b iha ihb =>
    simp only [termGeVar0R2, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar0R2, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Term.eval]
    rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · have h1 := iha ha; have h2 := ihb hb
      cases h0 : env 0 with
      | zero => exact Nat.zero_le _
      | succ k => rw [h0] at h1 h2; nlinarith
    · have h1 := iha ha; have h2 := termPosR2_sound b hb env; nlinarith
    · have h1 := termPosR2_sound a ha env; have h2 := ihb hb; nlinarith

/-- Check if `∃ y, a ≠ b` is identically true for ALL outer environments:
    true if `a` is independent of `var 0` and `b ≥ var 0` (or vice versa). -/
private def exNotEqAlwaysTrue {d : Nat} (a b : Term (d + 1)) : Bool :=
  (termNoVarsBelow 1 a && termGeVar0R2 b) ||
  (termNoVarsBelow 1 b && termGeVar0R2 a)

private theorem exNotEqAlwaysTrue_sound {d : Nat} (a b : Term (d + 1))
    (h : exNotEqAlwaysTrue a b = true) (env : Fin (d + 1) → Nat) :
    ∃ y : Nat, a.eval (extendEnv y env) ≠ b.eval (extendEnv y env) := by
  unfold exNotEqAlwaysTrue at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hno, hge⟩ | ⟨hno, hge⟩
  · set y := a.eval (extendEnv 0 env) + 1
    refine ⟨y, fun heq => ?_⟩
    have h1 : y ≤ b.eval (extendEnv y env) := termGeVar0R2_sound b hge (extendEnv y env)
    have h2 := termNoVarsBelow_indep 1 a hno (extendEnv y env) (extendEnv 0 env)
      (fun ⟨iv, hi⟩ h1' => by cases iv with | zero => simp at h1' | succ _ => rfl)
    omega
  · set y := b.eval (extendEnv 0 env) + 1
    refine ⟨y, fun heq => ?_⟩
    have h1 : y ≤ a.eval (extendEnv y env) := termGeVar0R2_sound a hge (extendEnv y env)
    have h2 := termNoVarsBelow_indep 1 b hno (extendEnv y env) (extendEnv 0 env)
      (fun ⟨iv, hi⟩ h1' => by cases iv with | zero => simp at h1' | succ _ => rfl)
    omega

/-- Split `1 = p * q` into `p = 1 ∧ q = 1`, `0 = p + q` into `p = 0 ∧ q = 0`,
    and `0 = S t` into `contraF`. -/
private def splitSimpleEqCore {d : Nat} : Term d → Term d → Formula d
  | .zero, .succ _ => .not (.eq .zero .zero)
  | .succ _, .zero => .not (.eq .zero .zero)
  | .zero, .add p q => .and (.eq .zero p) (.eq .zero q)
  | .add p q, .zero => .and (.eq p .zero) (.eq q .zero)
  | .succ .zero, .mul p q => .and (.eq (.succ .zero) p) (.eq (.succ .zero) q)
  | .mul p q, .succ .zero => .and (.eq p (.succ .zero)) (.eq q (.succ .zero))
  | a', b' => .eq a' b'

private theorem eval_splitSimpleEqCore {d : Nat} (a' b' : Term d) (env : Fin (d + 1) → Nat) :
    (splitSimpleEqCore a' b').eval env ↔ a'.eval env = b'.eval env := by
  match a', b' with
  | .zero, .succ t => simp [splitSimpleEqCore, Formula.eval, Term.eval]
  | .succ t, .zero => simp [splitSimpleEqCore, Formula.eval, Term.eval]
  | .zero, .add p q => simp [splitSimpleEqCore, Formula.eval, Term.eval]; omega
  | .add p q, .zero => simp [splitSimpleEqCore, Formula.eval, Term.eval]
  | .succ .zero, .mul p q =>
    simp only [splitSimpleEqCore, Formula.eval, Term.eval]
    constructor
    · intro ⟨h1, h2⟩; rw [← h1, ← h2]
    · intro h
      have h' : p.eval env * q.eval env = 1 := h.symm
      have hpq : p.eval env = 1 ∧ q.eval env = 1 := by
        cases hp : p.eval env with
        | zero => rw [hp, Nat.zero_mul] at h'; omega
        | succ p' => cases hq : q.eval env with
          | zero => rw [hq, Nat.mul_zero] at h'; omega
          | succ q' => rw [hp, hq] at h'; constructor <;> nlinarith
      exact ⟨hpq.1.symm, hpq.2.symm⟩
  | .mul p q, .succ .zero =>
    simp only [splitSimpleEqCore, Formula.eval, Term.eval]
    constructor
    · intro ⟨h1, h2⟩; rw [h1, h2]
    · intro h
      cases hp : p.eval env with
      | zero => rw [hp, Nat.zero_mul] at h; omega
      | succ p' => cases hq : q.eval env with
        | zero => rw [hq, Nat.mul_zero] at h; omega
        | succ q' => rw [hp, hq] at h; constructor <;> nlinarith
  | .zero, .zero | .zero, .var _ | .zero, .mul _ _
  | .var _, _ | .add _ _, .var _ | .add _ _, .succ _ | .add _ _, .add _ _ | .add _ _, .mul _ _
  | .mul _ _, .zero | .mul _ _, .var _ | .mul _ _, .succ (.var _) | .mul _ _, .succ (.succ _)
  | .mul _ _, .succ (.add _ _) | .mul _ _, .succ (.mul _ _) | .mul _ _, .add _ _ | .mul _ _, .mul _ _
  | .succ _, .var _ | .succ _, .succ _ | .succ _, .add _ _
  | .succ (.var _), .mul _ _ | .succ (.succ _), .mul _ _ | .succ (.add _ _), .mul _ _ | .succ (.mul _ _), .mul _ _ =>
    rfl

private def splitSimpleEq {d : Nat} (a b : Term d) : Formula d :=
  let (a', b') := cancelEqTerms a b
  splitSimpleEqCore a' b'

private theorem eval_splitSimpleEq {d : Nat} (a b : Term d) (env : Fin (d + 1) → Nat) :
    (splitSimpleEq a b).eval env ↔ a.eval env = b.eval env := by
  unfold splitSimpleEq
  rw [eval_splitSimpleEqCore, eval_cancelEqTerms]

private def liftTermAt (k : Nat) {d : Nat} : Term d → Term (d + 1)
  | .zero => .zero
  | .var i => if i.val < k then .var ⟨i.val, by omega⟩ else .var ⟨i.val + 1, by omega⟩
  | .succ t => .succ (liftTermAt k t)
  | .add a b => .add (liftTermAt k a) (liftTermAt k b)
  | .mul a b => .mul (liftTermAt k a) (liftTermAt k b)

private theorem eval_liftTermAt (k : Nat) {d : Nat} (t : Term d)
    (env1 : Fin (d + 2) → Nat) (env2 : Fin (d + 1) → Nat)
    (h1 : ∀ i : Fin (d + 1), i.val < k → env1 ⟨i.val, by omega⟩ = env2 i)
    (h2 : ∀ i : Fin (d + 1), ¬ (i.val < k) → env1 ⟨i.val + 1, by omega⟩ = env2 i) :
    (liftTermAt k t).eval env1 = t.eval env2 := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [liftTermAt]
    split
    · rename_i hlt; exact h1 i hlt
    · rename_i hge; exact h2 i hge
  | succ t ih => simp [liftTermAt, Term.eval, ih]
  | add a b iha ihb => simp [liftTermAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [liftTermAt, Term.eval, iha, ihb]

private def liftFormAt (k : Nat) {d : Nat} : Formula d → Formula (d + 1)
  | .eq a b => .eq (liftTermAt k a) (liftTermAt k b)
  | .not f => .not (liftFormAt k f)
  | .and f g => .and (liftFormAt k f) (liftFormAt k g)
  | .ex f => .ex (liftFormAt (k + 1) f)

private theorem eval_liftFormAt (k : Nat) {d : Nat} (φ : Formula d)
    (env1 : Fin (d + 2) → Nat) (env2 : Fin (d + 1) → Nat)
    (h1 : ∀ i : Fin (d + 1), i.val < k → env1 ⟨i.val, by omega⟩ = env2 i)
    (h2 : ∀ i : Fin (d + 1), ¬ (i.val < k) → env1 ⟨i.val + 1, by omega⟩ = env2 i) :
    (liftFormAt k φ).eval env1 ↔ φ.eval env2 := by
  induction φ generalizing k with
  | eq a b =>
    simp only [liftFormAt, Formula.eval, eval_liftTermAt k a env1 env2 h1 h2, eval_liftTermAt k b env1 env2 h1 h2]
  | not f ih =>
    simp only [liftFormAt, Formula.eval]; exact not_congr (ih k env1 env2 h1 h2)
  | and f g ihf ihg =>
    simp only [liftFormAt, Formula.eval]
    exact and_congr (ihf k env1 env2 h1 h2) (ihg k env1 env2 h1 h2)
  | ex f ih =>
    simp only [liftFormAt, Formula.eval]
    refine exists_congr fun w => ih (k + 1) (extendEnv w env1) (extendEnv w env2) ?_ ?_
    · intro ⟨iv, hi⟩ hlt
      dsimp only at hlt
      cases iv with
      | zero => rfl
      | succ iv' => exact h1 ⟨iv', by omega⟩ (by dsimp only; omega)
    · intro ⟨iv, hi⟩ hge
      dsimp only at hge
      cases iv with
      | zero => omega
      | succ iv' => exact h2 ⟨iv', by omega⟩ (by dsimp only; omega)

private theorem eval_liftFormAt0 {d : Nat} (φ : Formula d) (y : Nat) (env : Fin (d + 1) → Nat) :
    (liftFormAt 0 φ).eval (extendEnv y env) ↔ φ.eval env :=
  eval_liftFormAt 0 φ (extendEnv y env) env (fun _ h => by omega) (fun _ _ => rfl)

private def lowerVar1Term {d : Nat} : Term (d + 2) → Option (Term (d + 1))
  | .zero => some .zero
  | .var ⟨0, _⟩ => some (.var ⟨0, by omega⟩)
  | .var ⟨1, _⟩ => none
  | .var ⟨i + 2, hi⟩ => some (.var ⟨i + 1, by omega⟩)
  | .succ t => (lowerVar1Term t).map .succ
  | .add a b => match lowerVar1Term a, lowerVar1Term b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b => match lowerVar1Term a, lowerVar1Term b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

private theorem eval_lowerVar1Term {d : Nat} (t : Term (d + 2)) (t' : Term (d + 1))
    (h : lowerVar1Term t = some t') (y2 y1 : Nat) (env : Fin (d + 1) → Nat) :
    t'.eval (extendEnv y2 env) = t.eval (extendEnv y2 (extendEnv y1 env)) := by
  induction t generalizing t' with
  | zero => cases h; rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => cases h; rfl
    | 1 => cases h
    | iv' + 2 => cases h; rfl
  | succ a ih =>
    simp only [lowerVar1Term, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    simp [Term.eval, ih a' ha']
  | add a b iha ihb =>
    simp only [lowerVar1Term] at h
    cases ha' : lowerVar1Term a with
    | none => rw [ha'] at h; cases h
    | some a' =>
      cases hb' : lowerVar1Term b with
      | none => rw [ha', hb'] at h; cases h
      | some b' => rw [ha', hb'] at h; cases h; simp [Term.eval, iha a' ha', ihb b' hb']
  | mul a b iha ihb =>
    simp only [lowerVar1Term] at h
    cases ha' : lowerVar1Term a with
    | none => rw [ha'] at h; cases h
    | some a' =>
      cases hb' : lowerVar1Term b with
      | none => rw [ha', hb'] at h; cases h
      | some b' => rw [ha', hb'] at h; cases h; simp [Term.eval, iha a' ha', ihb b' hb']

private def substVarAtTerm (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) : Term (d + 2) → Term (d + 1)
  | .zero => .zero
  | .var ⟨i, hi⟩ =>
    if h1 : i < k then .var ⟨i, by omega⟩
    else if h2 : i = k then t
    else .var ⟨i - 1, by omega⟩
  | .succ a => .succ (substVarAtTerm k hk t a)
  | .add a b => .add (substVarAtTerm k hk t a) (substVarAtTerm k hk t b)
  | .mul a b => .mul (substVarAtTerm k hk t a) (substVarAtTerm k hk t b)

private theorem eval_substVarAtTerm (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) (a : Term (d + 2))
    (env1 : Fin (d + 3) → Nat) (env2 : Fin (d + 2) → Nat)
    (hlt : ∀ i : Fin (d + 3), (h : i.val < k) → env1 i = env2 ⟨i.val, by omega⟩)
    (heq : env1 ⟨k, by omega⟩ = t.eval env2)
    (hgt : ∀ i : Fin (d + 3), (h : k < i.val) → env1 i = env2 ⟨i.val - 1, by have := i.isLt; omega⟩) :
    (substVarAtTerm k hk t a).eval env2 = a.eval env1 := by
  induction a with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    simp only [substVarAtTerm]
    split
    · rename_i h1; exact (hlt ⟨iv, hi⟩ h1).symm
    · rename_i h1
      split
      · rename_i h2; subst h2; exact heq.symm
      · rename_i h2
        exact (hgt ⟨iv, hi⟩ (by dsimp only; omega)).symm
  | succ a ih => simp [substVarAtTerm, Term.eval, ih]
  | add a b iha ihb => simp [substVarAtTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substVarAtTerm, Term.eval, iha, ihb]

private def substVarAtForm (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) : Formula (d + 2) → Formula (d + 1)
  | .eq a b => .eq (substVarAtTerm k hk t a) (substVarAtTerm k hk t b)
  | .not f => .not (substVarAtForm k hk t f)
  | .and f g => .and (substVarAtForm k hk t f) (substVarAtForm k hk t g)
  | .ex f => .ex (substVarAtForm (k + 1) (by omega) (liftTermAt 0 t) f)

private theorem eval_substVarAtForm (k : Nat) {d : Nat} (hk : k ≤ d + 2) (t : Term (d + 1)) (φ : Formula (d + 2))
    (env1 : Fin (d + 3) → Nat) (env2 : Fin (d + 2) → Nat)
    (hlt : ∀ i : Fin (d + 3), (h : i.val < k) → env1 i = env2 ⟨i.val, by omega⟩)
    (heq : env1 ⟨k, by omega⟩ = t.eval env2)
    (hgt : ∀ i : Fin (d + 3), (h : k < i.val) → env1 i = env2 ⟨i.val - 1, by have := i.isLt; omega⟩) :
    (substVarAtForm k hk t φ).eval env2 ↔ φ.eval env1 := by
  match φ with
  | .eq a b =>
    simp only [substVarAtForm, Formula.eval,
      eval_substVarAtTerm k hk t a env1 env2 hlt heq hgt,
      eval_substVarAtTerm k hk t b env1 env2 hlt heq hgt]
  | .not f =>
    simp only [substVarAtForm, Formula.eval]
    exact not_congr (eval_substVarAtForm k hk t f env1 env2 hlt heq hgt)
  | .and f g =>
    simp only [substVarAtForm, Formula.eval]
    exact and_congr (eval_substVarAtForm k hk t f env1 env2 hlt heq hgt)
                    (eval_substVarAtForm k hk t g env1 env2 hlt heq hgt)
  | .ex f =>
    simp only [substVarAtForm, Formula.eval]
    refine exists_congr fun w =>
      eval_substVarAtForm (k + 1) (by omega) (liftTermAt 0 t) f (extendEnv w env1) (extendEnv w env2) ?_ ?_ ?_
    · intro ⟨iv, hi⟩ h1
      dsimp only at h1
      cases iv with
      | zero => rfl
      | succ iv' => exact hlt ⟨iv', by omega⟩ (by dsimp only; omega)
    · have hl : (liftTermAt 0 t).eval (extendEnv w env2) = t.eval env2 :=
        eval_liftTermAt 0 t (extendEnv w env2) env2 (fun _ h0 => by omega) (fun _ _ => rfl)
      rw [hl]; exact heq
    · intro ⟨iv, hi⟩ h1
      dsimp only at h1
      cases iv with
      | zero => omega
      | succ iv' =>
        have hgt' := hgt ⟨iv', by omega⟩ (by dsimp only; omega)
        have hidx : iv' + 1 - 1 = (iv' - 1) + 1 := by omega
        change env1 ⟨iv', by omega⟩ = extendEnv w env2 ⟨iv' + 1 - 1, by omega⟩
        rw [hgt']
        have : (⟨iv' + 1 - 1, by omega⟩ : Fin (d + 3)) = ⟨(iv' - 1) + 1, by omega⟩ := Fin.ext hidx
        rw [this]; rfl

private theorem eval_substVar1Form {d : Nat} (b' : Term (d + 1)) (g : Formula (d + 2))
    (y2 : Nat) (env : Fin (d + 1) → Nat) :
    (substVarAtForm 1 (by omega) b' g).eval (extendEnv y2 env) ↔
    g.eval (extendEnv y2 (extendEnv (b'.eval (extendEnv y2 env)) env)) :=
  eval_substVarAtForm 1 (by omega) b' g (extendEnv y2 (extendEnv (b'.eval (extendEnv y2 env)) env)) (extendEnv y2 env)
    (fun ⟨iv, hi⟩ hlt => by dsimp only at hlt; cases iv with | zero => rfl | succ _ => omega)
    rfl
    (fun ⟨iv, hi⟩ hgt => by
      dsimp only at hgt
      match iv with
      | 0 | 1 => omega
      | iv' + 2 => rfl)

/-- Match `var 1 = b` or `b = var 1` where `var 1` does not occur in `b`. -/
private def matchVar1Eq {d : Nat} : Formula (d + 2) → Option (Term (d + 1))
  | .eq (.var ⟨1, _⟩) b => lowerVar1Term b
  | .eq b (.var ⟨1, _⟩) => lowerVar1Term b
  | _ => none

private theorem matchVar1Eq_sound {d : Nat} (f : Formula (d + 2)) (b' : Term (d + 1))
    (h : matchVar1Eq f = some b') (y2 y1 : Nat) (env : Fin (d + 1) → Nat) :
    f.eval (extendEnv y2 (extendEnv y1 env)) ↔ y1 = b'.eval (extendEnv y2 env) := by
  cases f with
  | not _ | and _ _ | ex _ => cases h
  | eq a b =>
    cases a with
    | var i =>
      rcases i with ⟨iv, hi⟩
      match iv with
      | 1 =>
        simp only [matchVar1Eq] at h
        simp only [Formula.eval, Term.eval, extendEnv]
        rw [eval_lowerVar1Term b b' h y2 y1 env]
      | 0 | _ + 2 =>
        cases b with
        | var j =>
          rcases j with ⟨jv, hj⟩
          match jv with
          | 1 =>
            simp only [matchVar1Eq] at h
            simp only [Formula.eval, Term.eval, extendEnv]
            rw [eval_lowerVar1Term _ b' h y2 y1 env, eq_comm]; rfl
          | 0 | _ + 2 => cases h
        | _ => cases h
    | _ =>
      cases b with
      | var j =>
        rcases j with ⟨jv, hj⟩
        match jv with
        | 1 =>
          simp only [matchVar1Eq] at h
          simp only [Formula.eval, Term.eval, extendEnv]
          rw [eval_lowerVar1Term _ b' h y2 y1 env, eq_comm]; rfl
        | 0 | _ + 2 => cases h
      | _ => cases h

/-- Try to eliminate `var 1` (`y1`) in `∃y1 ∃y2. (P ∧ Q)` when `P` or `Q` is `var 1 = b` (or `b = var 1`)
    with `var 1` not occurring in `b`. -/
private def elimVar1And {d : Nat} (f g : Formula (d + 2)) : Option (Formula (d + 1)) :=
  match matchVar1Eq f with
  | some b' => some (substVarAtForm 1 (by omega) b' g)
  | none =>
    match matchVar1Eq g with
    | some b' => some (substVarAtForm 1 (by omega) b' f)
    | none => none

private theorem elimVar1And_sound {d : Nat} (f g : Formula (d + 2)) (res : Formula (d + 1))
    (h : elimVar1And f g = some res) (env : Fin (d + 1) → Nat) :
    (Formula.ex res).eval env ↔ (Formula.ex (.ex (.and f g))).eval env := by
  unfold elimVar1And at h
  cases hf : matchVar1Eq f with
  | some b' =>
    rw [hf] at h; cases h
    simp only [Formula.eval]
    constructor
    · rintro ⟨y2, hsub⟩
      set y1 := b'.eval (extendEnv y2 env)
      exact ⟨y1, y2, (matchVar1Eq_sound f b' hf y2 y1 env).mpr rfl, (eval_substVar1Form b' g y2 env).mp hsub⟩
    · rintro ⟨y1, y2, hf', hg'⟩
      have hy1 : y1 = b'.eval (extendEnv y2 env) := (matchVar1Eq_sound f b' hf y2 y1 env).mp hf'
      refine ⟨y2, (eval_substVar1Form b' g y2 env).mpr ?_⟩
      rw [← hy1]; exact hg'
  | none =>
    rw [hf] at h
    cases hg : matchVar1Eq g with
    | none => rw [hg] at h; cases h
    | some b' =>
      rw [hg] at h; cases h
      simp only [Formula.eval]
      constructor
      · rintro ⟨y2, hsub⟩
        set y1 := b'.eval (extendEnv y2 env)
        exact ⟨y1, y2, (eval_substVar1Form b' f y2 env).mp hsub, (matchVar1Eq_sound g b' hg y2 y1 env).mpr rfl⟩
      · rintro ⟨y1, y2, hf', hg'⟩
        have hy1 : y1 = b'.eval (extendEnv y2 env) := (matchVar1Eq_sound g b' hg y2 y1 env).mp hg'
        refine ⟨y2, (eval_substVar1Form b' f y2 env).mpr ?_⟩
        rw [← hy1]; exact hf'

/-- Upgraded fuel-bounded structural formula simplifier (0 `WellFounded.fix`):
    applies additive cancellation, `1 = p*q` / `0 = p+q` splitting,
    `∃y. ¬(a = b) → ⊤`, `¬(0 = p*q) → ¬(0 = p) ∧ ¬(0 = q)`, prenexing `∃` out of `∧`
    (AFTER simplifying children so `∃y. ¬EQ → ⊤` fires first!), and `var 1` elimination. -/
private def rewriteF2 : Nat → {d : Nat} → Formula d → Formula d
  | 0, _, φ => φ
  | _ + 1, _, .eq a b => splitSimpleEq a b
  | _ + 1, _, .not (.eq .zero (.mul p q)) =>
    .and (.not (.eq .zero p)) (.not (.eq .zero q))
  | _ + 1, _, .not (.eq (.mul p q) .zero) =>
    .and (.not (.eq p .zero)) (.not (.eq q .zero))
  | fuel + 1, _, .not f => .not (rewriteF2 fuel f)
  | fuel + 1, _, .and f g =>
    match rewriteF2 fuel f, rewriteF2 fuel g with
    | .ex f', g' => .ex (.and f' (liftFormAt 0 g'))
    | f', .ex g' => .ex (.and (liftFormAt 0 f') g')
    | f', g' => .and f' g'
  | _ + 1, _, .ex (.not (.eq a b)) =>
    if exNotEqAlwaysTrue a b then .eq .zero .zero
    else .ex (.not (splitSimpleEq a b))
  | fuel + 1, _, .ex (.ex (.and f g)) =>
    match elimVar1And f g with
    | some res => .ex (rewriteF2 fuel res)
    | none => .ex (.ex (.and (rewriteF2 fuel f) (rewriteF2 fuel g)))
  | fuel + 1, _, .ex f => .ex (rewriteF2 fuel f)

private theorem eval_rewriteF2 (fuel : Nat) {d : Nat} (φ : Formula d) (env : Fin (d + 1) → Nat) :
    (rewriteF2 fuel φ).eval env ↔ φ.eval env := by
  induction fuel generalizing d φ with
  | zero => rfl
  | succ fuel ih =>
    match φ with
    | .eq a b => exact eval_splitSimpleEq a b env
    | .not (.eq .zero (.mul p q)) =>
      simp only [rewriteF2, Formula.eval, Term.eval]
      constructor
      · intro ⟨hp, hq⟩ h; rcases Nat.mul_eq_zero.mp h.symm with h1 | h2
        · exact hp h1.symm
        · exact hq h2.symm
      · intro h; exact ⟨fun hp => h (by rw [← hp, Nat.zero_mul]), fun hq => h (by rw [← hq, Nat.mul_zero])⟩
    | .not (.eq (.mul p q) .zero) =>
      simp only [rewriteF2, Formula.eval, Term.eval]
      constructor
      · intro ⟨hp, hq⟩ h; rcases Nat.mul_eq_zero.mp h with h1 | h2
        · exact hp h1
        · exact hq h2
      · intro h; exact ⟨fun hp => h (by rw [hp, Nat.zero_mul]), fun hq => h (by rw [hq, Nat.mul_zero])⟩
    | .not (.eq .zero .zero) | .not (.eq .zero (.var _)) | .not (.eq .zero (.succ _)) | .not (.eq .zero (.add _ _))
    | .not (.eq (.var _) _) | .not (.eq (.succ _) _) | .not (.eq (.add _ _) _)
    | .not (.eq (.mul _ _) (.var _)) | .not (.eq (.mul _ _) (.succ _)) | .not (.eq (.mul _ _) (.add _ _)) | .not (.eq (.mul _ _) (.mul _ _))
    | .not (.not _) | .not (.and _ _) | .not (.ex _) =>
      exact not_congr (ih _ env)
    | .and f g =>
      simp only [rewriteF2]
      have ihf := ih f env
      have ihg := ih g env
      cases hf : rewriteF2 fuel f <;> cases hg : rewriteF2 fuel g <;>
        rw [hf] at ihf <;> rw [hg] at ihg <;>
        simp only [Formula.eval] at ihf ihg ⊢
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ((eval_liftFormAt0 _ y env).mp h1), ihg.mp ⟨y, h2⟩⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihg.mpr h2
          exact ⟨y, (eval_liftFormAt0 _ y env).mpr (ihf.mpr h1), hy⟩
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ((eval_liftFormAt0 _ y env).mp h1), ihg.mp ⟨y, h2⟩⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihg.mpr h2
          exact ⟨y, (eval_liftFormAt0 _ y env).mpr (ihf.mpr h1), hy⟩
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · exact and_congr ihf ihg
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ((eval_liftFormAt0 _ y env).mp h1), ihg.mp ⟨y, h2⟩⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihg.mpr h2
          exact ⟨y, (eval_liftFormAt0 _ y env).mpr (ihf.mpr h1), hy⟩
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, hy, (eval_liftFormAt0 _ y env).mpr (ihg.mpr h2)⟩
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, hy, (eval_liftFormAt0 _ y env).mpr (ihg.mpr h2)⟩
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, hy, (eval_liftFormAt0 _ y env).mpr (ihg.mpr h2)⟩
      · constructor
        · rintro ⟨y, h1, h2⟩; exact ⟨ihf.mp ⟨y, h1⟩, ihg.mp ((eval_liftFormAt0 _ y env).mp h2)⟩
        · rintro ⟨h1, h2⟩; obtain ⟨y, hy⟩ := ihf.mpr h1
          exact ⟨y, hy, (eval_liftFormAt0 _ y env).mpr (ihg.mpr h2)⟩
    | .ex (.not (.eq a b)) =>
      simp only [rewriteF2]
      split
      · rename_i ht
        simp only [Formula.eval, Term.eval, true_iff]
        exact exNotEqAlwaysTrue_sound a b ht env
      · simp only [Formula.eval]
        exact exists_congr (fun y => not_congr (eval_splitSimpleEq a b (extendEnv y env)))
    | .ex (.ex (.and f g)) =>
      simp only [rewriteF2]
      cases he : elimVar1And f g with
      | some res =>
        have h1 : (Formula.ex (rewriteF2 fuel res)).eval env ↔ (Formula.ex res).eval env :=
          exists_congr (fun y => ih res (extendEnv y env))
        exact h1.trans (elimVar1And_sound f g res he env)
      | none =>
        simp only [Formula.eval]
        exact exists_congr (fun y1 => exists_congr (fun y2 =>
          and_congr (ih f (extendEnv y2 (extendEnv y1 env))) (ih g (extendEnv y2 (extendEnv y1 env)))))
    | .ex (.eq _ _) | .ex (.not (.not _)) | .ex (.not (.and _ _)) | .ex (.not (.ex _))
    | .ex (.and _ _)
    | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _)) =>
      simp only [rewriteF2, Formula.eval]
      exact exists_congr (fun y => ih _ (extendEnv y env))

private def simplifyF2 (φ : Formula 0) : Formula 0 :=
  simplifyF 8 (rewriteF2 6 (simplifyF 8 (rewriteF2 6 (simplifyF 8 φ))))

private theorem simplifyF2_eval (φ : Formula 0) (m : Nat) :
    Sat (simplifyF2 φ) m ↔ Sat φ m := by
  unfold simplifyF2 Sat
  rw [simplifyF_eval, eval_rewriteF2, simplifyF_eval, eval_rewriteF2, simplifyF_eval]

/-- Round 14 decider:
    1. `¬∃y1. ¬∃y2. (¬(a1 = b1) ∧ ¬(a2 = b2))`: if `a1 ≠ b1` and `a2 ≠ b2` each have
       nonzero `y2`-coeff (`triHasNonZeroCoeff`), returns `.witness 0`.
    2. `∃y1. ¬∃y2. ¬∃y3. a = b` and `¬∃y1. ¬∃y2. ¬∃y3. a = b` linear-in-`(y2, y3)` same-sign divergence. -/
private def verdictRound14 : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.and (.not (.eq a1 b1)) (.not (.eq a2 b2)))))) =>
    if (triSub (termToTriPoly a1) (termToTriPoly b1)).any bivNoNatSol &&
       (triSub (termToTriPoly a2) (termToTriPoly b2)).any bivNoNatSol then .witness 0
    else .unknown
  | _ => .unknown

private theorem poly_trim_ne_nil_of_mem_nz (p : Poly) (c : Int) (hm : c ∈ p) (hcz : c ≠ 0) :
    Poly.trim p ≠ [] := by
  induction p with
  | nil => cases hm
  | cons a as ih =>
    intro htr; simp only [Poly.trim] at htr
    rcases List.mem_cons.mp hm with rfl | hmem
    · cases h1 : Poly.trim as with
      | nil =>
        rw [h1] at htr
        have hbf : (c == 0) = false := beq_eq_false_iff_ne.mpr hcz
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at htr; cases htr
      | cons _ _ => rw [h1] at htr; cases htr
    · have hne := ih hmem
      cases h1 : Poly.trim as with
      | nil => exact hne h1
      | cons _ _ => rw [h1] at htr; cases htr

private theorem verdictRound14_sound (φ : Formula 0) : (verdictRound14 φ).Holds φ := by
  cases φ with
  | not f =>
    cases f with
    | ex g =>
      cases g with
      | not h =>
        cases h with
        | ex i =>
          cases i with
          | and p q =>
            cases p with
            | not p1 =>
              cases p1 with
              | eq a1 b1 =>
                cases q with
                | not q1 =>
                  cases q1 with
                  | eq a2 b2 =>
                    simp only [verdictRound14]
                    split
                    · rename_i hc
                      simp only [Bool.and_eq_true, List.any_eq_true] at hc
                      obtain ⟨⟨c1, hc1m, hc1n⟩, ⟨c2, hc2m, hc2n⟩⟩ := hc
                      intro ⟨y1, hno⟩
                      set d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
                      set d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
                      set p1 := d1.map (fun b => BivPoly.eval b 0 (y1 : Int))
                      set p2 := d2.map (fun b => BivPoly.eval b 0 (y1 : Int))
                      have hne1 : Poly.trim p1 ≠ [] :=
                        poly_trim_ne_nil_of_mem_nz p1 _ (List.mem_map_of_mem hc1m) (bivNoNatSol_sound c1 hc1n 0 y1)
                      have hne2 : Poly.trim p2 ≠ [] :=
                        poly_trim_ne_nil_of_mem_nz p2 _ (List.mem_map_of_mem hc2m) (bivNoNatSol_sound c2 hc2n 0 y1)
                      have htr1 := Poly.trim_isTrimmedNonEmpty p1 hne1
                      have htr2 := Poly.trim_isTrimmedNonEmpty p2 hne2
                      set w := max (Poly.bound (Poly.trim p1)) (Poly.bound (Poly.trim p2)) + 1
                      have hev : ∀ (d : TriPoly) (z : Int), Poly.eval (d.map (fun b => BivPoly.eval b 0 (y1 : Int))) z = triEval d 0 (y1 : Int) z := by
                        intro d z; induction d with
                        | nil => rfl
                        | cons b bs ih => simp only [List.map_cons, Poly.eval, triEval, ih]
                      refine hno ⟨w, ?_, ?_⟩
                      · intro heq
                        have hnz := Poly.eval_ne_zero_above_bound (Poly.trim p1) htr1 w (by omega)
                        rw [Poly.eval_trim, hev] at hnz
                        have hz : triEval d1 ((0 : Nat) : Int) (y1 : Int) (w : Int) = 0 := by
                          simp only [d1, triEval_sub, eval_termToTriPoly]; rw [heq]; exact Int.sub_self _
                        exact hnz hz
                      · intro heq
                        have hnz := Poly.eval_ne_zero_above_bound (Poly.trim p2) htr2 w (by omega)
                        rw [Poly.eval_trim, hev] at hnz
                        have hz : triEval d2 ((0 : Nat) : Int) (y1 : Int) (w : Int) = 0 := by
                          simp only [d2, triEval_sub, eval_termToTriPoly]; rw [heq]; exact Int.sub_self _
                        exact hnz hz
                    · trivial
                  | _ => trivial
                | _ => trivial
              | _ => trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

/-! ## Round 15: Even-Coeff Linear Solver (`∃¬∃EQ`, `∃¬∃∃EQ`), Fixed-`(x,y1)` Poly/Quad-Sandwich Witnesses (`¬∃∃EQ`, `∃¬∃EQ`, `∃¬∃∃EQ`) -/

private def bivAlwaysEven (p : BivPoly) : Bool :=
  ([0, 1] : List Nat).all fun rx =>
  ([0, 1] : List Nat).all fun r1 =>
    BivPoly.eval p (rx : Int) (r1 : Int) % 2 == 0

private theorem bivAlwaysEven_sound (p : BivPoly) (h : bivAlwaysEven p = true) (x y1 : Nat) :
    BivPoly.eval p (x : Int) (y1 : Int) % 2 = 0 := by
  unfold bivAlwaysEven at h
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at h
  have hcongr := biv_eval_mod_congr p 2 (x : Int) ((x % 2 : Nat) : Int) (y1 : Int) ((y1 % 2 : Nat) : Int)
    (by push_cast; exact (Int.emod_emod (x : Int) 2).symm)
    (by push_cast; exact (Int.emod_emod (y1 : Int) 2).symm)
  rw [hcongr]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y1 % 2 = 0 ∨ y1 % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx, hy]; exact h 0 (Or.inl rfl) 0 (Or.inl rfl)
  · rw [hx, hy]; exact h 0 (Or.inl rfl) 1 (Or.inr rfl)
  · rw [hx, hy]; exact h 1 (Or.inr rfl) 0 (Or.inl rfl)
  · rw [hx, hy]; exact h 1 (Or.inr rfl) 1 (Or.inr rfl)

/-- Check if `∃ w : Nat, triEval diff x y1 w = 0` via `c1 = ±2` with `c0` always even and `±c0 ≥ 0`,
    OR via `c1 = ±1` with `±c0 ≥ 0`. -/
private def triLinear1Or2SolExists (diff : TriPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => bivIsZero c0
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then false
    else if bivIsZero c0 then true
    else
      match bivAsConst c1 with
      | some 1 => (BivPoly.neg c0).all Poly.allNonNeg
      | some (-1) => c0.all Poly.allNonNeg
      | some 2 => (BivPoly.neg c0).all Poly.allNonNeg && bivAlwaysEven c0
      | some (-2) => c0.all Poly.allNonNeg && bivAlwaysEven c0
      | _ => false

private theorem triLinear1Or2SolExists_sound (diff : TriPoly) (h : triLinear1Or2SolExists diff = true)
    (x y1 : Nat) : ∃ w : Nat, triEval diff (x : Int) (y1 : Int) (w : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [triLinear1Or2SolExists] at h
    exact ⟨0, by simp [triEval, bivIsZero_sound c0 h]⟩
  | c0 :: c1 :: rest =>
    simp only [triLinear1Or2SolExists] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ w : Int, triEval rest (x : Int) (y1 : Int) w = 0 :=
        fun w => triIsZero_sound rest hrest (x : Int) (y1 : Int) w
      split at h
      · rename_i hc0; exact ⟨0, by simp [triEval, bivIsZero_sound c0 hc0]⟩
      · cases hc1 : bivAsConst c1 with
        | none => rw [hc1] at h; cases h
        | some s =>
          rw [hc1] at h
          have hc1ev := bivAsConst_sound c1 s hc1 (x : Int) (y1 : Int)
          match s with
          | 1 =>
            have hnn := biv_eval_nonneg_of_all _ h x y1
            rw [BivPoly.eval_neg] at hnn
            refine ⟨(-BivPoly.eval c0 (x : Int) (y1 : Int)).toNat, ?_⟩
            have hto : (((-BivPoly.eval c0 (x : Int) (y1 : Int)).toNat : Nat) : Int) =
                -BivPoly.eval c0 (x : Int) (y1 : Int) := Int.toNat_of_nonneg hnn
            simp only [triEval, hrest0, mul_zero, add_zero, hc1ev, hto]; ring
          | -1 =>
            have hnn := biv_eval_nonneg_of_all _ h x y1
            refine ⟨(BivPoly.eval c0 (x : Int) (y1 : Int)).toNat, ?_⟩
            have hto : (((BivPoly.eval c0 (x : Int) (y1 : Int)).toNat : Nat) : Int) =
                BivPoly.eval c0 (x : Int) (y1 : Int) := Int.toNat_of_nonneg hnn
            simp only [triEval, hrest0, mul_zero, add_zero, hc1ev, hto]; ring
          | 2 =>
            simp only [Bool.and_eq_true] at h
            have hnn := biv_eval_nonneg_of_all _ h.1 x y1
            rw [BivPoly.eval_neg] at hnn
            have hev := bivAlwaysEven_sound c0 h.2 x y1
            refine ⟨((-BivPoly.eval c0 (x : Int) (y1 : Int)) / 2).toNat, ?_⟩
            have hto : ((((-BivPoly.eval c0 (x : Int) (y1 : Int)) / 2).toNat : Nat) : Int) =
                (-BivPoly.eval c0 (x : Int) (y1 : Int)) / 2 := Int.toNat_of_nonneg (by omega)
            simp only [triEval, hrest0, mul_zero, add_zero, hc1ev, hto]; omega
          | -2 =>
            simp only [Bool.and_eq_true] at h
            have hnn := biv_eval_nonneg_of_all _ h.1 x y1
            have hev := bivAlwaysEven_sound c0 h.2 x y1
            refine ⟨((BivPoly.eval c0 (x : Int) (y1 : Int)) / 2).toNat, ?_⟩
            have hto : ((((BivPoly.eval c0 (x : Int) (y1 : Int)) / 2).toNat : Nat) : Int) =
                (BivPoly.eval c0 (x : Int) (y1 : Int)) / 2 := Int.toNat_of_nonneg (by omega)
            simp only [triEval, hrest0, mul_zero, add_zero, hc1ev, hto]; omega
          | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc (_ + 2) => cases h

/-- Transpose a `BivPoly` (`BivPoly.eval (bivTranspose d) y x = BivPoly.eval d x y`). -/
private def bivTranspose (d : BivPoly) : BivPoly :=
  let rec go : Nat → BivPoly → BivPoly
    | _, [] => []
    | j, p :: ps =>
      let rec addMonoms : Nat → Poly → BivPoly → BivPoly
        | _, [], acc => acc
        | i, c :: cs, acc =>
          let term : BivPoly := (List.replicate i ([] : Poly)) ++ [List.replicate j (0 : Int) ++ [c]]
          addMonoms (i + 1) cs (BivPoly.add acc term)
      BivPoly.add (addMonoms 0 p []) (go (j + 1) ps)
  go 0 d

private theorem eval_poly_replicate_zero (j : Nat) (c : Int) (y : Int) :
    Poly.eval (List.replicate j (0 : Int) ++ [c]) y = c * y ^ j := by
  induction j with
  | zero => simp [Poly.eval]
  | succ j ih => simp only [List.replicate_succ, List.cons_append, Poly.eval, ih, pow_succ]; ring

private theorem eval_biv_replicate_nil (i : Nat) (q : Poly) (y x : Int) :
    BivPoly.eval (List.replicate i ([] : Poly) ++ [q]) y x = Poly.eval q y * x ^ i := by
  induction i with
  | zero => simp [BivPoly.eval]
  | succ i ih => simp only [List.replicate_succ, List.cons_append, BivPoly.eval, Poly.eval, ih, pow_succ]; ring

private theorem eval_bivTranspose_addMonoms (j i : Nat) (p : Poly) (acc : BivPoly) (x y : Int) :
    BivPoly.eval (bivTranspose.go.addMonoms j i p acc) y x =
    BivPoly.eval acc y x + Poly.eval p x * x ^ i * y ^ j := by
  induction p generalizing i acc with
  | nil => simp [bivTranspose.go.addMonoms, Poly.eval]
  | cons c cs ih =>
    simp only [bivTranspose.go.addMonoms, ih, BivPoly.eval_add, eval_biv_replicate_nil,
      eval_poly_replicate_zero, Poly.eval, pow_succ]; ring

private theorem eval_bivTranspose_go (j : Nat) (d : BivPoly) (x y : Int) :
    BivPoly.eval (bivTranspose.go j d) y x = BivPoly.eval d x y * y ^ j := by
  induction d generalizing j with
  | nil => simp [bivTranspose.go, BivPoly.eval]
  | cons p ps ih =>
    simp only [bivTranspose.go, BivPoly.eval_add, eval_bivTranspose_addMonoms,
      BivPoly.eval, pow_zero, mul_one, ih, pow_succ]; ring

private theorem eval_bivTranspose (d : BivPoly) (x y : Int) :
    BivPoly.eval (bivTranspose d) y x = BivPoly.eval d x y := by
  unfold bivTranspose; rw [eval_bivTranspose_go]; simp

/-- Check if `BivPoly` `d` has no `(u, v) ∈ Nat^2` root via `bivQuadUpperBoundU` in either var. -/
private def bivQuadUnsat (d : BivPoly) : Bool :=
  (match bivQuadUpperBoundU d with
   | some u0 => (List.range u0).all (fun u => polyNoNatRoot (bivEvalX (u : Int) d))
   | none => false) ||
  (let dt := bivTranspose d
   match bivQuadUpperBoundU dt with
   | some v0 => (List.range v0).all (fun v => polyNoNatRoot (bivEvalX (v : Int) dt))
   | none => false)

private theorem bivQuadUnsat_sound (d : BivPoly) (h : bivQuadUnsat d = true) (u v : Nat) :
    BivPoly.eval d (u : Int) (v : Int) ≠ 0 := by
  intro hz
  unfold bivQuadUnsat at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · cases hb : bivQuadUpperBoundU d with
    | none => rw [hb] at h1; cases h1
    | some u0 =>
      rw [hb] at h1; dsimp only at h1
      simp only [List.all_eq_true, List.mem_range] at h1
      by_cases hlt : u < u0
      · have hnr := polyNoNatRoot_sound _ (h1 u hlt) v
        rw [eval_bivEvalX] at hnr; exact hnr hz
      · exact bivQuadUpperBoundU_sound d u0 hb u v (by omega) hz
  · dsimp only at h2
    set dt := bivTranspose d
    cases hb : bivQuadUpperBoundU dt with
    | none => rw [hb] at h2; cases h2
    | some v0 =>
      rw [hb] at h2; dsimp only at h2
      simp only [List.all_eq_true, List.mem_range] at h2
      have hzt : BivPoly.eval dt (v : Int) (u : Int) = 0 := by rw [eval_bivTranspose]; exact hz
      by_cases hlt : v < v0
      · have hnr := polyNoNatRoot_sound _ (h2 v hlt) u
        rw [eval_bivEvalX] at hnr; exact hnr hzt
      · exact bivQuadUpperBoundU_sound dt v0 hb v u (by omega) hzt

/-- Evaluate `Term 2` into a `Poly` in `var 0` with `var 2 := x` and `var 1 := y1`. -/
private def term2ToPolyAt (x y1 : Nat) : Term 2 → Poly
  | .zero => []
  | .var ⟨0, _⟩ => [0, 1]
  | .var ⟨1, _⟩ => [(y1 : Int)]
  | .var ⟨2, _⟩ => [(x : Int)]
  | .succ t => Poly.add (term2ToPolyAt x y1 t) [1]
  | .add a b => Poly.add (term2ToPolyAt x y1 a) (term2ToPolyAt x y1 b)
  | .mul a b => Poly.mul (term2ToPolyAt x y1 a) (term2ToPolyAt x y1 b)

private theorem eval_term2ToPolyAt (x y1 : Nat) (t : Term 2) (y2 : Nat) :
    Poly.eval (term2ToPolyAt x y1 t) (y2 : Int) =
    (t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => simp [term2ToPolyAt, Poly.eval, Term.eval, extendEnv]
    | 1 => simp [term2ToPolyAt, Poly.eval, Term.eval, extendEnv]
    | 2 => simp [term2ToPolyAt, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [term2ToPolyAt, Poly.eval_add, Poly.eval, Term.eval, ih]
  | add a b iha ihb => simp [term2ToPolyAt, Poly.eval_add, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [term2ToPolyAt, Poly.eval_mul, Term.eval, iha, ihb]

private def lin2Cands : List (Term 2) :=
  [ .zero, .succ .zero, .var ⟨1, by omega⟩, .var ⟨2, by omega⟩,
    .add (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) ]

/-- Round 15 decider:
    - `∃¬∃EQ`: `triLinear1Or2SolExists` (+ `0/≥1` split on `x`) → `.unsat`,
      plus fixed `(x, y1) ∈ (0..5)×(0..7)` `polyNoNatRoot` → `.witness x`
    - `¬∃∃EQ`: fixed `x ∈ 0..12` `bivQuadUnsat` → `.witness x`
    - `∃¬∃∃EQ`: `triLinear1Or2SolExists` after subst `y2 := c` or `y3 := c` → `.unsat`,
      plus fixed `(x, y1) ∈ (0..5)×(0..5)` (`bivStrongUnsat || bivQuadUnsat`) → `.witness x` -/
private def r15ExNotEx (a b : Term 2) : Verdict :=
  if triLinear1Or2SolExists (triSub (termToTriPoly a) (termToTriPoly b)) then .unsat
  else if triLinear1Or2SolExists (triSub (termToTriPoly (zeroVarAtTerm 2 a)) (termToTriPoly (zeroVarAtTerm 2 b))) &&
          triLinear1Or2SolExists (triSub (termToTriPoly (shiftVarAtTerm 2 a)) (termToTriPoly (shiftVarAtTerm 2 b))) then .unsat
  else
    match findNatOpt 5 (fun x =>
      (findNatOpt 7 (fun y1 =>
        polyNoNatRoot (Poly.sub (term2ToPolyAt x y1 a) (term2ToPolyAt x y1 b)))).isSome) with
    | some x => .witness x
    | none => .unknown

private theorem r15ExNotEx_sound (a b : Term 2) :
    (r15ExNotEx a b).Holds (.ex (.not (.ex (.eq a b)))) := by
  unfold r15ExNotEx
  split
  · rename_i h1; intro x ⟨y1, hno⟩
    obtain ⟨y2, hy2⟩ := triLinear1Or2SolExists_sound _ h1 x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
    exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · split
    · rename_i _ h2
      simp only [Bool.and_eq_true] at h2
      intro x ⟨y1, hno⟩
      cases x with
      | zero =>
        obtain ⟨y2, hy2⟩ := triLinear1Or2SolExists_sound _ h2.1 0 y1
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at hy2
        have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      | succ x' =>
        obtain ⟨y2, hy2⟩ := triLinear1Or2SolExists_sound _ h2.2 x' y1
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_shiftVarAtTerm, eval_shiftVarAtTerm,
          shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend] at hy2
        have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
    · split
      · rename_i x hf
        have hx := findNatOpt_sound _ _ hf
        simp only [Option.isSome_iff_exists] at hx
        obtain ⟨y1, hy1⟩ := hx
        have hnr := findNatOpt_sound _ _ hy1
        refine ⟨y1, fun ⟨y2, heq⟩ => ?_⟩
        have hne := polyNoNatRoot_sound _ hnr y2
        rw [Poly.eval_sub, eval_term2ToPolyAt, eval_term2ToPolyAt] at hne
        exact hne (by simp only [Formula.eval] at heq; rw [heq]; exact Int.sub_self _)
      · trivial

private def r15ExNotExEx (a b : Term 3) : Verdict :=
  if lin2Cands.any (fun c =>
      triLinear1Or2SolExists (triSub (termToTriPoly (substTermAt 1 (by omega) c a))
                                     (termToTriPoly (substTermAt 1 (by omega) c b)))) ||
     lin2Cands.any (fun c =>
      triLinear1Or2SolExists (triSub (termToTriPoly (subst0T c a))
                                     (termToTriPoly (subst0T c b)))) then .unsat
  else
    match findNatOpt 5 (fun x =>
      (findNatOpt 5 (fun y1 =>
        let d := BivPoly.sub (termToBivPolyAt (extendEnv y1 (fun _ => x)) a)
                             (termToBivPolyAt (extendEnv y1 (fun _ => x)) b)
        bivStrongUnsat d || bivQuadUnsat d)).isSome) with
    | some x => .witness x
    | none => .unknown

private theorem r15ExNotExEx_sound (a b : Term 3) :
    (r15ExNotExEx a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  unfold r15ExNotExEx
  split
  · rename_i hor
    simp only [Bool.or_eq_true, List.any_eq_true] at hor
    intro x ⟨y1, hno⟩
    rcases hor with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · obtain ⟨y3, hy3⟩ := triLinear1Or2SolExists_sound _ hc x y1
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
        eval_substTermAt, eval_substTermAt] at hy3
      set y2 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
      have hinv : Size15New.insEnv (d := 2) 1 (by omega) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
          extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
      rw [hinv] at hy3
      exact hno ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
    · obtain ⟨y2, hy2⟩ := triLinear1Or2SolExists_sound _ hc x y1
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
        eval_subst0T, eval_subst0T] at hy2
      exact hno ⟨y2, c.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
        Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · split
    · rename_i x hf
      have hx := findNatOpt_sound _ _ hf
      simp only [Option.isSome_iff_exists] at hx
      obtain ⟨y1, hy1⟩ := hx
      have hcond := findNatOpt_sound _ _ hy1
      refine ⟨y1, fun ⟨y2, y3, heq⟩ => ?_⟩
      have hz : BivPoly.eval (BivPoly.sub (termToBivPolyAt (extendEnv y1 (fun _ => x)) a)
          (termToBivPolyAt (extendEnv y1 (fun _ => x)) b)) (y2 : Int) (y3 : Int) = 0 := by
        rw [BivPoly.eval_sub, eval_termToBivPolyAt, eval_termToBivPolyAt]
        simp only [Formula.eval] at heq; rw [heq]; exact Int.sub_self _
      rcases (Bool.or_eq_true _ _).mp hcond with hs | hq
      · exact bivStrongUnsat_sound _ hs y2 y3 hz
      · exact bivQuadUnsat_sound _ hq y2 y3 hz
    · trivial

private def r15NotExEx (a b : Term 2) : Verdict :=
  match findNatOpt 13 (fun x =>
    bivQuadUnsat (BivPoly.sub (termToBivPolyAt (fun _ => x) a)
                              (termToBivPolyAt (fun _ => x) b))) with
  | some x => .witness x
  | none => .unknown

private theorem r15NotExEx_sound (a b : Term 2) :
    (r15NotExEx a b).Holds (.not (.ex (.ex (.eq a b)))) := by
  unfold r15NotExEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, heq⟩
    have hne := bivQuadUnsat_sound _ hx y1 y2
    rw [BivPoly.eval_sub, eval_termToBivPolyAt, eval_termToBivPolyAt] at hne
    exact hne (by simp only [Formula.eval] at heq; rw [heq]; exact Int.sub_self _)
  · trivial

private def verdictRound15 : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) => r15ExNotEx a b
  | .ex (.not (.ex (.ex (.eq a b)))) => r15ExNotExEx a b
  | .not (.ex (.ex (.eq a b))) => r15NotExEx a b
  | _ => .unknown

private theorem verdictRound15_sound (φ : Formula 0) : (verdictRound15 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.eq a b))) => exact r15ExNotEx_sound a b
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r15ExNotExEx_sound a b
  | .not (.ex (.ex (.eq a b))) => exact r15NotExEx_sound a b
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

/-! ## Round 16: `∃¬∃¬∃EQ` / `¬∃¬∃¬∃EQ` Parametric Instantiation & Linear Same-Sign, `¬∃∃∃EQ` Fixed-`x` Div/Pos, `¬∃∃EQ` Pre-Shift Monom-Div -/

/-- Substitute `var 3 := numeral x` into a `Term 3`, yielding a `Term 2` in `(y1, y2, y3)`. -/
private def substVar3Nat (x : Nat) : Term 3 → Term 2
  | .zero => .zero
  | .var ⟨0, _⟩ => .var ⟨0, by decide⟩
  | .var ⟨1, _⟩ => .var ⟨1, by decide⟩
  | .var ⟨2, _⟩ => .var ⟨2, by decide⟩
  | .var ⟨3, _⟩ => addSuccs x .zero
  | .succ t => .succ (substVar3Nat x t)
  | .add a b => .add (substVar3Nat x a) (substVar3Nat x b)
  | .mul a b => .mul (substVar3Nat x a) (substVar3Nat x b)

private theorem eval_substVar3Nat (x : Nat) (t : Term 3) (y1 y2 y3 : Nat) :
    (substVar3Nat x t).eval (extendEnv y3 (extendEnv y2 (fun _ => y1))) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 => rfl
    | 3 => simp [substVar3Nat, eval_addSuccs, Term.eval, extendEnv]
  | succ t ih => simp [substVar3Nat, Term.eval, ih]
  | add a b iha ihb => simp [substVar3Nat, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substVar3Nat, Term.eval, iha, ihb]

/-- Candidate `y2(x, y1)` terms (`Term 2` not mentioning `var 0` = `y3`) for instantiating `y2` in `∃y1 ∀y2 ∃y3. a = b`. -/
private def y2InstCands : List (Term 2) :=
  [ .zero, .succ .zero, .succ (.succ .zero),
    .succ (.var ⟨2, by decide⟩), .succ (.succ (.var ⟨2, by decide⟩)),
    .succ (.var ⟨1, by decide⟩), .succ (.succ (.var ⟨1, by decide⟩)),
    .succ (.add (.var ⟨2, by decide⟩) (.var ⟨1, by decide⟩)) ]

/-- Candidate `y2(y1)` terms (`Term 1` not mentioning `var 0` = `y3`) for `¬∃¬∃¬∃EQ` at fixed `x`. -/
private def y2InstCands1 : List (Term 1) :=
  [ .zero, .succ .zero, .succ (.succ .zero),
    .var ⟨1, by decide⟩, .succ (.var ⟨1, by decide⟩), .succ (.succ (.var ⟨1, by decide⟩)) ]

private def r16ExNotExNotEx (a b : Term 3) : Verdict :=
  if y2InstCands.any (fun c =>
      let a' := substTermAt 1 (by decide) c a
      let b' := substTermAt 1 (by decide) c b
      exExEqAlwaysFalse a' b' || triDivUnsat (triSub (termToTriPoly a') (termToTriPoly b'))) then .unsat
  else .unknown

private theorem r16ExNotExNotEx_sound (a b : Term 3) :
    (r16ExNotExNotEx a b).Holds (.ex (.not (.ex (.not (.ex (.eq a b)))))) := by
  unfold r16ExNotExNotEx
  split
  · rename_i hany
    simp only [List.any_eq_true] at hany
    obtain ⟨c, hcmem, hc⟩ := hany
    intro x ⟨y1, hno⟩
    set y2 := c.eval (extendEnv 0 (extendEnv y1 (fun _ : Fin 1 => x)))
    refine hno ⟨y2, fun ⟨y3, heq⟩ => ?_⟩
    have hce : c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) = y2 := by
      simp only [y2InstCands, List.mem_cons, List.not_mem_nil, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) (c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))))
        (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      rw [hce]; funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rcases (Bool.or_eq_true _ _).mp hc with hpos | hdiv
    · have hne := exExEqAlwaysFalse_sound _ _ hpos x y1 y3
      rw [eval_substTermAt, eval_substTermAt, hinv] at hne
      exact hne heq
    · have hne := triDivUnsat_sound _ hdiv x y1 y3
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt, hinv] at hne
      exact hne (by simp only [Formula.eval] at heq; rw [heq]; exact Int.sub_self _)
  · trivial

private def r16NotExNotExNotEx (a b : Term 3) : Verdict :=
  match findNatOpt 5 (fun x =>
    let ax := substVar3Nat x a
    let bx := substVar3Nat x b
    y2InstCands1.any fun c =>
      let a' := substTermAt 1 (by decide) c ax
      let b' := substTermAt 1 (by decide) c bx
      bivEqAlwaysFalse a' b' || bivDivUnsat (BivPoly.sub a'.toBivPoly b'.toBivPoly) ||
      bivQuadUnsat (BivPoly.sub a'.toBivPoly b'.toBivPoly)) with
  | some x => .witness x
  | none => .unknown

private theorem r16NotExNotExNotEx_sound (a b : Term 3) :
    (r16NotExNotExNotEx a b).Holds (.not (.ex (.not (.ex (.not (.ex (.eq a b))))))) := by
  unfold r16NotExNotExNotEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [List.any_eq_true] at hx
    obtain ⟨c, hcmem, hc⟩ := hx
    intro ⟨y1, hno⟩
    set y2 := c.eval (extendEnv 0 (fun _ : Fin 1 => y1))
    refine hno ⟨y2, fun ⟨y3, heq⟩ => ?_⟩
    have hce : c.eval (extendEnv y3 (fun _ : Fin 1 => y1)) = y2 := by
      simp only [y2InstCands1, List.mem_cons, List.not_mem_nil, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hinv : Size15New.insEnv (d := 1) 1 (by decide) (c.eval (extendEnv y3 (fun _ : Fin 1 => y1)))
        (extendEnv y3 (fun _ : Fin 1 => y1)) =
        extendEnv y3 (extendEnv y2 (fun _ : Fin 1 => y1)) := by
      rw [hce]; funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl
    have heqx : (substVar3Nat x a).eval (extendEnv y3 (extendEnv y2 (fun _ => y1))) =
                (substVar3Nat x b).eval (extendEnv y3 (extendEnv y2 (fun _ => y1))) := by
      rw [eval_substVar3Nat, eval_substVar3Nat]; exact heq
    simp only [Bool.or_eq_true] at hc
    rcases hc with (hpos | hdiv) | hquad
    · have hne := bivEqAlwaysFalse_sound _ _ hpos y1 y3
      rw [eval_substTermAt, eval_substTermAt, hinv] at hne
      exact hne heqx
    · have hne := bivDivUnsat_sound _ hdiv y1 y3
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_substTermAt, eval_substTermAt, hinv] at hne
      exact hne (by rw [heqx]; exact Int.sub_self _)
    · have hne := bivQuadUnsat_sound _ hquad y1 y3
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
        eval_substTermAt, eval_substTermAt, hinv] at hne
      exact hne (by rw [heqx]; exact Int.sub_self _)
  · trivial

private def r16NotExExEx (a b : Term 3) : Verdict :=
  match findNatOpt 5 (fun x =>
    let ax := substVar3Nat x a
    let bx := substVar3Nat x b
    exExEqAlwaysFalse ax bx || triDivUnsat (triSub (termToTriPoly ax) (termToTriPoly bx))) with
  | some x => .witness x
  | none => .unknown

private theorem r16NotExExEx_sound (a b : Term 3) :
    (r16NotExExEx a b).Holds (.not (.ex (.ex (.ex (.eq a b))))) := by
  unfold r16NotExExEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, y3, heq⟩
    have heqx : (substVar3Nat x a).eval (extendEnv y3 (extendEnv y2 (fun _ => y1))) =
                (substVar3Nat x b).eval (extendEnv y3 (extendEnv y2 (fun _ => y1))) := by
      rw [eval_substVar3Nat, eval_substVar3Nat]; exact heq
    rcases (Bool.or_eq_true _ _).mp hx with hpos | hdiv
    · exact exExEqAlwaysFalse_sound _ _ hpos y1 y2 y3 heqx
    · have hne := triDivUnsat_sound _ hdiv y1 y2 y3
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hne
      exact hne (by rw [heqx]; exact Int.sub_self _)
  · trivial

/-- Pre-shift monomial-division linear solver for `BivPoly` (`∃ y : Nat, diff(x, y) = 0` for all `x ≥ B`):
    divides `c0` by `x^i` FIRST, then checks `polyNonNegFrom B R` for `B ∈ 0..4`. -/
private def polyDivXPowR2 : Nat → Poly → Option Poly
  | 0, p => some p
  | _, [] => some []
  | k + 1, c :: cs => if c == 0 then polyDivXPowR2 k cs else none

private theorem eval_polyDivXPowR2 (k : Nat) (p q : Poly) (h : polyDivXPowR2 k p = some q) (x : Int) :
    Poly.eval p x = x ^ k * Poly.eval q x := by
  induction k generalizing p q with
  | zero => cases h; simp
  | succ k ih =>
    cases p with
    | nil => cases h; simp [Poly.eval]
    | cons c cs =>
      simp only [polyDivXPowR2] at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        have hcs := ih cs q h; simp only [Poly.eval, hcs, pow_succ]; ring
      · cases h

private def polyExtractUnitMonomR2 : Poly → Option (Nat × Int)
  | [] => none
  | c :: cs =>
    if c == 0 then (polyExtractUnitMonomR2 cs).map (fun (i, s) => (i + 1, s))
    else if (c == 1 || c == -1) && Poly.trim cs == [] then some (0, c)
    else none

private theorem eval_polyExtractUnitMonomR2 (p : Poly) (i : Nat) (s : Int)
    (h : polyExtractUnitMonomR2 p = some (i, s)) (x : Int) :
    (s = 1 ∨ s = -1) ∧ Poly.eval p x = s * x ^ i := by
  induction p generalizing i s with
  | nil => cases h
  | cons c cs ih =>
    simp only [polyExtractUnitMonomR2] at h
    split at h
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', s'⟩, h', heq⟩ := h
      injection heq with hi hs; subst hi; subst hs
      have ⟨hs1, hcs⟩ := ih i' s' h'
      exact ⟨hs1, by simp only [Poly.eval, hcs, pow_succ]; ring⟩
    · split at h
      · rename_i _ hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        injection h with hp; injection hp with hi hs; subst hi; subst hs
        have hcs0 : Poly.eval cs x = 0 := by rw [← Poly.eval_trim, hcond.2]; rfl
        exact ⟨hcond.1, by simp only [Poly.eval, hcs0, pow_zero]; omega⟩
      · cases h

private def bivLinSolFromB (diff : BivPoly) : Option Nat :=
  match diff with
  | [] => some 0
  | [c0] => if Poly.trim c0 == [] then some 0 else none
  | c0 :: c1 :: rest =>
    if !bivIsZero rest then none
    else if Poly.trim c0 == [] then some 0
    else
      match polyExtractUnitMonomR2 c1 with
      | none => none
      | some (i, s) =>
        match polyDivXPowR2 i c0 with
        | none => none
        | some q =>
          let r := if s == 1 then Poly.neg q else q
          findNatOpt 5 (fun B => polyNonNegFrom B r)

private theorem bivLinSolFromB_sound (diff : BivPoly) (B : Nat) (h : bivLinSolFromB diff = some B)
    (x : Nat) (hx : B ≤ x) : ∃ y : Nat, BivPoly.eval diff (x : Int) (y : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [bivLinSolFromB] at h
    split at h
    · rename_i hc0; simp only [beq_iff_eq] at hc0
      have h0 : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, hc0]; rfl
      exact ⟨0, by simp [BivPoly.eval, h0]⟩
    · cases h
  | c0 :: c1 :: rest =>
    simp only [bivLinSolFromB] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ y : Int, BivPoly.eval rest (x : Int) y = 0 :=
        fun y => bivIsZero_sound rest hrest (x : Int) y
      split at h
      · rename_i hc0; simp only [beq_iff_eq] at hc0
        have h0 : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, hc0]; rfl
        exact ⟨0, by simp [BivPoly.eval, h0]⟩
      · cases hm : polyExtractUnitMonomR2 c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : polyDivXPowR2 i c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have hnn_b := findNatOpt_sound _ _ h
            set r := if s == 1 then Poly.neg q else q
            have hrnn := polyNonNegFrom_sound B r hnn_b x hx
            have ⟨hs1, hc1⟩ := eval_polyExtractUnitMonomR2 c1 i s hm (x : Int)
            have hc0 := eval_polyDivXPowR2 i c0 q hd (x : Int)
            refine ⟨(Poly.eval r (x : Int)).toNat, ?_⟩
            have hto : ((Poly.eval r (x : Int)).toNat : Int) = Poly.eval r (x : Int) :=
              Int.toNat_of_nonneg hrnn
            simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hto, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : Poly.eval r (x : Int) = -Poly.eval q (x : Int) := by simp [r, Poly.eval_neg]
              rw [hr_eq]; ring
            · have hr_eq : Poly.eval r (x : Int) = Poly.eval q (x : Int) := by simp [r]
              rw [hr_eq]; ring

private def r16NotExEx (a b : Term 2) : Verdict :=
  let v1 : Term 1 := .var ⟨1, by decide⟩
  let cands : List (Term 1) :=
    [ .zero, .succ .zero, .succ (.succ .zero),
      v1, .succ v1, .succ (.succ v1), .succ (.succ (.succ v1)), .succ (.succ (.succ (.succ v1))),
      .add v1 v1, .succ (.add v1 v1), .succ (.succ (.add v1 v1)),
      .mul v1 v1, .succ (.mul v1 v1), .succ (.succ (.mul v1 v1)),
      .succ (.mul v1 (.succ v1)) ]
  match findFirstOpt (fun c =>
      bivLinSolFromB (BivPoly.sub (substTermAt 1 (by decide) c a).toBivPoly
                                  (substTermAt 1 (by decide) c b).toBivPoly)) cands with
  | some 0 => .unsat
  | some (B + 1) => .allLe B
  | none =>
    match findFirstOpt (fun c =>
        bivLinSolFromB (BivPoly.sub (subst0T c a).toBivPoly (subst0T c b).toBivPoly)) cands with
    | some 0 => .unsat
    | some (B + 1) => .allLe B
    | none => .unknown

private theorem r16NotExEx_sound (a b : Term 2) :
    (r16NotExEx a b).Holds (.not (.ex (.ex (.eq a b)))) := by
  unfold r16NotExEx
  dsimp only
  split
  · rename_i h0
    obtain ⟨c, _, hc⟩ := findFirstOpt_sound _ _ h0
    intro x hno
    obtain ⟨y2, hy2⟩ := bivLinSolFromB_sound _ 0 hc x (Nat.zero_le x)
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_substTermAt, eval_substTermAt] at hy2
    set y1 := c.eval (extendEnv y2 (fun _ : Fin 1 => x))
    have hinv : Size15New.insEnv (d := 1) 1 (by decide) y1 (extendEnv y2 (fun _ : Fin 1 => x)) =
        extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl
    rw [hinv] at hy2
    exact hno ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · rename_i B hB
    obtain ⟨c, _, hc⟩ := findFirstOpt_sound _ _ hB
    intro x hno; by_contra hgt
    obtain ⟨y2, hy2⟩ := bivLinSolFromB_sound _ (B + 1) hc x (by omega)
    rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_substTermAt, eval_substTermAt] at hy2
    set y1 := c.eval (extendEnv y2 (fun _ : Fin 1 => x))
    have hinv : Size15New.insEnv (d := 1) 1 (by decide) y1 (extendEnv y2 (fun _ : Fin 1 => x)) =
        extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl
    rw [hinv] at hy2
    exact hno ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · split
    · rename_i _ h0
      obtain ⟨c, _, hc⟩ := findFirstOpt_sound _ _ h0
      intro x hno
      obtain ⟨y1, hy1⟩ := bivLinSolFromB_sound _ 0 hc x (Nat.zero_le x)
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_subst0T, eval_subst0T] at hy1
      exact hno ⟨y1, c.eval (extendEnv y1 (fun _ : Fin 1 => x)), Int.ofNat.inj (Int.sub_eq_zero.mp hy1)⟩
    · rename_i _ B hB
      obtain ⟨c, _, hc⟩ := findFirstOpt_sound _ _ hB
      intro x hno; by_contra hgt
      obtain ⟨y1, hy1⟩ := bivLinSolFromB_sound _ (B + 1) hc x (by omega)
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, eval_subst0T, eval_subst0T] at hy1
      exact hno ⟨y1, c.eval (extendEnv y1 (fun _ : Fin 1 => x)), Int.ofNat.inj (Int.sub_eq_zero.mp hy1)⟩
    · trivial

private def verdictRound16 : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => r16ExNotExNotEx a b
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) => r16NotExNotExNotEx a b
  | .not (.ex (.ex (.ex (.eq a b)))) => r16NotExExEx a b
  | .not (.ex (.ex (.eq a b))) => r16NotExEx a b
  | _ => .unknown

private theorem verdictRound16_sound (φ : Formula 0) : (verdictRound16 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.ex (.eq a b))))) => exact r16ExNotExNotEx_sound a b
  | .not (.ex (.not (.ex (.not (.ex (.eq a b)))))) => exact r16NotExNotExNotEx_sound a b
  | .not (.ex (.ex (.ex (.eq a b)))) => exact r16NotExExEx_sound a b
  | .not (.ex (.ex (.eq a b))) => exact r16NotExEx_sound a b
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _)))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.eq _ _)))) | .not (.ex (.not (.ex (.and _ _)))) | .not (.ex (.not (.ex (.ex _))))
  | .not (.ex (.not (.ex (.not (.eq _ _))))) | .not (.ex (.not (.ex (.not (.not _))))) | .not (.ex (.not (.ex (.not (.and _ _)))))
  | .not (.ex (.not (.ex (.not (.ex (.not _)))))) | .not (.ex (.not (.ex (.not (.ex (.and _ _)))))) | .not (.ex (.not (.ex (.not (.ex (.ex _))))))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.and _ _)))) | .not (.ex (.ex (.ex (.ex _)))) =>
    trivial

/-! ## Round 17: Monomial-Div `∃¬∃EQ` & `y1`-Split `∃¬∃∃EQ`, `∃¬∃∃¬∃EQ` Witness, `∃(¬EQ∧EQ)` Witness, `∃¬∃(EQ∧∃EQ)` Forced-`y2` Witness -/

private def bivDivMonomR2 : Nat → Nat → BivPoly → Option BivPoly
  | _, 0, [] => some []
  | i, 0, p :: ps =>
      match polyDivXPowR2 i p, bivDivMonomR2 i 0 ps with
      | some p', some ps' => some (p' :: ps')
      | _, _ => none
  | _, _ + 1, [] => some []
  | i, j + 1, p :: ps =>
      if Poly.trim p == [] then bivDivMonomR2 i j ps else none

private theorem eval_bivDivMonomR2 (i j : Nat) (p q : BivPoly) (h : bivDivMonomR2 i j p = some q)
    (x y : Int) : BivPoly.eval p x y = x ^ i * y ^ j * BivPoly.eval q x y := by
  induction j generalizing p q with
  | zero =>
    induction p generalizing q with
    | nil => cases h; simp [BivPoly.eval]
    | cons a as ihp =>
      simp only [bivDivMonomR2] at h
      cases ha' : polyDivXPowR2 i a with
      | none => rw [ha'] at h; cases h
      | some a' =>
        cases has' : bivDivMonomR2 i 0 as with
        | none => rw [ha', has'] at h; cases h
        | some as' =>
          rw [ha', has'] at h; cases h
          have h1 := eval_polyDivXPowR2 i a a' ha' x
          have h2 := ihp as' has'
          simp only [BivPoly.eval, h1, h2, pow_zero, mul_one]; ring
  | succ j ih =>
    cases p with
    | nil => cases h; simp [BivPoly.eval]
    | cons a as =>
      simp only [bivDivMonomR2] at h
      split at h
      · rename_i ha; simp only [beq_iff_eq] at ha
        have ha0 : Poly.eval a x = 0 := by rw [← Poly.eval_trim, ha]; rfl
        have h2 := ih as q h
        simp only [BivPoly.eval, ha0, h2, pow_succ]; ring
      · cases h

private def bivExtractUnitMonomR2 : BivPoly → Option (Nat × Nat × Int)
  | [] => none
  | p :: ps =>
    if Poly.trim p == [] then
      (bivExtractUnitMonomR2 ps).map (fun (i, j, s) => (i, j + 1, s))
    else if bivIsZero ps then
      (polyExtractUnitMonomR2 p).map (fun (i, s) => (i, 0, s))
    else none

private theorem eval_bivExtractUnitMonomR2 (p : BivPoly) (i j : Nat) (s : Int)
    (h : bivExtractUnitMonomR2 p = some (i, j, s)) (x y : Int) :
    (s = 1 ∨ s = -1) ∧ BivPoly.eval p x y = s * x ^ i * y ^ j := by
  induction p generalizing i j s with
  | nil => cases h
  | cons a as ih =>
    simp only [bivExtractUnitMonomR2] at h
    split at h
    · rename_i ha; simp only [beq_iff_eq] at ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', j', s'⟩, h', heq⟩ := h
      injection heq with hi hrest; injection hrest with hj hs; subst hi; subst hj; subst hs
      have ha0 : Poly.eval a x = 0 := by rw [← Poly.eval_trim, ha]; rfl
      have ⟨hs1, has⟩ := ih i' j' s' h'
      exact ⟨hs1, by simp only [BivPoly.eval, ha0, has, pow_succ]; ring⟩
    · split at h
      · rename_i _ hall
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨i', s'⟩, h', heq⟩ := h
        injection heq with hi hrest; injection hrest with hj hs; subst hi; subst hj; subst hs
        have ⟨hs1, ha⟩ := eval_polyExtractUnitMonomR2 a i' s' h' x
        have has0 := bivIsZero_sound as hall x y
        exact ⟨hs1, by simp only [BivPoly.eval, ha, has0, pow_zero]; ring⟩
      · cases h

private def triMonomLinSolExists (diff : TriPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => bivIsZero c0
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then false
    else if bivIsZero c0 then true
    else
      match bivExtractUnitMonomR2 c1 with
      | none => false
      | some (i, j, s) =>
        match bivDivMonomR2 i j c0 with
        | none => false
        | some q =>
          let r := if s == 1 then BivPoly.neg q else q
          r.all Poly.allNonNeg

private theorem triMonomLinSolExists_sound (diff : TriPoly) (h : triMonomLinSolExists diff = true)
    (x y1 : Nat) : ∃ w : Nat, triEval diff (x : Int) (y1 : Int) (w : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] => simp only [triMonomLinSolExists] at h; exact ⟨0, by simp [triEval, bivIsZero_sound c0 h]⟩
  | c0 :: c1 :: rest =>
    simp only [triMonomLinSolExists] at h
    split at h
    · cases h
    · rename_i hrest
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
      have hrest0 : ∀ w : Int, triEval rest (x : Int) (y1 : Int) w = 0 :=
        fun w => triIsZero_sound rest hrest (x : Int) (y1 : Int) w
      split at h
      · rename_i hc0; exact ⟨0, by simp [triEval, bivIsZero_sound c0 hc0]⟩
      · cases hm : bivExtractUnitMonomR2 c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, j, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : bivDivMonomR2 i j c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_bivExtractUnitMonomR2 c1 i j s hm (x : Int) (y1 : Int)
            have hc0 := eval_bivDivMonomR2 i j c0 q hd (x : Int) (y1 : Int)
            set r := if s == 1 then BivPoly.neg q else q
            have hrnn := biv_eval_nonneg_of_all r h x y1
            refine ⟨(BivPoly.eval r (x : Int) (y1 : Int)).toNat, ?_⟩
            have hto : ((BivPoly.eval r (x : Int) (y1 : Int)).toNat : Int) = BivPoly.eval r (x : Int) (y1 : Int) :=
              Int.toNat_of_nonneg hrnn
            simp only [triEval, hrest0, mul_zero, add_zero, hto, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : BivPoly.eval r (x : Int) (y1 : Int) = -BivPoly.eval q (x : Int) (y1 : Int) := by
                simp [r, BivPoly.eval_neg]
              rw [hr_eq]; ring
            · have hr_eq : BivPoly.eval r (x : Int) (y1 : Int) = BivPoly.eval q (x : Int) (y1 : Int) := by simp [r]
              rw [hr_eq]; ring

private def r17ExNotEx (a b : Term 2) : Verdict :=
  let chk := fun (p q : Term 2) => triMonomLinSolExists (triSub (termToTriPoly p) (termToTriPoly q))
  if chk a b ||
     (chk (zeroVarAtTerm 2 a) (zeroVarAtTerm 2 b) && chk (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b)) ||
     (chk (zeroVarAtTerm 1 a) (zeroVarAtTerm 1 b) && chk (shiftVarAtTerm 1 a) (shiftVarAtTerm 1 b))
  then .unsat else .unknown

private theorem r17ExNotEx_sound (a b : Term 2) :
    (r17ExNotEx a b).Holds (.ex (.not (.ex (.eq a b)))) := by
  unfold r17ExNotEx
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y1, hno⟩
    rcases h with (h1 | ⟨hx0, hxs⟩) | ⟨hy0, hys⟩
    · obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ h1 x y1
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
      exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
    · cases x with
      | zero =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hx0 0 y1
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at hy2
        have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      | succ x' =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hxs x' y1
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_shiftVarAtTerm, eval_shiftVarAtTerm,
          shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend] at hy2
        have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
    · cases y1 with
      | zero =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hy0 x 0
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      | succ y1' =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hys x y1'
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_shiftVarAtTerm, eval_shiftVarAtTerm,
          shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

private def hasMonomEx2 (a b : Term 3) : Bool :=
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero),
      .var ⟨1, by decide⟩, .var ⟨2, by decide⟩,
      .succ (.var ⟨1, by decide⟩), .succ (.var ⟨2, by decide⟩),
      .add (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩) ]
  cands.any (fun c =>
    triMonomLinSolExists (triSub (termToTriPoly (substTermAt 1 (by decide) c a))
                                 (termToTriPoly (substTermAt 1 (by decide) c b)))) ||
  cands.any (fun c =>
    triMonomLinSolExists (triSub (termToTriPoly (subst0T c a))
                                 (termToTriPoly (subst0T c b))))

private theorem hasMonomEx2_sound (a b : Term 3) (h : hasMonomEx2 a b = true) (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold hasMonomEx2 at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
  · obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hc x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
    set y2 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv] at hy3
    exact ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hc x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
    exact ⟨y2, c.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
      Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩

private def r17ExNotExEx (a b : Term 3) : Verdict :=
  if hasMonomEx2 (zeroVarAtTerm 2 a) (zeroVarAtTerm 2 b) &&
     hasMonomEx2 (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b) then .unsat
  else .unknown

private theorem r17ExNotExEx_sound (a b : Term 3) :
    (r17ExNotExEx a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  unfold r17ExNotExEx
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    intro x ⟨y1, hno⟩
    cases y1 with
    | zero =>
      obtain ⟨y2, y3, heq⟩ := hasMonomEx2_sound _ _ h.1 x 0
      rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
        zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at heq
      exact hno ⟨y2, y3, heq⟩
    | succ y1' =>
      obtain ⟨y2, y3, heq⟩ := hasMonomEx2_sound _ _ h.2 x y1'
      rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
        shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at heq
      exact hno ⟨y2, y3, heq⟩
  · trivial

/-- `∃y1 ∀y2 ∀y3 ∃y4. a = b`: fixed `(x, y1) ∈ (0..3)×(0..3)` `triMonomLinSolExists` in `y4` → `.witness x`. -/
private def r17ExNotExExNotEx (a b : Term 4) : Verdict :=
  match findNatOpt 3 (fun x =>
    (findNatOpt 3 (fun y1 =>
      triMonomLinSolExists (triSub (termToTriPolyAt (extendEnv y1 (fun _ => x)) a)
                                   (termToTriPolyAt (extendEnv y1 (fun _ => x)) b)))).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r17ExNotExExNotEx_sound (a b : Term 4) :
    (r17ExNotExExNotEx a b).Holds (.ex (.not (.ex (.ex (.not (.ex (.eq a b))))))) := by
  unfold r17ExNotExExNotEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y1, hy1⟩ := hx
    have hl := findNatOpt_sound _ _ hy1
    refine ⟨y1, fun ⟨y2, y3, hno⟩ => ?_⟩
    obtain ⟨y4, hy4⟩ := triMonomLinSolExists_sound _ hl y2 y3
    rw [triEval_sub, eval_termToTriPolyAt, eval_termToTriPolyAt] at hy4
    exact hno ⟨y4, Int.ofNat.inj (Int.sub_eq_zero.mp hy4)⟩
  · trivial

/-- Small witness search `(x, y1) ∈ (0..17)×(0..17)` for `∃y1. (¬(a = b) ∧ c = d)`. -/
private def r17ExNotEqAndEq (a b c d : Term 1) : Verdict :=
  match findNatOpt 17 (fun x =>
    (findNatOpt 17 (fun y =>
      a.eval (extendEnv y (fun _ => x)) != b.eval (extendEnv y (fun _ => x)) &&
      c.eval (extendEnv y (fun _ => x)) == d.eval (extendEnv y (fun _ => x)))).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r17ExNotEqAndEq_sound (a b c d : Term 1) :
    (r17ExNotEqAndEq a b c d).Holds (.ex (.and (.not (.eq a b)) (.eq c d))) := by
  unfold r17ExNotEqAndEq
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y, hy⟩ := hx
    have hc := findNatOpt_sound _ _ hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    exact ⟨y, hc.1, hc.2⟩
  · trivial

/-- Extract unique Nat root `some v` of a linear univariate `Poly` `c0 + c1*y = 0` (`c1 = ±1`). -/
private def polyUniqueNatRoot (p : Poly) : Option Nat :=
  match Poly.trim p with
  | [c0, c1] =>
    if c1 == 1 && decide (c0 ≤ 0) then some (-c0).toNat
    else if c1 == -1 && decide (0 ≤ c0) then some c0.toNat
    else none
  | _ => none

private theorem polyUniqueNatRoot_sound (p : Poly) (v : Nat) (h : polyUniqueNatRoot p = some v)
    (y : Nat) (hz : Poly.eval p (y : Int) = 0) : y = v := by
  have htr : Poly.eval (Poly.trim p) (y : Int) = 0 := by rw [Poly.eval_trim]; exact hz
  unfold polyUniqueNatRoot at h
  cases ht : Poly.trim p with
  | nil => rw [ht] at h; cases h
  | cons c0 rest =>
    rw [ht] at h htr
    cases rest with
    | nil => cases h
    | cons c1 rest2 =>
      cases rest2 with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        simp only [Poly.eval] at htr
        split at h
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          cases h; rcases hc with ⟨rfl, hle⟩; omega
        · split at h
          · rename_i _ hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            cases h; rcases hc with ⟨rfl, hge⟩; omega
          · cases h

/-- Evaluate `Term 3` into a `Poly` in `var 0` (`y3`) with `(x, y1, y2)` fixed. -/
private def term3ToPolyAt (x y1 y2 : Nat) : Term 3 → Poly
  | .zero => []
  | .var ⟨0, _⟩ => [0, 1]
  | .var ⟨1, _⟩ => [(y2 : Int)]
  | .var ⟨2, _⟩ => [(y1 : Int)]
  | .var ⟨3, _⟩ => [(x : Int)]
  | .succ t => Poly.add (term3ToPolyAt x y1 y2 t) [1]
  | .add a b => Poly.add (term3ToPolyAt x y1 y2 a) (term3ToPolyAt x y1 y2 b)
  | .mul a b => Poly.mul (term3ToPolyAt x y1 y2 a) (term3ToPolyAt x y1 y2 b)

private theorem eval_term3ToPolyAt (x y1 y2 : Nat) (t : Term 3) (y3 : Nat) :
    Poly.eval (term3ToPolyAt x y1 y2 t) (y3 : Int) =
    (t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 | 3 => simp [term3ToPolyAt, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [term3ToPolyAt, Poly.eval_add, Poly.eval, Term.eval, ih]
  | add a b iha ihb => simp [term3ToPolyAt, Poly.eval_add, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [term3ToPolyAt, Poly.eval_mul, Term.eval, iha, ihb]

/-- `∃y1. ¬∃y2. (a1 = b1 ∧ ∃y3. a2 = b2)`: at fixed `(x, y1) ∈ (0..5)×(0..5)`, if `a1 = b1`
    either has `polyNoNatRoot` in `y2` OR forces `y2 = v` where `a2 = b2` has `polyNoNatRoot` in `y3` → `.witness x`. -/
private def r17ExNotExAndEx (a1 b1 : Term 2) (a2 b2 : Term 3) : Verdict :=
  match findNatOpt 5 (fun x =>
    (findNatOpt 5 (fun y1 =>
      let p1 := Poly.sub (term2ToPolyAt x y1 a1) (term2ToPolyAt x y1 b1)
      if polyNoNatRoot p1 then true
      else match polyUniqueNatRoot p1 with
        | some v => polyNoNatRoot (Poly.sub (term3ToPolyAt x y1 v a2) (term3ToPolyAt x y1 v b2))
        | none => false)).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r17ExNotExAndEx_sound (a1 b1 : Term 2) (a2 b2 : Term 3) :
    (r17ExNotExAndEx a1 b1 a2 b2).Holds (.ex (.not (.ex (.and (.eq a1 b1) (.ex (.eq a2 b2)))))) := by
  unfold r17ExNotExAndEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y1, hy1⟩ := hx
    have hcond := findNatOpt_sound _ _ hy1
    refine ⟨y1, fun ⟨y2, h1, y3, h2⟩ => ?_⟩
    set p1 := Poly.sub (term2ToPolyAt x y1 a1) (term2ToPolyAt x y1 b1)
    have hz1 : Poly.eval p1 (y2 : Int) = 0 := by
      simp only [p1, Poly.eval_sub, eval_term2ToPolyAt, Formula.eval] at h1 ⊢
      rw [h1]; exact Int.sub_self _
    split at hcond
    · rename_i hnr; exact polyNoNatRoot_sound p1 hnr y2 hz1
    · cases hu : polyUniqueNatRoot p1 with
      | none => rw [hu] at hcond; cases hcond
      | some v =>
        rw [hu] at hcond
        have hy2v : y2 = v := polyUniqueNatRoot_sound p1 v hu y2 hz1
        subst hy2v
        have hne := polyNoNatRoot_sound _ hcond y3
        rw [Poly.eval_sub, eval_term3ToPolyAt, eval_term3ToPolyAt] at hne
        exact hne (by simp only [Formula.eval] at h2; rw [h2]; exact Int.sub_self _)
  · trivial

private def verdictRound17 : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) => r17ExNotEx a b
  | .ex (.not (.ex (.ex (.eq a b)))) => r17ExNotExEx a b
  | .ex (.not (.ex (.ex (.not (.ex (.eq a b)))))) => r17ExNotExExNotEx a b
  | .ex (.and (.not (.eq a b)) (.eq c d)) => r17ExNotEqAndEq a b c d
  | .ex (.and (.eq c d) (.not (.eq a b))) => r17ExNotEqAndEq a b c d
  | .ex (.not (.ex (.and (.eq a1 b1) (.ex (.eq a2 b2))))) => r17ExNotExAndEx a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound17_sound (φ : Formula 0) : (verdictRound17 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.eq a b))) => exact r17ExNotEx_sound a b
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r17ExNotExEx_sound a b
  | .ex (.not (.ex (.ex (.not (.ex (.eq a b)))))) => exact r17ExNotExExNotEx_sound a b
  | .ex (.and (.not (.eq a b)) (.eq c d)) => exact r17ExNotEqAndEq_sound a b c d
  | .ex (.and (.eq c d) (.not (.eq a b))) =>
    have h := r17ExNotEqAndEq_sound a b c d
    simp only [verdictRound17]
    cases hv : r17ExNotEqAndEq a b c d with
    | witness x =>
      rw [hv] at h
      obtain ⟨y, h1, h2⟩ := h
      exact ⟨y, h2, h1⟩
    | unknown => trivial
    | unsat | constSat | allLe _ | notUnique _ =>
      unfold r17ExNotEqAndEq at hv; split at hv <;> cases hv
  | .ex (.not (.ex (.and (.eq a1 b1) (.ex (.eq a2 b2))))) => exact r17ExNotExAndEx_sound a1 b1 a2 b2
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.ex _)
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.and (.eq _ _) (.not (.not _))) | .ex (.and (.eq _ _) (.not (.and _ _))) | .ex (.and (.eq _ _) (.not (.ex _)))
  | .ex (.and (.not (.eq _ _)) (.not _)) | .ex (.and (.not (.eq _ _)) (.and _ _)) | .ex (.and (.not (.eq _ _)) (.ex _))
  | .ex (.and (.not (.not _)) _) | .ex (.and (.not (.and _ _)) _) | .ex (.and (.not (.ex _)) _)
  | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _)))
  | .ex (.not (.ex (.and (.not _) _))) | .ex (.not (.ex (.and (.and _ _) _))) | .ex (.not (.ex (.and (.ex _) _)))
  | .ex (.not (.ex (.and (.eq _ _) (.eq _ _)))) | .ex (.not (.ex (.and (.eq _ _) (.not _)))) | .ex (.not (.ex (.and (.eq _ _) (.and _ _))))
  | .ex (.not (.ex (.and (.eq _ _) (.ex (.not _))))) | .ex (.not (.ex (.and (.eq _ _) (.ex (.and _ _))))) | .ex (.not (.ex (.and (.eq _ _) (.ex (.ex _)))))
  | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.not (.ex (.ex (.not (.eq _ _))))) | .ex (.not (.ex (.ex (.not (.not _))))) | .ex (.not (.ex (.ex (.not (.and _ _)))))
  | .ex (.not (.ex (.ex (.not (.ex (.not _)))))) | .ex (.not (.ex (.ex (.not (.ex (.and _ _)))))) | .ex (.not (.ex (.ex (.not (.ex (.ex _)))))) =>
    trivial

/-! ## Round 18: `∃(¬EQ∧EQ)` Discriminant/SqFree, `∃∃¬∃∃EQ` Witness, `¬∃¬∃EQ` Instantiation, `¬∃EQ` Witness, `¬∃¬∃∃EQ` Fixed-`x` Witness -/

/-- Check if `p(x) = 0` has no `Nat` root with `a(x, y) ≠ b(x, y)` at fixed `y`. -/
private def r18FixedYNoSol (a b c d : Term 1) (y : Nat) : Bool :=
  let eqP := bivEvalY (y : Int) (BivPoly.sub c.toBivPoly d.toBivPoly)
  let neqP := bivEvalY (y : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)
  Poly.trim neqP == [] || polyNoNatRoot eqP ||
  (findNatOpt 5 fun x0 =>
    (polyPosFrom x0 eqP || polyPosFrom x0 (Poly.neg eqP)) &&
    (List.range x0).all fun x =>
      a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x)) ||
      c.eval (extendEnv y (fun _ => x)) != d.eval (extendEnv y (fun _ => x))).isSome

private theorem r18FixedYNoSol_sound (a b c d : Term 1) (y : Nat)
    (h : r18FixedYNoSol a b c d y = true) (x : Nat) :
    ¬ (a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) ∧
       c.eval (extendEnv y (fun _ => x)) = d.eval (extendEnv y (fun _ => x))) := by
  intro ⟨hne, heq⟩
  unfold r18FixedYNoSol at h
  simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
  have hcz : Poly.eval (bivEvalY (y : Int) (BivPoly.sub c.toBivPoly d.toBivPoly)) (x : Int) = 0 := by
    rw [eval_bivEvalY, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
  rcases h with (hneq0 | hnr) | ⟨x0, hx0⟩
  · have hnz : Poly.eval (bivEvalY (y : Int) (BivPoly.sub a.toBivPoly b.toBivPoly)) (x : Int) = 0 := by
      rw [← Poly.eval_trim, hneq0]; rfl
    rw [eval_bivEvalY, BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hnz
    exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp hnz))
  · exact polyNoNatRoot_sound _ hnr x hcz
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

/-- `∃y. (a ≠ b ∧ c = d)`: apply `bivQuadUpperBoundU` in `x` (`.allLe u0`) and in `y` (check `y < y0`),
    plus `bivNoNatSol`/`bivDivUnsat` on `c - d`. -/
private def r18ExNotEqAndEq (a b c d : Term 1) : Verdict :=
  let diff := BivPoly.sub c.toBivPoly d.toBivPoly
  if bivNoNatSol diff || bivDivUnsat diff then .unsat
  else match bivQuadUpperBoundU diff with
    | some 0 => .unsat
    | some u0 => .allLe u0
    | none =>
      let diffT := BivPoly.sub (termToBivPolyT c) (termToBivPolyT d)
      match bivQuadUpperBoundU diffT with
      | some y0 =>
        if (List.range y0).all (r18FixedYNoSol a b c d) then .unsat else .unknown
      | none => .unknown

private theorem r18ExNotEqAndEq_sound (a b c d : Term 1) :
    (r18ExNotEqAndEq a b c d).Holds (.ex (.and (.not (.eq a b)) (.eq c d))) := by
  unfold r18ExNotEqAndEq
  dsimp only
  split
  · rename_i h
    intro x ⟨y, _, heq⟩
    have hz : BivPoly.eval (BivPoly.sub c.toBivPoly d.toBivPoly) (x : Int) (y : Int) = 0 := by
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · exact bivNoNatSol_sound _ h1 x y hz
    · exact bivDivUnsat_sound _ h2 x y hz
  · cases hqx : bivQuadUpperBoundU (BivPoly.sub c.toBivPoly d.toBivPoly) with
    | some u0 =>
      cases u0 with
      | zero =>
        intro x ⟨y, _, heq⟩
        have hz : BivPoly.eval (BivPoly.sub c.toBivPoly d.toBivPoly) (x : Int) (y : Int) = 0 := by
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
        exact bivQuadUpperBoundU_sound _ 0 hqx x y (Nat.zero_le x) hz
      | succ u0' =>
        intro x ⟨y, _, heq⟩
        by_contra hgt
        have hz : BivPoly.eval (BivPoly.sub c.toBivPoly d.toBivPoly) (x : Int) (y : Int) = 0 := by
          rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, heq]; exact Int.sub_self _
        exact bivQuadUpperBoundU_sound _ (u0' + 1) hqx x y (by omega) hz
    | none =>
      cases hqy : bivQuadUpperBoundU (BivPoly.sub (termToBivPolyT c) (termToBivPolyT d)) with
      | none => trivial
      | some y0 =>
        dsimp only
        split
        · rename_i hall
          simp only [List.all_eq_true, List.mem_range] at hall
          intro x ⟨y, hne, heq⟩
          by_cases hlt : y < y0
          · exact r18FixedYNoSol_sound a b c d y (hall y hlt) x ⟨hne, heq⟩
          · have hz : BivPoly.eval (BivPoly.sub (termToBivPolyT c) (termToBivPolyT d)) (y : Int) (x : Int) = 0 := by
              rw [BivPoly.eval_sub, eval_termToBivPolyT, eval_termToBivPolyT, heq]; exact Int.sub_self _
            exact bivQuadUpperBoundU_sound _ y0 hqy y x (by omega) hz
        · trivial

/-- Convert `Term 4` into a `BivPoly` in `(var 1 = y3, var 0 = y4)` with `(x, y1, y2)` fixed. -/
private def term4ToBivPolyAt (x y1 y2 : Nat) : Term 4 → BivPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [1]]
  | .var ⟨1, _⟩ => [[0, 1]]
  | .var ⟨2, _⟩ => [[(y2 : Int)]]
  | .var ⟨3, _⟩ => [[(y1 : Int)]]
  | .var ⟨4, _⟩ => [[(x : Int)]]
  | .succ t => BivPoly.add (term4ToBivPolyAt x y1 y2 t) [[1]]
  | .add a b => BivPoly.add (term4ToBivPolyAt x y1 y2 a) (term4ToBivPolyAt x y1 y2 b)
  | .mul a b => BivPoly.mul (term4ToBivPolyAt x y1 y2 a) (term4ToBivPolyAt x y1 y2 b)

private theorem eval_term4ToBivPolyAt (x y1 y2 : Nat) (t : Term 4) (y3 y4 : Nat) :
    BivPoly.eval (term4ToBivPolyAt x y1 y2 t) (y3 : Int) (y4 : Int) =
    (t.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 | 3 | 4 => simp [term4ToBivPolyAt, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [term4ToBivPolyAt, BivPoly.eval_add, ih, BivPoly.eval, Poly.eval, Term.eval]
  | add a b iha ihb => simp [term4ToBivPolyAt, BivPoly.eval_add, iha, ihb, Term.eval]
  | mul a b iha ihb => simp [term4ToBivPolyAt, BivPoly.eval_mul, iha, ihb, Term.eval]

/-- `∃y1 ∃y2 ¬∃y3 ∃y4. a = b`: fixed `(x, y1, y2) ∈ (0..3)^3` `bivStrongUnsat || bivQuadUnsat` → `.witness x`. -/
private def r18ExExNotExEx (a b : Term 4) : Verdict :=
  match findNatOpt 3 (fun x =>
    (findNatOpt 3 (fun y1 =>
      (findNatOpt 3 (fun y2 =>
        let diff := BivPoly.sub (term4ToBivPolyAt x y1 y2 a) (term4ToBivPolyAt x y1 y2 b)
        bivStrongUnsat diff || bivQuadUnsat diff)).isSome)).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r18ExExNotExEx_sound (a b : Term 4) :
    (r18ExExNotExEx a b).Holds (.ex (.ex (.not (.ex (.ex (.eq a b)))))) := by
  unfold r18ExExNotExEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y1, hy1⟩ := hx
    have h1 := findNatOpt_sound _ _ hy1
    simp only [Option.isSome_iff_exists] at h1
    obtain ⟨y2, hy2⟩ := h1
    have h2 := findNatOpt_sound _ _ hy2
    refine ⟨y1, y2, fun ⟨y3, y4, heq⟩ => ?_⟩
    have hz : BivPoly.eval (BivPoly.sub (term4ToBivPolyAt x y1 y2 a) (term4ToBivPolyAt x y1 y2 b))
        (y3 : Int) (y4 : Int) = 0 := by
      rw [BivPoly.eval_sub, eval_term4ToBivPolyAt, eval_term4ToBivPolyAt, heq]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp h2 with hs | hq
    · exact bivStrongUnsat_sound _ hs y3 y4 hz
    · exact bivQuadUnsat_sound _ hq y3 y4 hz
  · trivial

/-- Convert `Term 2` into a `BivPoly` in `(var 2 = x, var 0 = y2)` with `var 1 = y1` fixed to `c`. -/
private def term2ToBivPolyAtY1 (c : Nat) : Term 2 → BivPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [1]]
  | .var ⟨1, _⟩ => [[(c : Int)]]
  | .var ⟨2, _⟩ => [[0, 1]]
  | .succ t => BivPoly.add (term2ToBivPolyAtY1 c t) [[1]]
  | .add a b => BivPoly.add (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)
  | .mul a b => BivPoly.mul (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)

private theorem eval_term2ToBivPolyAtY1 (c : Nat) (t : Term 2) (x y2 : Nat) :
    BivPoly.eval (term2ToBivPolyAtY1 c t) (x : Int) (y2 : Int) =
    (t.eval (extendEnv y2 (extendEnv c (fun _ => x))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 => simp [term2ToBivPolyAtY1, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [term2ToBivPolyAtY1, BivPoly.eval_add, ih, BivPoly.eval, Poly.eval, Term.eval]
  | add a b iha ihb => simp [term2ToBivPolyAtY1, BivPoly.eval_add, iha, ihb, Term.eval]
  | mul a b iha ihb => simp [term2ToBivPolyAtY1, BivPoly.eval_mul, iha, ihb, Term.eval]

/-- `¬∃y1 ¬∃y2. a = b` (`∀y1 ∃y2. a = b`): instantiate `y1 ∈ 0..3`; if `bivStrongUnsat || bivQuadUnsat`
    then `.unsat`; else if `bivQuadUpperBoundU = some u0` then `.allLe u0`. -/
private def r18NotExNotEx (a b : Term 2) : Verdict :=
  match findNatOpt 4 (fun c =>
    let diff := BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)
    bivStrongUnsat diff || bivQuadUnsat diff) with
  | some _ => .unsat
  | none =>
    match findNatOpt 4 (fun c =>
      (bivQuadUpperBoundU (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b))).isSome) with
    | none => .unknown
    | some c =>
      match bivQuadUpperBoundU (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)) with
      | some 0 => .unsat
      | some u0 => .allLe u0
      | none => .unknown

private theorem r18NotExNotEx_sound (a b : Term 2) :
    (r18NotExNotEx a b).Holds (.not (.ex (.not (.ex (.eq a b))))) := by
  unfold r18NotExNotEx
  cases hf : findNatOpt 4 (fun c =>
      let diff := BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)
      bivStrongUnsat diff || bivQuadUnsat diff) with
  | some c =>
    have hc := findNatOpt_sound _ _ hf
    intro x hsat
    have hnot : ¬ (¬ ∃ y2, a.eval (extendEnv y2 (extendEnv c (fun _ => x))) =
                           b.eval (extendEnv y2 (extendEnv c (fun _ => x)))) :=
      fun hno => hsat ⟨c, hno⟩
    apply hnot
    intro ⟨y2, heq⟩
    have hz : BivPoly.eval (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)) (x : Int) (y2 : Int) = 0 := by
      rw [BivPoly.eval_sub, eval_term2ToBivPolyAtY1, eval_term2ToBivPolyAtY1, heq]; exact Int.sub_self _
    rcases (Bool.or_eq_true _ _).mp hc with hs | hq
    · exact bivStrongUnsat_sound _ hs x y2 hz
    · exact bivQuadUnsat_sound _ hq x y2 hz
  | none =>
    cases hf2 : findNatOpt 4 (fun c =>
        (bivQuadUpperBoundU (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b))).isSome) with
    | none => trivial
    | some c =>
      dsimp only
      cases hq : bivQuadUpperBoundU (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)) with
      | none => trivial
      | some u0 =>
        cases u0 with
        | zero =>
          intro x hsat
          apply hsat
          refine ⟨c, fun ⟨y2, heq⟩ => ?_⟩
          have hz : BivPoly.eval (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)) (x : Int) (y2 : Int) = 0 := by
            rw [BivPoly.eval_sub, eval_term2ToBivPolyAtY1, eval_term2ToBivPolyAtY1, heq]; exact Int.sub_self _
          exact bivQuadUpperBoundU_sound _ 0 hq x y2 (Nat.zero_le x) hz
        | succ u0' =>
          intro x hsat
          by_contra hgt
          apply hsat
          refine ⟨c, fun ⟨y2, heq⟩ => ?_⟩
          have hz : BivPoly.eval (BivPoly.sub (term2ToBivPolyAtY1 c a) (term2ToBivPolyAtY1 c b)) (x : Int) (y2 : Int) = 0 := by
            rw [BivPoly.eval_sub, eval_term2ToBivPolyAtY1, eval_term2ToBivPolyAtY1, heq]; exact Int.sub_self _
          exact bivQuadUpperBoundU_sound _ (u0' + 1) hq x y2 (by omega) hz

/-- Check if `Poly.eval p y ≠ 0` for all `y : Nat` via modular obstruction (`m ∈ [2..16]`). -/
private def polyModUnsat (p : Poly) : Bool :=
  ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16] : List Nat).any fun m =>
    (List.range m).all fun r => Poly.eval p (r : Int) % (m : Int) != 0

private theorem polyModUnsat_sound (p : Poly) (h : polyModUnsat p = true) (y : Nat) :
    Poly.eval p (y : Int) ≠ 0 := by
  unfold polyModUnsat at h
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨m, hm_mem, hall⟩ := h
  have hm : 0 < m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem; omega
  have hne := hall (y % m) (Nat.mod_lt y hm)
  have hcongr := poly_eval_mod_congr p (m : Int) (y : Int) ((y % m : Nat) : Int)
    (by push_cast; exact (Int.emod_emod (y : Int) (m : Int)).symm)
  intro hz
  rw [hz] at hcongr
  exact hne (by simpa using hcongr.symm)

/-- `¬∃y1. a = b`: fixed `x ∈ 0..12`, check `polyNoNatRoot || polyModUnsat` → `.witness x`. -/
private def r18NotEx (a b : Term 1) : Verdict :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  match findNatOpt 13 (fun x =>
    let p := bivEvalX (x : Int) diff
    polyNoNatRoot p || polyModUnsat p) with
  | some x => .witness x
  | none => .unknown

private theorem r18NotEx_sound (a b : Term 1) :
    (r18NotEx a b).Holds (.not (.ex (.eq a b))) := by
  unfold r18NotEx
  dsimp only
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

private def natToTerm3 : Nat → Term 3
  | 0 => .zero
  | n + 1 => .succ (natToTerm3 n)

private theorem eval_natToTerm3 (n : Nat) (env : Fin 4 → Nat) : (natToTerm3 n).eval env = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToTerm3, Term.eval, ih]

/-- Substitute `var 3` (`x`) with a constant `c` in `Term 3`. -/
private def term3SubstX (c : Nat) : Term 3 → Term 3
  | .zero => .zero
  | .var ⟨3, _⟩ => natToTerm3 c
  | .var ⟨i, hi⟩ => .var ⟨i, hi⟩
  | .succ t => .succ (term3SubstX c t)
  | .add a b => .add (term3SubstX c a) (term3SubstX c b)
  | .mul a b => .mul (term3SubstX c a) (term3SubstX c b)

private theorem eval_term3SubstX (c : Nat) (t : Term 3) (y1 y2 y3 : Nat) :
    (term3SubstX c t).eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => 0)))) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => c)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 | 1 | 2 => rfl
    | 3 => exact eval_natToTerm3 c _
  | succ t ih => simp [term3SubstX, Term.eval, ih]
  | add a b iha ihb => simp [term3SubstX, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [term3SubstX, Term.eval, iha, ihb]

/-- `¬∃y1 ¬∃y2 ∃y3. a = b` (`∀y1 ∃y2 ∃y3. a = b`): at fixed `x ∈ 0..4`, substitute `x` and
    check `hasMonomEx2` on `y1 = 0` and `y1 = y1' + 1` → `.witness x`. -/
private def r18NotExNotExEx (a b : Term 3) : Verdict :=
  match findNatOpt 5 (fun x =>
    let a' := term3SubstX x a
    let b' := term3SubstX x b
    hasMonomEx2 (zeroVarAtTerm 2 a') (zeroVarAtTerm 2 b') &&
    hasMonomEx2 (shiftVarAtTerm 2 a') (shiftVarAtTerm 2 b')) with
  | some x => .witness x
  | none => .unknown

private theorem r18NotExNotExEx_sound (a b : Term 3) :
    (r18NotExNotExEx a b).Holds (.not (.ex (.not (.ex (.ex (.eq a b)))))) := by
  unfold r18NotExNotExEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Bool.and_eq_true] at hx
    intro ⟨y1, hno⟩
    cases y1 with
    | zero =>
      obtain ⟨y2, y3, heq⟩ := hasMonomEx2_sound _ _ hx.1 0 0
      rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
        zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend,
        eval_term3SubstX, eval_term3SubstX] at heq
      exact hno ⟨y2, y3, heq⟩
    | succ y1' =>
      obtain ⟨y2, y3, heq⟩ := hasMonomEx2_sound _ _ hx.2 0 y1'
      rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
        shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend,
        eval_term3SubstX, eval_term3SubstX] at heq
      exact hno ⟨y2, y3, heq⟩
  · trivial

private def verdictRound18 : Formula 0 → Verdict
  | .ex (.and (.not (.eq a b)) (.eq c d)) => r18ExNotEqAndEq a b c d
  | .ex (.and (.eq c d) (.not (.eq a b))) => r18ExNotEqAndEq a b c d
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) => r18ExExNotExEx a b
  | .not (.ex (.not (.ex (.eq a b)))) => r18NotExNotEx a b
  | .not (.ex (.eq a b)) => r18NotEx a b
  | .not (.ex (.not (.ex (.ex (.eq a b))))) => r18NotExNotExEx a b
  | _ => .unknown

private theorem verdictRound18_sound (φ : Formula 0) : (verdictRound18 φ).Holds φ := by
  match φ with
  | .ex (.and (.not (.eq a b)) (.eq c d)) => exact r18ExNotEqAndEq_sound a b c d
  | .ex (.and (.eq c d) (.not (.eq a b))) =>
    have h := r18ExNotEqAndEq_sound a b c d
    simp only [verdictRound18]
    cases hv : r18ExNotEqAndEq a b c d with
    | unsat =>
      rw [hv] at h; intro x ⟨y, h1, h2⟩; exact h x ⟨y, h2, h1⟩
    | allLe u0 =>
      rw [hv] at h; intro x ⟨y, h1, h2⟩; exact h x ⟨y, h2, h1⟩
    | unknown => trivial
    | witness _ | constSat | notUnique _ =>
      unfold r18ExNotEqAndEq at hv; dsimp only at hv
      split at hv
      · cases hv
      · split at hv
        · cases hv
        · cases hv
        · split at hv
          · split at hv <;> cases hv
          · cases hv
  | .ex (.ex (.not (.ex (.ex (.eq a b))))) => exact r18ExExNotExEx_sound a b
  | .not (.ex (.not (.ex (.eq a b)))) => exact r18NotExNotEx_sound a b
  | .not (.ex (.eq a b)) => exact r18NotEx_sound a b
  | .not (.ex (.not (.ex (.ex (.eq a b))))) => exact r18NotExNotExEx_sound a b
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _)
  | .ex (.and (.eq _ _) (.eq _ _)) | .ex (.and (.eq _ _) (.and _ _)) | .ex (.and (.eq _ _) (.ex _))
  | .ex (.and (.eq _ _) (.not (.not _))) | .ex (.and (.eq _ _) (.not (.and _ _))) | .ex (.and (.eq _ _) (.not (.ex _)))
  | .ex (.and (.not (.eq _ _)) (.not _)) | .ex (.and (.not (.eq _ _)) (.and _ _)) | .ex (.and (.not (.eq _ _)) (.ex _))
  | .ex (.and (.not (.not _)) _) | .ex (.and (.not (.and _ _)) _) | .ex (.and (.not (.ex _)) _)
  | .ex (.and (.and _ _) _) | .ex (.and (.ex _) _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.eq _ _)))) | .ex (.ex (.not (.ex (.not _)))) | .ex (.ex (.not (.ex (.and _ _))))
  | .ex (.ex (.not (.ex (.ex (.not _))))) | .ex (.ex (.not (.ex (.ex (.and _ _))))) | .ex (.ex (.not (.ex (.ex (.ex _)))))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex (.not _))))) | .not (.ex (.not (.ex (.ex (.and _ _))))) | .not (.ex (.not (.ex (.ex (.ex _))))) =>
    trivial

/-! ## Round 19: Parametric `¬∃EQ` & `¬∃∃EQ` (Exact Poly Div), `∃¬∃EQ` Monom-Div `x≥1`/`y1≥1`, `∃¬∃∃EQ` `x`-Split + Expanded Cands, Small Witness Search -/

private def polyNonNegNat (q : Poly) : Bool :=
  decide (0 ≤ Poly.eval q 0) && decide (0 ≤ Poly.eval q 1) && polyNonNegFrom 2 q

private theorem polyNonNegNat_sound (q : Poly) (h : polyNonNegNat q = true) (x : Nat) :
    0 ≤ Poly.eval q (x : Int) := by
  unfold polyNonNegNat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases x with
  | zero => exact h.1.1
  | succ x' =>
    cases x' with
    | zero => exact h.1.2
    | succ x'' => exact polyNonNegFrom_sound 2 q h.2 (x'' + 2) (by omega)

/-- Evaluate `BivPoly` at `y = p(x)`, returning a `Poly` in `x`. -/
private def bivEvalYPoly (p : Poly) : BivPoly → Poly
  | [] => []
  | c :: cs => Poly.add c (Poly.mul p (bivEvalYPoly p cs))

private theorem eval_bivEvalYPoly (p : Poly) (b : BivPoly) (x : Int) :
    Poly.eval (bivEvalYPoly p b) x = BivPoly.eval b x (Poly.eval p x) := by
  induction b with
  | nil => rfl
  | cons c cs ih =>
    simp only [bivEvalYPoly, Poly.eval_add, Poly.eval_mul, BivPoly.eval, ih]

/-- Evaluate `TriPoly` at `y2 = p2(x)`, returning a `BivPoly` in `(x, y1)`. -/
private def triEvalY2Poly (p2 : Poly) : TriPoly → BivPoly
  | [] => []
  | b :: bs => BivPoly.add b (BivPoly.mul [p2] (triEvalY2Poly p2 bs))

private theorem eval_triEvalY2Poly (p2 : Poly) (t : TriPoly) (x y1 : Int) :
    BivPoly.eval (triEvalY2Poly p2 t) x y1 = triEval t x y1 (Poly.eval p2 x) := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [triEvalY2Poly, BivPoly.eval_add, BivPoly.eval_mul, BivPoly.eval, triEval, ih, mul_zero, add_zero]

/-- Evaluate `TriPoly` at `y1 = p1(x)`, returning a `BivPoly` in `(x, y2)`. -/
private def triEvalY1Poly (p1 : Poly) : TriPoly → BivPoly
  | [] => []
  | b :: bs => bivEvalYPoly p1 b :: triEvalY1Poly p1 bs

private theorem eval_triEvalY1Poly (p1 : Poly) (t : TriPoly) (x y2 : Int) :
    BivPoly.eval (triEvalY1Poly p1 t) x y2 = triEval t x (Poly.eval p1 x) y2 := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [triEvalY1Poly, BivPoly.eval, eval_bivEvalYPoly, triEval, ih]

private def polySubPrefix (q : Int) : List Int → List Int → List Int
  | [], _ => []
  | ns, [] => ns
  | n :: ns, d :: ds => (n - q * d) :: polySubPrefix q ns ds

private def polyDivRevFuel : Nat → List Int → Int → List Int → List Int
  | 0, _, _, _ => []
  | _ + 1, [], _, _ => []
  | fuel + 1, n :: ns, dLead, dRest =>
    if ns.length < dRest.length then []
    else
      let q := n / dLead
      let ns' := polySubPrefix q ns dRest
      q :: polyDivRevFuel fuel ns' dLead dRest

/-- Compute candidate quotient `q` such that `c0 + c1 * q = 0` (verified separately). -/
private def polyDivNegExact (c0 c1 : Poly) : Option Poly :=
  let num := (Poly.trim (Poly.neg c0)).reverse
  let den := (Poly.trim c1).reverse
  match den with
  | [] => none
  | dLead :: dRest =>
    let qRev := polyDivRevFuel (num.length + 1) num dLead dRest
    let q := Poly.trim qRev.reverse
    if Poly.trim (Poly.add c0 (Poly.mul c1 q)) == [] then some q else none

private theorem polyDivNegExact_sound (c0 c1 q : Poly) (h : polyDivNegExact c0 c1 = some q) (x : Int) :
    Poly.eval c0 x + Poly.eval q x * Poly.eval c1 x = 0 := by
  unfold polyDivNegExact at h
  dsimp only at h
  cases hd : (Poly.trim c1).reverse with
  | nil => rw [hd] at h; cases h
  | cons dLead dRest =>
    rw [hd] at h; dsimp only at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq
      injection h with hq; rw [hq] at heq
      have h0 : Poly.eval (Poly.add c0 (Poly.mul c1 q)) x = 0 := by
        rw [← Poly.eval_trim, heq]; rfl
      rw [Poly.eval_add, Poly.eval_mul] at h0
      linarith
    · cases h

private def polyCandsR19 : List Poly :=
  [ [], [1], [2], [3], [4],
    [0, 1], [1, 1], [2, 1], [3, 1], [4, 1],
    [0, 2], [1, 2], [2, 2], [3, 2],
    [0, 3], [1, 3],
    [0, 0, 1], [1, 0, 1], [2, 0, 1],
    [0, 1, 1], [1, 1, 1], [2, 1, 1],
    [0, 2, 1], [1, 2, 1], [2, 2, 1],
    [0, -1, 1], [1, -1, 1], [2, -1, 1],
    [0, 0, 2], [1, 0, 2], [0, 1, 2],
    [4, 2], [3, 3], [4, 4], [2, 0, 2], [2, 2, 2], [4, 0, 2] ]

/-- Check if `∃ y : Nat, BivPoly.eval diff x y = 0` holds for ALL `x : Nat` via linear `c1 = ±1, ±2`
    or exact polynomial division `c0 + c1 * q = 0` with `q(x) ≥ 0`. -/
private def bivLinOrDivSolAllX (diff : BivPoly) : Bool :=
  match diff with
  | [] => true
  | [c0] => Poly.trim c0 == []
  | c0 :: c1 :: rest =>
    if !bivIsZero rest then false
    else if Poly.trim c0 == [] then true
    else
      match polyDivNegExact c0 c1 with
      | some q => polyNonNegNat q
      | none =>
        match polyAsConst c1 with
        | some (-2) =>
          (Poly.eval c0 0) % 2 == 0 && (Poly.eval c0 1) % 2 == 0 && polyNonNegNat c0
        | some 2 =>
          let nc0 := Poly.neg c0
          (Poly.eval nc0 0) % 2 == 0 && (Poly.eval nc0 1) % 2 == 0 && polyNonNegNat nc0
        | _ => false

private theorem bivLinOrDivSolAllX_sound (diff : BivPoly) (h : bivLinOrDivSolAllX diff = true) (x : Nat) :
    ∃ y : Nat, BivPoly.eval diff (x : Int) (y : Int) = 0 := by
  match diff with
  | [] => exact ⟨0, rfl⟩
  | [c0] =>
    simp only [bivLinOrDivSolAllX, beq_iff_eq] at h
    have hc0z : Poly.eval c0 (x : Int) = 0 := by rw [← Poly.eval_trim, h]; rfl
    exact ⟨0, by simp [BivPoly.eval, hc0z]⟩
  | c0 :: c1 :: rest =>
    simp only [bivLinOrDivSolAllX] at h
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
        | some q =>
          rw [hd] at h
          have hnn := polyNonNegNat_sound q h x
          have heq := polyDivNegExact_sound c0 c1 q hd (x : Int)
          refine ⟨(Poly.eval q (x : Int)).toNat, ?_⟩
          have hto : ((Poly.eval q (x : Int)).toNat : Int) = Poly.eval q (x : Int) := Int.toNat_of_nonneg hnn
          simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hto]
          linarith
        | none =>
          rw [hd] at h
          cases hc : polyAsConst c1 with
          | none => rw [hc] at h; cases h
          | some k =>
            rw [hc] at h; dsimp only at h
            have hc1 := polyAsConst_sound c1 k hc (x : Int)
            have even_of_01 : ∀ (p : Poly), Poly.eval p 0 % 2 = 0 → Poly.eval p 1 % 2 = 0 →
                Poly.eval p (x : Int) % 2 = 0 := by
              intro p h0 h1
              have hcongr := poly_eval_mod_congr p 2 (x : Int) ((x % 2 : Nat) : Int)
                (by push_cast; exact (Int.emod_emod (x : Int) 2).symm)
              rw [hcongr]
              rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hm | hm
              · rw [hm]; exact h0
              · rw [hm]; exact h1
            match k with
            | -2 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              have hev := even_of_01 c0 h.1.1 h.1.2
              have hnn := polyNonNegNat_sound c0 h.2 x
              refine ⟨(Poly.eval c0 (x : Int) / 2).toNat, ?_⟩
              have hto : ((Poly.eval c0 (x : Int) / 2).toNat : Int) = Poly.eval c0 (x : Int) / 2 :=
                Int.toNat_of_nonneg (by omega)
              simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hto, hc1]
              omega
            | 2 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              have hev := even_of_01 (Poly.neg c0) h.1.1 h.1.2
              have hnn := polyNonNegNat_sound (Poly.neg c0) h.2 x
              rw [Poly.eval_neg] at hev hnn
              refine ⟨((-Poly.eval c0 (x : Int)) / 2).toNat, ?_⟩
              have hto : (((-Poly.eval c0 (x : Int)) / 2).toNat : Int) = (-Poly.eval c0 (x : Int)) / 2 :=
                Int.toNat_of_nonneg (by omega)
              simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hto, hc1]
              omega
            | Int.ofNat 0 | Int.ofNat 1 | Int.ofNat (_ + 3) | Int.negSucc 0 | Int.negSucc (_ + 2) =>
              cases h

/-- `¬∃y1. a = b`: parametric `y1(x) ∈ polyCandsR19` identity OR `bivLinOrDivSolAllX` → `.unsat`. -/
private def r19NotEx (a b : Term 1) : Verdict :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  if bivLinOrDivSolAllX diff ||
     polyCandsR19.any (fun p => polyNonNegNat p && Poly.trim (bivEvalYPoly p diff) == [])
  then .unsat else .unknown

private theorem r19NotEx_sound (a b : Term 1) :
    (r19NotEx a b).Holds (.not (.ex (.eq a b))) := by
  unfold r19NotEx
  dsimp only
  split
  · rename_i h
    intro x hno
    rcases (Bool.or_eq_true _ _).mp h with hlin | hany
    · obtain ⟨y, hy⟩ := bivLinOrDivSolAllX_sound _ hlin x
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hy
      exact hno ⟨y, Int.ofNat.inj (Int.sub_eq_zero.mp hy)⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      obtain ⟨p, _, hnn, htr⟩ := hany
      have hpnn := polyNonNegNat_sound p hnn x
      have hz : Poly.eval (bivEvalYPoly p (BivPoly.sub a.toBivPoly b.toBivPoly)) (x : Int) = 0 := by
        rw [← Poly.eval_trim, htr]; rfl
      rw [eval_bivEvalYPoly, BivPoly.eval_sub] at hz
      set y := (Poly.eval p (x : Int)).toNat
      have hto : (y : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
      rw [← hto, Term.eval_toBivPoly, Term.eval_toBivPoly] at hz
      exact hno ⟨y, Int.ofNat.inj (Int.sub_eq_zero.mp hz)⟩
  · trivial

/-- `¬∃y1 ∃y2. a = b`: substitute `y2 := p(x)` (or `y1 := p(x)`) for `p ∈ polyCandsR19` and
    solve for the remaining variable via `bivLinOrDivSolAllX` → `.unsat`. -/
private def r19NotExEx (a b : Term 2) : Verdict :=
  let diff := triSub (termToTriPoly a) (termToTriPoly b)
  if polyCandsR19.any (fun p => polyNonNegNat p && bivLinOrDivSolAllX (triEvalY2Poly p diff)) ||
     polyCandsR19.any (fun p => polyNonNegNat p && bivLinOrDivSolAllX (triEvalY1Poly p diff))
  then .unsat else .unknown

private theorem r19NotExEx_sound (a b : Term 2) :
    (r19NotExEx a b).Holds (.not (.ex (.ex (.eq a b)))) := by
  unfold r19NotExEx
  dsimp only
  split
  · rename_i h
    intro x hno
    rcases (Bool.or_eq_true _ _).mp h with h2 | h1
    · simp only [List.any_eq_true, Bool.and_eq_true] at h2
      obtain ⟨p, _, hnn, hsol⟩ := h2
      have hpnn := polyNonNegNat_sound p hnn x
      obtain ⟨y1, hy1⟩ := bivLinOrDivSolAllX_sound _ hsol x
      rw [eval_triEvalY2Poly, triEval_sub] at hy1
      set y2 := (Poly.eval p (x : Int)).toNat
      have hto : (y2 : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
      rw [← hto, eval_termToTriPoly, eval_termToTriPoly] at hy1
      exact hno ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy1)⟩
    · simp only [List.any_eq_true, Bool.and_eq_true] at h1
      obtain ⟨p, _, hnn, hsol⟩ := h1
      have hpnn := polyNonNegNat_sound p hnn x
      obtain ⟨y2, hy2⟩ := bivLinOrDivSolAllX_sound _ hsol x
      rw [eval_triEvalY1Poly, triEval_sub] at hy2
      set y1 := (Poly.eval p (x : Int)).toNat
      have hto : (y1 : Int) = Poly.eval p (x : Int) := Int.toNat_of_nonneg hpnn
      rw [← hto, eval_termToTriPoly, eval_termToTriPoly] at hy2
      exact hno ⟨y1, y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

private def bivShiftX1 : BivPoly → BivPoly := List.map polyShiftOne

private theorem eval_bivShiftX1 (b : BivPoly) (x y : Int) :
    BivPoly.eval (bivShiftX1 b) x y = BivPoly.eval b (x + 1) y := by
  induction b with
  | nil => rfl
  | cons p ps ih =>
    simp only [bivShiftX1, List.map, BivPoly.eval, eval_polyShiftOne]
    exact congrArg (fun t => Poly.eval p (x + 1) + y * t) ih

private def bivShiftY1 : BivPoly → BivPoly
  | [] => []
  | p :: ps =>
    let s := bivShiftY1 ps
    BivPoly.add [p] (BivPoly.add s ([] :: s))

private theorem eval_bivShiftY1 (b : BivPoly) (x y : Int) :
    BivPoly.eval (bivShiftY1 b) x y = BivPoly.eval b x (y + 1) := by
  induction b with
  | nil => rfl
  | cons p ps ih =>
    simp only [bivShiftY1, BivPoly.eval_add, BivPoly.eval, Poly.eval, ih]
    ring

/-- Check if `triMonomLinSolExists` holds for `x ≥ 1` (or `y1 ≥ 1`) by shifting the quotient `r`
    AFTER monomial division! -/
private def triMonomLinSolFromX1 (diff : TriPoly) : Bool :=
  match diff with
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then false
    else
      match bivExtractUnitMonomR2 c1 with
      | none => false
      | some (i, j, s) =>
        match bivDivMonomR2 i j c0 with
        | none => false
        | some q =>
          let r := if s == 1 then BivPoly.neg q else q
          (bivShiftX1 r).all Poly.allNonNeg
  | _ => false

private theorem triMonomLinSolFromX1_sound (diff : TriPoly) (h : triMonomLinSolFromX1 diff = true)
    (x' y1 : Nat) : ∃ w : Nat, triEval diff ((x' + 1 : Nat) : Int) (y1 : Int) (w : Int) = 0 := by
  cases diff with
  | nil => cases h
  | cons c0 rest0 =>
    cases rest0 with
    | nil => cases h
    | cons c1 rest =>
      simp only [triMonomLinSolFromX1] at h
      split at h
      · cases h
      · rename_i hrest
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        have hrest0 : ∀ w : Int, triEval rest ((x' + 1 : Nat) : Int) (y1 : Int) w = 0 :=
          fun w => triIsZero_sound rest hrest ((x' + 1 : Nat) : Int) (y1 : Int) w
        cases hm : bivExtractUnitMonomR2 c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, j, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : bivDivMonomR2 i j c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_bivExtractUnitMonomR2 c1 i j s hm ((x' + 1 : Nat) : Int) (y1 : Int)
            have hc0 := eval_bivDivMonomR2 i j c0 q hd ((x' + 1 : Nat) : Int) (y1 : Int)
            set r := if s == 1 then BivPoly.neg q else q
            have hrnn := biv_eval_nonneg_of_all (bivShiftX1 r) h x' y1
            rw [eval_bivShiftX1] at hrnn
            have hcast : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by push_cast; ring
            rw [← hcast] at hrnn
            refine ⟨(BivPoly.eval r ((x' + 1 : Nat) : Int) (y1 : Int)).toNat, ?_⟩
            have hto : ((BivPoly.eval r ((x' + 1 : Nat) : Int) (y1 : Int)).toNat : Int) =
                BivPoly.eval r ((x' + 1 : Nat) : Int) (y1 : Int) := Int.toNat_of_nonneg hrnn
            simp only [triEval, hrest0, mul_zero, add_zero, hto, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : BivPoly.eval r ((x' + 1 : Nat) : Int) (y1 : Int) =
                  -BivPoly.eval q ((x' + 1 : Nat) : Int) (y1 : Int) := by simp [r, BivPoly.eval_neg]
              rw [hr_eq]; ring
            · have hr_eq : BivPoly.eval r ((x' + 1 : Nat) : Int) (y1 : Int) =
                  BivPoly.eval q ((x' + 1 : Nat) : Int) (y1 : Int) := by simp [r]
              rw [hr_eq]; ring

private def triMonomLinSolFromY1 (diff : TriPoly) : Bool :=
  match diff with
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then false
    else
      match bivExtractUnitMonomR2 c1 with
      | none => false
      | some (i, j, s) =>
        match bivDivMonomR2 i j c0 with
        | none => false
        | some q =>
          let r := if s == 1 then BivPoly.neg q else q
          (bivShiftY1 r).all Poly.allNonNeg
  | _ => false

private theorem triMonomLinSolFromY1_sound (diff : TriPoly) (h : triMonomLinSolFromY1 diff = true)
    (x y1' : Nat) : ∃ w : Nat, triEval diff (x : Int) ((y1' + 1 : Nat) : Int) (w : Int) = 0 := by
  cases diff with
  | nil => cases h
  | cons c0 rest0 =>
    cases rest0 with
    | nil => cases h
    | cons c1 rest =>
      simp only [triMonomLinSolFromY1] at h
      split at h
      · cases h
      · rename_i hrest
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        have hrest0 : ∀ w : Int, triEval rest (x : Int) ((y1' + 1 : Nat) : Int) w = 0 :=
          fun w => triIsZero_sound rest hrest (x : Int) ((y1' + 1 : Nat) : Int) w
        cases hm : bivExtractUnitMonomR2 c1 with
        | none => rw [hm] at h; cases h
        | some val =>
          rcases val with ⟨i, j, s⟩
          rw [hm] at h; dsimp only at h
          cases hd : bivDivMonomR2 i j c0 with
          | none => rw [hd] at h; cases h
          | some q =>
            rw [hd] at h; dsimp only at h
            have ⟨hs1, hc1⟩ := eval_bivExtractUnitMonomR2 c1 i j s hm (x : Int) ((y1' + 1 : Nat) : Int)
            have hc0 := eval_bivDivMonomR2 i j c0 q hd (x : Int) ((y1' + 1 : Nat) : Int)
            set r := if s == 1 then BivPoly.neg q else q
            have hrnn := biv_eval_nonneg_of_all (bivShiftY1 r) h x y1'
            rw [eval_bivShiftY1] at hrnn
            have hcast : ((y1' + 1 : Nat) : Int) = (y1' : Int) + 1 := by push_cast; ring
            rw [← hcast] at hrnn
            refine ⟨(BivPoly.eval r (x : Int) ((y1' + 1 : Nat) : Int)).toNat, ?_⟩
            have hto : ((BivPoly.eval r (x : Int) ((y1' + 1 : Nat) : Int)).toNat : Int) =
                BivPoly.eval r (x : Int) ((y1' + 1 : Nat) : Int) := Int.toNat_of_nonneg hrnn
            simp only [triEval, hrest0, mul_zero, add_zero, hto, hc0, hc1]
            rcases hs1 with rfl | rfl
            · have hr_eq : BivPoly.eval r (x : Int) ((y1' + 1 : Nat) : Int) =
                  -BivPoly.eval q (x : Int) ((y1' + 1 : Nat) : Int) := by simp [r, BivPoly.eval_neg]
              rw [hr_eq]; ring
            · have hr_eq : BivPoly.eval r (x : Int) ((y1' + 1 : Nat) : Int) =
                  BivPoly.eval q (x : Int) ((y1' + 1 : Nat) : Int) := by simp [r]
              rw [hr_eq]; ring

/-- `∃y1 ¬∃y2. a = b`: pre-shift monomial division with `x ≥ 1` or `y1 ≥ 1` nonneg check! -/
private def r19ExNotEx (a b : Term 2) : Verdict :=
  let diff := triSub (termToTriPoly a) (termToTriPoly b)
  if (triMonomLinSolExists (triSub (termToTriPoly (zeroVarAtTerm 2 a)) (termToTriPoly (zeroVarAtTerm 2 b))) &&
      triMonomLinSolFromX1 diff) ||
     (triMonomLinSolExists (triSub (termToTriPoly (zeroVarAtTerm 1 a)) (termToTriPoly (zeroVarAtTerm 1 b))) &&
      triMonomLinSolFromY1 diff)
  then .unsat else .unknown

private theorem r19ExNotEx_sound (a b : Term 2) :
    (r19ExNotEx a b).Holds (.ex (.not (.ex (.eq a b)))) := by
  unfold r19ExNotEx
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y1, hno⟩
    rcases h with ⟨hx0, hx1⟩ | ⟨hy0, hy1⟩
    · cases x with
      | zero =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hx0 0 y1
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at hy2
        have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      | succ x' =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolFromX1_sound _ hx1 x' y1
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
    · cases y1 with
      | zero =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hy0 x 0
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly,
          eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      | succ y1' =>
        obtain ⟨y2, hy2⟩ := triMonomLinSolFromY1_sound _ hy1 x y1'
        rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at hy2
        exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

private def hasMonomEx2R19 (a b : Term 3) : Bool :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero),
      v1, v2, .succ v1, .succ v2, .add v1 v2,
      .add v1 v1, .add v2 v2, .mul v1 v2,
      .mul v2 (.succ v1), .mul v1 (.succ v2),
      .succ (.add v1 v2), .mul v1 v1, .mul v2 v2 ]
  cands.any (fun c =>
    let d := triSub (termToTriPoly (substTermAt 1 (by decide) c a))
                    (termToTriPoly (substTermAt 1 (by decide) c b))
    triMonomLinSolExists d) ||
  cands.any (fun c =>
    let d := triSub (termToTriPoly (subst0T c a))
                    (termToTriPoly (subst0T c b))
    triMonomLinSolExists d)

private theorem hasMonomEx2R19_sound (a b : Term 3) (h : hasMonomEx2R19 a b = true) (x y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  unfold hasMonomEx2R19 at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
  · obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hc x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
    set y2 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x)))
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv] at hy3
    exact ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · obtain ⟨y2, hy2⟩ := triMonomLinSolExists_sound _ hc x y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
    exact ⟨y2, c.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
      Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩

private def hasMonomEx2FromX1 (a b : Term 3) : Bool :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero),
      v1, v2, .succ v1, .succ v2, .add v1 v2,
      .add v1 v1, .add v2 v2, .mul v1 v2,
      .mul v2 (.succ v1), .mul v1 (.succ v2),
      .succ (.add v1 v2), .mul v1 v1, .mul v2 v2 ]
  cands.any (fun c =>
    triMonomLinSolFromX1 (triSub (termToTriPoly (substTermAt 1 (by decide) c a))
                                 (termToTriPoly (substTermAt 1 (by decide) c b)))) ||
  cands.any (fun c =>
    triMonomLinSolFromX1 (triSub (termToTriPoly (subst0T c a))
                                 (termToTriPoly (subst0T c b))))

private theorem hasMonomEx2FromX1_sound (a b : Term 3) (h : hasMonomEx2FromX1 a b = true) (x' y1 : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x' + 1)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x' + 1)))) := by
  unfold hasMonomEx2FromX1 at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
  · obtain ⟨y3, hy3⟩ := triMonomLinSolFromX1_sound _ hc x' y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
    set y2 := c.eval (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x' + 1)))
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv y1 (fun _ : Fin 1 => x' + 1))) =
        extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x' + 1))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv] at hy3
    exact ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · obtain ⟨y2, hy2⟩ := triMonomLinSolFromX1_sound _ hc x' y1
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
    exact ⟨y2, c.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x' + 1))),
      Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩

private def hasMonomEx2FromY1 (a b : Term 3) : Bool :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let cands : List (Term 2) :=
    [ .zero, .succ .zero, .succ (.succ .zero),
      v1, v2, .succ v1, .succ v2, .add v1 v2,
      .add v1 v1, .add v2 v2, .mul v1 v2,
      .mul v2 (.succ v1), .mul v1 (.succ v2),
      .succ (.add v1 v2), .mul v1 v1, .mul v2 v2 ]
  cands.any (fun c =>
    triMonomLinSolFromY1 (triSub (termToTriPoly (substTermAt 1 (by decide) c a))
                                 (termToTriPoly (substTermAt 1 (by decide) c b)))) ||
  cands.any (fun c =>
    triMonomLinSolFromY1 (triSub (termToTriPoly (subst0T c a))
                                 (termToTriPoly (subst0T c b))))

private theorem hasMonomEx2FromY1_sound (a b : Term 3) (h : hasMonomEx2FromY1 a b = true) (x y1' : Nat) :
    ∃ y2 y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv (y1' + 1) (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv (y1' + 1) (fun _ => x)))) := by
  unfold hasMonomEx2FromY1 at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
  · obtain ⟨y3, hy3⟩ := triMonomLinSolFromY1_sound _ hc x y1'
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_substTermAt, eval_substTermAt] at hy3
    set y2 := c.eval (extendEnv y3 (extendEnv (y1' + 1) (fun _ : Fin 1 => x)))
    have hinv : Size15New.insEnv (d := 2) 1 (by decide) y2 (extendEnv y3 (extendEnv (y1' + 1) (fun _ : Fin 1 => x))) =
        extendEnv y3 (extendEnv y2 (extendEnv (y1' + 1) (fun _ : Fin 1 => x))) := by
      funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => rfl
    rw [hinv] at hy3
    exact ⟨y2, y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · obtain ⟨y2, hy2⟩ := triMonomLinSolFromY1_sound _ hc x y1'
    rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
    exact ⟨y2, c.eval (extendEnv y2 (extendEnv (y1' + 1) (fun _ : Fin 1 => x))),
      Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩

/-- `∃y1 ¬∃y2 ∃y3. a = b`: expanded `hasMonomEx2R19` with `x = 0 / x ≥ 1` and `y1 = 0 / y1 ≥ 1` splits! -/
private def r19ExNotExEx (a b : Term 3) : Verdict :=
  if (hasMonomEx2R19 (zeroVarAtTerm 3 a) (zeroVarAtTerm 3 b) && hasMonomEx2FromX1 a b) ||
     (hasMonomEx2R19 (zeroVarAtTerm 2 a) (zeroVarAtTerm 2 b) && hasMonomEx2FromY1 a b) ||
     (hasMonomEx2R19 (zeroVarAtTerm 2 a) (zeroVarAtTerm 2 b) && hasMonomEx2R19 (shiftVarAtTerm 2 a) (shiftVarAtTerm 2 b)) ||
     (hasMonomEx2R19 (zeroVarAtTerm 3 a) (zeroVarAtTerm 3 b) && hasMonomEx2R19 (shiftVarAtTerm 3 a) (shiftVarAtTerm 3 b))
  then .unsat else .unknown

private theorem r19ExNotExEx_sound (a b : Term 3) :
    (r19ExNotExEx a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  unfold r19ExNotExEx
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    intro x ⟨y1, hno⟩
    rcases h with ((⟨hx0, hx1⟩ | ⟨hy0, hy1⟩) | ⟨hy0, hys⟩) | ⟨hx0, hxs⟩
    · cases x with
      | zero =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2R19_sound _ _ hx0 0 y1
        rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at heq
        have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at heq
        exact hno ⟨y2, y3, heq⟩
      | succ x' =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2FromX1_sound a b hx1 x' y1
        exact hno ⟨y2, y3, heq⟩
    · cases y1 with
      | zero =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2R19_sound _ _ hy0 x 0
        rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at heq
        exact hno ⟨y2, y3, heq⟩
      | succ y1' =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2FromY1_sound a b hy1 x y1'
        exact hno ⟨y2, y3, heq⟩
    · cases y1 with
      | zero =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2R19_sound _ _ hy0 x 0
        rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_zero_extend] at heq
        exact hno ⟨y2, y3, heq⟩
      | succ y1' =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2R19_sound _ _ hys x y1'
        rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
          shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_zero_extend] at heq
        exact hno ⟨y2, y3, heq⟩
    · cases x with
      | zero =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2R19_sound _ _ hx0 0 y1
        rw [eval_zeroVarAtTerm, eval_zeroVarAtTerm,
          zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend, zeroVarAtEnv_succ_extend] at heq
        have hfe : zeroVarAtEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 1 => 0) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at heq
        exact hno ⟨y2, y3, heq⟩
      | succ x' =>
        obtain ⟨y2, y3, heq⟩ := hasMonomEx2R19_sound _ _ hxs x' y1
        rw [eval_shiftVarAtTerm, eval_shiftVarAtTerm,
          shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend, shiftVarAtEnv_succ_extend] at heq
        have hfe : shiftVarAtEnv 0 (fun _ : Fin 1 => x') = (fun _ : Fin 1 => x' + 1) := by
          funext ⟨iv, hi⟩; cases iv with | zero => rfl | succ _ => omega
        rw [hfe] at heq
        exact hno ⟨y2, y3, heq⟩
  · trivial

/-- Small witness search `(x, y) ∈ (0..32)×(0..15)` for `∃y. a = b`. -/
private def r19ExSmallWitness (a b : Term 1) : Verdict :=
  match findNatOpt 33 (fun x =>
    (findNatOpt 16 (fun y =>
      a.eval (extendEnv y (fun _ => x)) == b.eval (extendEnv y (fun _ => x)))).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r19ExSmallWitness_sound (a b : Term 1) :
    (r19ExSmallWitness a b).Holds (.ex (.eq a b)) := by
  unfold r19ExSmallWitness
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y, hy⟩ := hx
    have hc := findNatOpt_sound _ _ hy
    simp only [beq_iff_eq] at hc
    exact ⟨y, hc⟩
  · trivial

/-- Small witness search `(x, y1, y2) ∈ (0..25)×(0..6)×(0..6)` for `∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`. -/
private def r19ExExAndWitness (a1 b1 a2 b2 : Term 2) : Verdict :=
  match findNatOpt 26 (fun x =>
    (findNatOpt 7 (fun y1 =>
      (findNatOpt 7 (fun y2 =>
        let env := extendEnv y2 (extendEnv y1 (fun _ => x))
        a1.eval env == b1.eval env && a2.eval env == b2.eval env)).isSome)).isSome) with
  | some x => .witness x
  | none => .unknown

private theorem r19ExExAndWitness_sound (a1 b1 a2 b2 : Term 2) :
    (r19ExExAndWitness a1 b1 a2 b2).Holds (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) := by
  unfold r19ExExAndWitness
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Option.isSome_iff_exists] at hx
    obtain ⟨y1, hy1⟩ := hx
    have h1 := findNatOpt_sound _ _ hy1
    simp only [Option.isSome_iff_exists] at h1
    obtain ⟨y2, hy2⟩ := h1
    have h2 := findNatOpt_sound _ _ hy2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨y1, y2, h2⟩
  · trivial

private def verdictRound19 : Formula 0 → Verdict
  | .not (.ex (.eq a b)) => r19NotEx a b
  | .not (.ex (.ex (.eq a b))) => r19NotExEx a b
  | .ex (.not (.ex (.eq a b))) => r19ExNotEx a b
  | .ex (.not (.ex (.ex (.eq a b)))) => r19ExNotExEx a b
  | .ex (.eq a b) => r19ExSmallWitness a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => r19ExExAndWitness a1 b1 a2 b2
  | _ => .unknown

private theorem verdictRound19_sound (φ : Formula 0) : (verdictRound19 φ).Holds φ := by
  match φ with
  | .not (.ex (.eq a b)) => exact r19NotEx_sound a b
  | .not (.ex (.ex (.eq a b))) => exact r19NotExEx_sound a b
  | .ex (.not (.ex (.eq a b))) => exact r19ExNotEx_sound a b
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r19ExNotExEx_sound a b
  | .ex (.eq a b) => exact r19ExSmallWitness_sound a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => exact r19ExExAndWitness_sound a1 b1 a2 b2
  | .eq _ _ | .and _ _
  | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.not _) _)) | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .ex (.ex (.and (.eq _ _) (.not _))) | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

/-! ## Round 20: Even-Coeff Monomial Div, Parity-Split `∃¬∃∃EQ`, `¬∃∃¬∃*` Witnesses/Identities, `∃∃(EQ∧*)` Unsat -/

private def bivNonNegNat (b : BivPoly) : Bool :=
  b.all polyNonNegNat ||
  (polyNonNegNat (bivEvalY 0 b) && polyNonNegNat (bivEvalY 1 b) &&
   (bivShiftY1 (bivShiftY1 b)).all polyNonNegNat)

private theorem bivNonNegNat_all_sound (b : BivPoly) (h : b.all polyNonNegNat = true) (x y : Nat) :
    0 ≤ BivPoly.eval b (x : Int) (y : Int) := by
  induction b with
  | nil => simp [BivPoly.eval]
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hp := polyNonNegNat_sound p h.1 x
    have hps := ih h.2
    simp only [BivPoly.eval]
    have hy : (0 : Int) ≤ (y : Int) := Int.natCast_nonneg y
    nlinarith

private theorem bivNonNegNat_sound (b : BivPoly) (h : bivNonNegNat b = true) (x y : Nat) :
    0 ≤ BivPoly.eval b (x : Int) (y : Int) := by
  unfold bivNonNegNat at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact bivNonNegNat_all_sound b h1 x y
  · simp only [Bool.and_eq_true] at h2
    cases y with
    | zero =>
      have := polyNonNegNat_sound _ h2.1.1 x
      rwa [eval_bivEvalY] at this
    | succ y' =>
      cases y' with
      | zero =>
        have := polyNonNegNat_sound _ h2.1.2 x
        rwa [eval_bivEvalY] at this
      | succ y'' =>
        have hsh := bivNonNegNat_all_sound _ h2.2 x y''
        rw [eval_bivShiftY1, eval_bivShiftY1] at hsh
        have hcast : ((y'' + 2 : Nat) : Int) = (y'' : Int) + 1 + 1 := by push_cast; ring
        rwa [hcast]

private def polyExtract2MonomR2 : Poly → Option (Nat × Int)
  | [] => none
  | c :: cs =>
    if c == 0 then (polyExtract2MonomR2 cs).map (fun (i, s) => (i + 1, s))
    else if (c == 2 || c == -2) && Poly.trim cs == [] then some (0, c)
    else none

private theorem eval_polyExtract2MonomR2 (p : Poly) (i : Nat) (s : Int)
    (h : polyExtract2MonomR2 p = some (i, s)) (x : Int) :
    (s = 2 ∨ s = -2) ∧ Poly.eval p x = s * x ^ i := by
  induction p generalizing i s with
  | nil => cases h
  | cons a as ih =>
    simp only [polyExtract2MonomR2] at h
    split at h
    · rename_i ha; simp only [beq_iff_eq] at ha; subst ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', s'⟩, h', heq⟩ := h
      injection heq with hi hs; subst hi; subst hs
      have ⟨hs2, has⟩ := ih i' s' h'
      exact ⟨hs2, by simp only [Poly.eval, has, pow_succ]; ring⟩
    · split at h
      · rename_i _ hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        injection h with hp; injection hp with hi hs; subst hi; subst hs
        have has0 : Poly.eval as x = 0 := by rw [← Poly.eval_trim, hc.2]; rfl
        exact ⟨hc.1, by simp only [Poly.eval, has0, pow_zero]; ring⟩
      · cases h

private def bivExtract2MonomR2 : BivPoly → Option (Nat × Nat × Int)
  | [] => none
  | p :: ps =>
    if Poly.trim p == [] then
      (bivExtract2MonomR2 ps).map (fun (i, j, s) => (i, j + 1, s))
    else if bivIsZero ps then
      (polyExtract2MonomR2 p).map (fun (i, s) => (i, 0, s))
    else none

private theorem eval_bivExtract2MonomR2 (p : BivPoly) (i j : Nat) (s : Int)
    (h : bivExtract2MonomR2 p = some (i, j, s)) (x y : Int) :
    (s = 2 ∨ s = -2) ∧ BivPoly.eval p x y = s * x ^ i * y ^ j := by
  induction p generalizing i j s with
  | nil => cases h
  | cons a as ih =>
    simp only [bivExtract2MonomR2] at h
    split at h
    · rename_i ha; simp only [beq_iff_eq] at ha
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', j', s'⟩, h', heq⟩ := h
      injection heq with hi hrest; injection hrest with hj hs; subst hi; subst hj; subst hs
      have ha0 : Poly.eval a x = 0 := by rw [← Poly.eval_trim, ha]; rfl
      have ⟨hs2, has⟩ := ih i' j' s' h'
      exact ⟨hs2, by simp only [BivPoly.eval, ha0, has, pow_succ]; ring⟩
    · split at h
      · rename_i _ hall
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨i', s'⟩, h', heq⟩ := h
        injection heq with hi hrest; injection hrest with hj hs; subst hi; subst hj; subst hs
        have ⟨hs2, ha⟩ := eval_polyExtract2MonomR2 a i' s' h' x
        have has0 := bivIsZero_sound as hall x y
        exact ⟨hs2, by simp only [BivPoly.eval, ha, has0, pow_zero]; ring⟩
      · cases h

private theorem bivEval_mod_congr (b : BivPoly) (m x1 x2 y1 y2 : Int)
    (hx : x1 % m = x2 % m) (hy : y1 % m = y2 % m) :
    BivPoly.eval b x1 y1 % m = BivPoly.eval b x2 y2 % m := by
  induction b with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.eval]
    have hp := poly_eval_mod_congr p m x1 x2 hx
    calc (Poly.eval p x1 + y1 * BivPoly.eval ps x1 y1) % m
        = (Poly.eval p x1 % m + (y1 % m * (BivPoly.eval ps x1 y1 % m)) % m) % m := by
            rw [Int.add_emod, Int.mul_emod]
      _ = (Poly.eval p x2 % m + (y2 % m * (BivPoly.eval ps x2 y2 % m)) % m) % m := by
            rw [hp, hy, ih]
      _ = (Poly.eval p x2 + y2 * BivPoly.eval ps x2 y2) % m := by
            rw [← Int.mul_emod, ← Int.add_emod]

/-- `∃y1 ¬∃y2. a = b`: even-coeff monomial division `c1 = ±2 * x^i * y1^j` → `.unsat`. -/
private def r20ExNotEx (a b : Term 2) : Verdict :=
  let diff := triSub (termToTriPoly a) (termToTriPoly b)
  match diff with
  | c0 :: c1 :: rest =>
    if !rest.all bivIsZero then .unknown
    else match bivExtract2MonomR2 c1 with
      | none => .unknown
      | some (i, j, s) =>
        match bivDivMonomR2 i j c0 with
        | none => .unknown
        | some q =>
          let r := if s == 2 then BivPoly.neg q else q
          if bivAlwaysEven r && bivNonNegNat r then .unsat else .unknown
  | _ => .unknown

private theorem r20ExNotEx_sound (a b : Term 2) :
    (r20ExNotEx a b).Holds (.ex (.not (.ex (.eq a b)))) := by
  unfold r20ExNotEx
  dsimp only
  cases hd : triSub (termToTriPoly a) (termToTriPoly b) with
  | nil => trivial
  | cons c0 rest0 =>
    cases rest0 with
    | nil => trivial
    | cons c1 rest =>
      dsimp only
      split
      · trivial
      · rename_i hrest
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        cases hm : bivExtract2MonomR2 c1 with
        | none => trivial
        | some val =>
          rcases val with ⟨i, j, s⟩
          dsimp only
          cases hdv : bivDivMonomR2 i j c0 with
          | none => trivial
          | some q =>
            dsimp only
            set r := if s == 2 then BivPoly.neg q else q
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              intro x ⟨y1, hno⟩
              have ⟨hs2, hc1⟩ := eval_bivExtract2MonomR2 c1 i j s hm (x : Int) (y1 : Int)
              have hc0 := eval_bivDivMonomR2 i j c0 q hdv (x : Int) (y1 : Int)
              have hev := bivAlwaysEven_sound r hcond.1 x y1
              have hnn := bivNonNegNat_sound r hcond.2 x y1
              have hrest0 : ∀ w : Int, triEval rest (x : Int) (y1 : Int) w = 0 :=
                fun w => triIsZero_sound rest hrest (x : Int) (y1 : Int) w
              set y2 := (BivPoly.eval r (x : Int) (y1 : Int) / 2).toNat
              have hto : (y2 : Int) = BivPoly.eval r (x : Int) (y1 : Int) / 2 :=
                Int.toNat_of_nonneg (by omega)
              have h2y2 : 2 * (y2 : Int) = BivPoly.eval r (x : Int) (y1 : Int) := by omega
              have htz : triEval (triSub (termToTriPoly a) (termToTriPoly b)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
                rw [hd]
                simp only [triEval, hrest0, mul_zero, add_zero, hc0, hc1]
                rcases hs2 with rfl | rfl
                · have hr : BivPoly.eval r (x : Int) (y1 : Int) = -BivPoly.eval q (x : Int) (y1 : Int) := by
                    simp [r, BivPoly.eval_neg]
                  have : 2 * (y2 : Int) = -BivPoly.eval q (x : Int) (y1 : Int) := by rw [h2y2, hr]
                  calc (x : Int) ^ i * (y1 : Int) ^ j * BivPoly.eval q (x : Int) (y1 : Int) +
                       (y2 : Int) * (2 * (x : Int) ^ i * (y1 : Int) ^ j)
                      = (x : Int) ^ i * (y1 : Int) ^ j * (BivPoly.eval q (x : Int) (y1 : Int) + 2 * (y2 : Int)) := by ring
                    _ = 0 := by rw [this]; ring
                · have hr : BivPoly.eval r (x : Int) (y1 : Int) = BivPoly.eval q (x : Int) (y1 : Int) := by simp [r]
                  have : 2 * (y2 : Int) = BivPoly.eval q (x : Int) (y1 : Int) := by rw [h2y2, hr]
                  calc (x : Int) ^ i * (y1 : Int) ^ j * BivPoly.eval q (x : Int) (y1 : Int) +
                       (y2 : Int) * (-2 * (x : Int) ^ i * (y1 : Int) ^ j)
                      = (x : Int) ^ i * (y1 : Int) ^ j * (BivPoly.eval q (x : Int) (y1 : Int) - 2 * (y2 : Int)) := by ring
                    _ = 0 := by rw [this]; ring
              rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly] at htz
              exact hno ⟨y2, Int.ofNat.inj (Int.sub_eq_zero.mp htz)⟩
            · trivial

/-- `¬∃y1. a = b`: even-coeff monomial division `c1 = ±2 * x^i` → `.unsat`. -/
private def r20NotEx (a b : Term 1) : Verdict :=
  let diff := BivPoly.sub a.toBivPoly b.toBivPoly
  match diff with
  | c0 :: c1 :: rest =>
    if !bivIsZero rest then .unknown
    else match polyExtract2MonomR2 c1 with
      | none => .unknown
      | some (i, s) =>
        match polyDivXPowR2 i c0 with
        | none => .unknown
        | some q =>
          let r := if s == 2 then Poly.neg q else q
          if Poly.eval r 0 % 2 == 0 && Poly.eval r 1 % 2 == 0 &&
             (polyNonNegNat r || (polyNonNegFrom 1 r && i > 0))
          then .unsat else .unknown
  | _ => .unknown

private theorem r20NotEx_sound (a b : Term 1) :
    (r20NotEx a b).Holds (.not (.ex (.eq a b))) := by
  unfold r20NotEx
  dsimp only
  cases hd : BivPoly.sub a.toBivPoly b.toBivPoly with
  | nil => trivial
  | cons c0 rest0 =>
    cases rest0 with
    | nil => trivial
    | cons c1 rest =>
      dsimp only
      split
      · trivial
      · rename_i hrest
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hrest
        cases hm : polyExtract2MonomR2 c1 with
        | none => trivial
        | some val =>
          rcases val with ⟨i, s⟩
          dsimp only
          cases hdv : polyDivXPowR2 i c0 with
          | none => trivial
          | some q =>
            dsimp only
            set r := if s == 2 then Poly.neg q else q
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              intro x hno
              have ⟨hs2, hc1⟩ := eval_polyExtract2MonomR2 c1 i s hm (x : Int)
              have hc0 := eval_polyDivXPowR2 i c0 q hdv (x : Int)
              have hrest0 : ∀ y : Int, BivPoly.eval rest (x : Int) y = 0 :=
                fun y => bivIsZero_sound rest hrest (x : Int) y
              have hev : Poly.eval r (x : Int) % 2 = 0 := by
                have hc := poly_eval_mod_congr r 2 (x : Int) ((x % 2 : Nat) : Int)
                  (by push_cast; exact (Int.emod_emod (x : Int) 2).symm)
                rw [hc]
                rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx
                · rw [hx]; exact hcond.1.1
                · rw [hx]; exact hcond.1.2
              have hsolve : ∀ hnn : 0 ≤ Poly.eval r (x : Int), False := by
                intro hnn
                set y := (Poly.eval r (x : Int) / 2).toNat
                have hto : (y : Int) = Poly.eval r (x : Int) / 2 := Int.toNat_of_nonneg (by omega)
                have h2y : 2 * (y : Int) = Poly.eval r (x : Int) := by omega
                have hbz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) (x : Int) (y : Int) = 0 := by
                  rw [hd]; simp only [BivPoly.eval, hrest0, mul_zero, add_zero, hc0, hc1]
                  rcases hs2 with rfl | rfl
                  · have hr : Poly.eval r (x : Int) = -Poly.eval q (x : Int) := by simp [r, Poly.eval_neg]
                    have : 2 * (y : Int) = -Poly.eval q (x : Int) := by rw [h2y, hr]
                    calc (x : Int) ^ i * Poly.eval q (x : Int) + (y : Int) * (2 * (x : Int) ^ i)
                        = (x : Int) ^ i * (Poly.eval q (x : Int) + 2 * (y : Int)) := by ring
                      _ = 0 := by rw [this]; ring
                  · have hr : Poly.eval r (x : Int) = Poly.eval q (x : Int) := by simp [r]
                    have : 2 * (y : Int) = Poly.eval q (x : Int) := by rw [h2y, hr]
                    calc (x : Int) ^ i * Poly.eval q (x : Int) + (y : Int) * (-2 * (x : Int) ^ i)
                        = (x : Int) ^ i * (Poly.eval q (x : Int) - 2 * (y : Int)) := by ring
                      _ = 0 := by rw [this]; ring
                rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hbz
                exact hno ⟨y, Int.ofNat.inj (Int.sub_eq_zero.mp hbz)⟩
              rcases hcond.2 with hnn | ⟨hnn1, hipos⟩
              · exact hsolve (polyNonNegNat_sound r hnn x)
              · cases x with
                | zero =>
                  have hxi : ((0 : Nat) : Int) ^ i = 0 := by
                    cases i with | zero => omega | succ i' => simp [pow_succ]
                  have hbz : BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) ((0 : Nat) : Int) ((0 : Nat) : Int) = 0 := by
                    rw [hd]; simp only [BivPoly.eval, hc0, hxi]; ring
                  rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly] at hbz
                  exact hno ⟨0, Int.ofNat.inj (Int.sub_eq_zero.mp hbz)⟩
                | succ x' => exact hsolve (polyNonNegFrom_sound 1 r hnn1 (x' + 1) (by omega))
            · trivial

/-- Check if two `TriPoly`s `dA, dB` (linear in `w` with coeff `±2`) cover both parities with
    nonneg solutions for all `(x, y1) : Nat`. -/
private def triParityPairSolExists (dA dB : TriPoly) : Bool :=
  match dA, dB with
  | c0A :: c1A :: rA, c0B :: c1B :: rB =>
    if !rA.all bivIsZero || !rB.all bivIsZero then false
    else match bivAsConst c1A, bivAsConst c1B with
      | some sA, some sB =>
        if (sA == 2 || sA == -2) && (sB == 2 || sB == -2) then
          let qA := if sA == 2 then BivPoly.neg c0A else c0A
          let qB := if sB == 2 then BivPoly.neg c0B else c0B
          bivNonNegNat qA && bivNonNegNat qB &&
          ((BivPoly.eval qA 0 0 % 2 == 0 || BivPoly.eval qB 0 0 % 2 == 0) &&
           (BivPoly.eval qA 0 1 % 2 == 0 || BivPoly.eval qB 0 1 % 2 == 0) &&
           (BivPoly.eval qA 1 0 % 2 == 0 || BivPoly.eval qB 1 0 % 2 == 0) &&
           (BivPoly.eval qA 1 1 % 2 == 0 || BivPoly.eval qB 1 1 % 2 == 0))
        else false
      | _, _ => false
  | _, _ => false

private theorem triParityPairSolExists_sound (dA dB : TriPoly) (h : triParityPairSolExists dA dB = true)
    (x y1 : Nat) :
    (∃ w : Nat, triEval dA (x : Int) (y1 : Int) (w : Int) = 0) ∨
    (∃ w : Nat, triEval dB (x : Int) (y1 : Int) (w : Int) = 0) := by
  cases dA with
  | nil => cases h
  | cons c0A r0A =>
    cases r0A with
    | nil => cases h
    | cons c1A rA =>
      cases dB with
      | nil => cases h
      | cons c0B r0B =>
        cases r0B with
        | nil => cases h
        | cons c1B rB =>
          simp only [triParityPairSolExists] at h
          split at h
          · cases h
          · rename_i hr
            have hr' : rA.all bivIsZero = true ∧ rB.all bivIsZero = true := by
              cases h1 : rA.all bivIsZero <;> cases h2 : rB.all bivIsZero <;> simp_all
            cases hsA : bivAsConst c1A with
            | none => rw [hsA] at h; cases h
            | some sA =>
              cases hsB : bivAsConst c1B with
              | none => rw [hsA, hsB] at h; cases h
              | some sB =>
                rw [hsA, hsB] at h; dsimp only at h
                split at h
                · rename_i hs2
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs2 h
                  set qA := if sA = 2 then BivPoly.neg c0A else c0A
                  set qB := if sB = 2 then BivPoly.neg c0B else c0B
                  have hc1A := bivAsConst_sound c1A sA hsA (x : Int) (y1 : Int)
                  have hc1B := bivAsConst_sound c1B sB hsB (x : Int) (y1 : Int)
                  have hrA0 : ∀ w : Int, triEval rA (x : Int) (y1 : Int) w = 0 :=
                    fun w => triIsZero_sound rA hr'.1 (x : Int) (y1 : Int) w
                  have hrB0 : ∀ w : Int, triEval rB (x : Int) (y1 : Int) w = 0 :=
                    fun w => triIsZero_sound rB hr'.2 (x : Int) (y1 : Int) w
                  have hnnA := bivNonNegNat_sound qA h.1.1 x y1
                  have hnnB := bivNonNegNat_sound qB h.1.2 x y1
                  have hcongrA := bivEval_mod_congr qA 2 (x : Int) ((x % 2 : Nat) : Int) (y1 : Int) ((y1 % 2 : Nat) : Int)
                    (by push_cast; exact (Int.emod_emod (x : Int) 2).symm)
                    (by push_cast; exact (Int.emod_emod (y1 : Int) 2).symm)
                  have hcongrB := bivEval_mod_congr qB 2 (x : Int) ((x % 2 : Nat) : Int) (y1 : Int) ((y1 % 2 : Nat) : Int)
                    (by push_cast; exact (Int.emod_emod (x : Int) 2).symm)
                    (by push_cast; exact (Int.emod_emod (y1 : Int) 2).symm)
                  have hev : BivPoly.eval qA (x : Int) (y1 : Int) % 2 = 0 ∨
                             BivPoly.eval qB (x : Int) (y1 : Int) % 2 = 0 := by
                    rw [hcongrA, hcongrB]
                    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
                    rcases (by omega : y1 % 2 = 0 ∨ y1 % 2 = 1) with hy | hy
                    · rw [hx, hy]; exact h.2.1.1.1
                    · rw [hx, hy]; exact h.2.1.1.2
                    · rw [hx, hy]; exact h.2.1.2
                    · rw [hx, hy]; exact h.2.2
                  rcases hev with hevA | hevB
                  · left
                    refine ⟨(BivPoly.eval qA (x : Int) (y1 : Int) / 2).toNat, ?_⟩
                    have hto : ((BivPoly.eval qA (x : Int) (y1 : Int) / 2).toNat : Int) =
                        BivPoly.eval qA (x : Int) (y1 : Int) / 2 := Int.toNat_of_nonneg (by omega)
                    simp only [triEval, hrA0, mul_zero, add_zero, hto, hc1A]
                    rcases hs2.1 with rfl | rfl
                    · have hq : BivPoly.eval qA (x : Int) (y1 : Int) = -BivPoly.eval c0A (x : Int) (y1 : Int) := by
                        simp [qA, BivPoly.eval_neg]
                      omega
                    · have hq : BivPoly.eval qA (x : Int) (y1 : Int) = BivPoly.eval c0A (x : Int) (y1 : Int) := by simp [qA]
                      omega
                  · right
                    refine ⟨(BivPoly.eval qB (x : Int) (y1 : Int) / 2).toNat, ?_⟩
                    have hto : ((BivPoly.eval qB (x : Int) (y1 : Int) / 2).toNat : Int) =
                        BivPoly.eval qB (x : Int) (y1 : Int) / 2 := Int.toNat_of_nonneg (by omega)
                    simp only [triEval, hrB0, mul_zero, add_zero, hto, hc1B]
                    rcases hs2.2 with rfl | rfl
                    · have hq : BivPoly.eval qB (x : Int) (y1 : Int) = -BivPoly.eval c0B (x : Int) (y1 : Int) := by
                        simp [qB, BivPoly.eval_neg]
                      omega
                    · have hq : BivPoly.eval qB (x : Int) (y1 : Int) = BivPoly.eval c0B (x : Int) (y1 : Int) := by simp [qB]
                      omega
                · cases h

/-- `∃y1 ¬∃y2 ∃y3. a = b`: parity-split `2 * y_a = G(x, y1, y_b)` across candidate pairs → `.unsat`. -/
private def r20ExNotExEx (a b : Term 3) : Verdict :=
  let v1 : Term 2 := .var ⟨1, by decide⟩
  let v2 : Term 2 := .var ⟨2, by decide⟩
  let pairs : List (Term 2 × Term 2) :=
    [ (.zero, .succ .zero),
      (v1, .succ v1),
      (v2, .succ v2),
      (.add v1 v2, .succ (.add v1 v2)) ]
  if pairs.any (fun (cA, cB) =>
       triParityPairSolExists
         (triSub (termToTriPoly (substTermAt 1 (by decide) cA a)) (termToTriPoly (substTermAt 1 (by decide) cA b)))
         (triSub (termToTriPoly (substTermAt 1 (by decide) cB a)) (termToTriPoly (substTermAt 1 (by decide) cB b)))) ||
     pairs.any (fun (cA, cB) =>
       triParityPairSolExists
         (triSub (termToTriPoly (subst0T cA a)) (termToTriPoly (subst0T cA b)))
         (triSub (termToTriPoly (subst0T cB a)) (termToTriPoly (subst0T cB b))))
  then .unsat else .unknown

private theorem r20ExNotExEx_sound (a b : Term 3) :
    (r20ExNotExEx a b).Holds (.ex (.not (.ex (.ex (.eq a b))))) := by
  unfold r20ExNotExEx
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    intro x ⟨y1, hno⟩
    rcases h with ⟨⟨cA, cB⟩, _, hp⟩ | ⟨⟨cA, cB⟩, _, hp⟩
    · rcases triParityPairSolExists_sound _ _ hp x y1 with ⟨y3, hy3⟩ | ⟨y3, hy3⟩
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
    · rcases triParityPairSolExists_sound _ _ hp x y1 with ⟨y2, hy2⟩ | ⟨y2, hy2⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
        exact hno ⟨y2, cA.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
          Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
      · rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, eval_subst0T, eval_subst0T] at hy2
        exact hno ⟨y2, cB.eval (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))),
          Int.ofNat.inj (Int.sub_eq_zero.mp hy2)⟩
  · trivial

/-- `¬∃y1 ∃y2 ¬∃y3. a = b`: fixed `x ∈ 0..5` `triMonomLinSolExists` in `(y1, y2, y3)` → `.witness x`. -/
private def r20NotExExNotEx (a b : Term 3) : Verdict :=
  match findNatOpt 6 (fun x =>
    triMonomLinSolExists (triSub (termToTriPolyAt (fun _ => x) a)
                                 (termToTriPolyAt (fun _ => x) b))) with
  | some x => .witness x
  | none => .unknown

private theorem r20NotExExNotEx_sound (a b : Term 3) :
    (r20NotExExNotEx a b).Holds (.not (.ex (.ex (.not (.ex (.eq a b)))))) := by
  unfold r20NotExExNotEx
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    intro ⟨y1, y2, hno⟩
    obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hx y1 y2
    rw [triEval_sub, eval_termToTriPolyAt, eval_termToTriPolyAt] at hy3
    exact hno ⟨y3, Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · trivial

/-- `¬∃y1 ∃y2 ¬∃y3 ∃y4. a = b`: fixed `x ∈ 0..4`, substitute `y3` or `y4` with `[0, 1, y1, y2]` and
    check `triMonomLinSolExists` → `.witness x`. -/
private def r20NotExExNotExEx (a b : Term 4) : Verdict :=
  let cands : List (Term 3) :=
    [ .zero, .succ .zero, .var ⟨1, by decide⟩, .var ⟨2, by decide⟩ ]
  match findNatOpt 5 (fun x =>
    cands.any (fun c =>
      triMonomLinSolExists (triSub (termToTriPolyAt (fun _ => x) (substTermAt 1 (by decide) c a))
                                   (termToTriPolyAt (fun _ => x) (substTermAt 1 (by decide) c b)))) ||
    cands.any (fun c =>
      triMonomLinSolExists (triSub (termToTriPolyAt (fun _ => x) (subst0T c a))
                                   (termToTriPolyAt (fun _ => x) (subst0T c b))))) with
  | some x => .witness x
  | none => .unknown

private theorem r20NotExExNotExEx_sound (a b : Term 4) :
    (r20NotExExNotExEx a b).Holds (.not (.ex (.ex (.not (.ex (.ex (.eq a b))))))) := by
  unfold r20NotExExNotExEx
  dsimp only
  split
  · rename_i x hf
    have hx := findNatOpt_sound _ _ hf
    simp only [Bool.or_eq_true, List.any_eq_true] at hx
    intro ⟨y1, y2, hno⟩
    rcases hx with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · obtain ⟨y4, hy4⟩ := triMonomLinSolExists_sound _ hc y1 y2
      rw [triEval_sub, eval_termToTriPolyAt, eval_termToTriPolyAt, eval_substTermAt, eval_substTermAt] at hy4
      set y3 := c.eval (extendEnv y4 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x))))
      have hinv : Size15New.insEnv (d := 3) 1 (by decide) y3
          (extendEnv y4 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) =
          extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))) := by
        funext ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl
      rw [hinv] at hy4
      exact hno ⟨y3, y4, Int.ofNat.inj (Int.sub_eq_zero.mp hy4)⟩
    · obtain ⟨y3, hy3⟩ := triMonomLinSolExists_sound _ hc y1 y2
      rw [triEval_sub, eval_termToTriPolyAt, eval_termToTriPolyAt, eval_subst0T, eval_subst0T] at hy3
      exact hno ⟨y3, c.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ : Fin 1 => x)))),
        Int.ofNat.inj (Int.sub_eq_zero.mp hy3)⟩
  · trivial

/-- Substitute `(var 2 := p1(x), var 1 := p2(x))` into `Term 3`, returning a `BivPoly` in `(x, y3)`. -/
private def term3SubstY1Y2 (p1 p2 : Poly) : Term 3 → BivPoly
  | .zero => []
  | .var ⟨0, _⟩ => [[], [1]]
  | .var ⟨1, _⟩ => [p2]
  | .var ⟨2, _⟩ => [p1]
  | .var ⟨3, _⟩ => [[0, 1]]
  | .succ t => BivPoly.add (term3SubstY1Y2 p1 p2 t) [[1]]
  | .add a b => BivPoly.add (term3SubstY1Y2 p1 p2 a) (term3SubstY1Y2 p1 p2 b)
  | .mul a b => BivPoly.mul (term3SubstY1Y2 p1 p2 a) (term3SubstY1Y2 p1 p2 b)

private theorem eval_term3SubstY1Y2 (p1 p2 : Poly) (t : Term 3) (x y3 : Nat)
    (h1 : 0 ≤ Poly.eval p1 (x : Int)) (h2 : 0 ≤ Poly.eval p2 (x : Int)) :
    BivPoly.eval (term3SubstY1Y2 p1 p2 t) (x : Int) (y3 : Int) =
    (t.eval (extendEnv y3 (extendEnv (Poly.eval p2 (x : Int)).toNat
              (extendEnv (Poly.eval p1 (x : Int)).toNat (fun _ => x)))) : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => simp [term3SubstY1Y2, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
    | 1 => simp [term3SubstY1Y2, BivPoly.eval, Term.eval, extendEnv, Int.toNat_of_nonneg h2]
    | 2 => simp [term3SubstY1Y2, BivPoly.eval, Term.eval, extendEnv, Int.toNat_of_nonneg h1]
    | 3 => simp [term3SubstY1Y2, BivPoly.eval, Poly.eval, Term.eval, extendEnv]
  | succ t ih => simp [term3SubstY1Y2, BivPoly.eval_add, ih, BivPoly.eval, Poly.eval, Term.eval]
  | add a b iha ihb => simp [term3SubstY1Y2, BivPoly.eval_add, iha, ihb, Term.eval]
  | mul a b iha ihb => simp [term3SubstY1Y2, BivPoly.eval_mul, iha, ihb, Term.eval]

/-- `¬∃y1 ∃y2 ¬∃y3 ¬(a = b)`: if some `(y1(x), y2(x))` makes `a = b` an identity in `(x, y3)` → `.unsat`. -/
private def r20NotExExNotExNot (a b : Term 3) : Verdict :=
  let ps : List Poly := [ [], [1], [0, 1], [1, 1] ]
  if ps.any (fun p1 => ps.any (fun p2 =>
       polyNonNegNat p1 && polyNonNegNat p2 &&
       bivIsZero (BivPoly.sub (term3SubstY1Y2 p1 p2 a) (term3SubstY1Y2 p1 p2 b))))
  then .unsat else .unknown

private theorem r20NotExExNotExNot_sound (a b : Term 3) :
    (r20NotExExNotExNot a b).Holds (.not (.ex (.ex (.not (.ex (.not (.eq a b))))))) := by
  unfold r20NotExExNotExNot
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨p1, _, p2, _, ⟨h1, h2⟩, hz⟩ := h
    intro x hsat
    have hp1 := polyNonNegNat_sound p1 h1 x
    have hp2 := polyNonNegNat_sound p2 h2 x
    apply hsat
    refine ⟨(Poly.eval p1 (x : Int)).toNat, (Poly.eval p2 (x : Int)).toNat, fun ⟨y3, hne⟩ => ?_⟩
    have h0 := bivIsZero_sound _ hz (x : Int) (y3 : Int)
    rw [BivPoly.eval_sub, eval_term3SubstY1Y2 p1 p2 a x y3 hp1 hp2,
        eval_term3SubstY1Y2 p1 p2 b x y3 hp1 hp2] at h0
    exact hne (Int.ofNat.inj (Int.sub_eq_zero.mp h0))
  · trivial

private def triAdd : TriPoly → TriPoly → TriPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => BivPoly.add a b :: triAdd as bs

private theorem triEval_add (p q : TriPoly) (x y z : Int) :
    triEval (triAdd p q) x y z = triEval p x y z + triEval q x y z := by
  induction p generalizing q with
  | nil => simp [triAdd, triEval]
  | cons a as ih =>
    cases q with
    | nil => simp [triAdd, triEval]
    | cons b bs => simp only [triAdd, triEval, BivPoly.eval_add, ih]; ring

private def triAsPolyY2 : TriPoly → Option Poly
  | [] => some []
  | b :: bs =>
    match bivAsConst b, triAsPolyY2 bs with
    | some c, some cs => some (c :: cs)
    | _, _ => none

private theorem eval_triAsPolyY2 (t : TriPoly) (p : Poly) (h : triAsPolyY2 t = some p) (x y1 y2 : Int) :
    triEval t x y1 y2 = Poly.eval p y2 := by
  induction t generalizing p with
  | nil => cases h; rfl
  | cons b bs ih =>
    simp only [triAsPolyY2] at h
    cases hb : bivAsConst b with
    | none => rw [hb] at h; cases h
    | some c =>
      cases hbs : triAsPolyY2 bs with
      | none => rw [hb, hbs] at h; cases h
      | some cs =>
        rw [hb, hbs] at h; cases h
        simp only [triEval, Poly.eval, bivAsConst_sound b c hb x y1, ih cs hbs]

private def triStrongUnsatR20 (t : TriPoly) : Bool :=
  triDivUnsat t ||
  (match t with
   | [c0] => bivStrongUnsat c0 || bivQuadUnsat c0
   | _ => false) ||
  (match triAsPolyY2 t with
   | some p => polyNoNatRoot p
   | none => false)

private theorem triStrongUnsatR20_sound (t : TriPoly) (h : triStrongUnsatR20 t = true) (x y1 y2 : Nat) :
    triEval t (x : Int) (y1 : Int) (y2 : Int) ≠ 0 := by
  unfold triStrongUnsatR20 at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h3
  · rcases (Bool.or_eq_true _ _).mp h1 with hdiv | hconst
    · exact triDivUnsat_sound t hdiv x y1 y2
    · cases t with
      | nil => cases hconst
      | cons c0 rest =>
        cases rest with
        | cons _ _ => cases hconst
        | nil =>
          simp only [triEval, mul_zero, add_zero]
          rcases (Bool.or_eq_true _ _).mp hconst with hs | hq
          · exact bivStrongUnsat_sound c0 hs x y1
          · exact bivQuadUnsat_sound c0 hq x y1
  · cases hp : triAsPolyY2 t with
    | none => rw [hp] at h3; cases h3
    | some p =>
      rw [hp] at h3
      rw [eval_triAsPolyY2 t p hp]
      exact polyNoNatRoot_sound p h3 y2

/-- `∃y1 ∃y2. (a1 = b1 ∧ a2 = b2)`: check `triStrongUnsatR20` on `d1`, `d2`, `d1 - d2`, `d1 + d2`. -/
private def r20ExExEqAndEq (a1 b1 a2 b2 : Term 2) : Verdict :=
  let d1 := triSub (termToTriPoly a1) (termToTriPoly b1)
  let d2 := triSub (termToTriPoly a2) (termToTriPoly b2)
  if triStrongUnsatR20 d1 || triStrongUnsatR20 d2 ||
     triStrongUnsatR20 (triSub d1 d2) || triStrongUnsatR20 (triAdd d1 d2)
  then .unsat else .unknown

private theorem r20ExExEqAndEq_sound (a1 b1 a2 b2 : Term 2) :
    (r20ExExEqAndEq a1 b1 a2 b2).Holds (.ex (.ex (.and (.eq a1 b1) (.eq a2 b2)))) := by
  unfold r20ExExEqAndEq
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    intro x ⟨y1, y2, h1, h2⟩
    have hz1 : triEval (triSub (termToTriPoly a1) (termToTriPoly b1)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h1]; exact Int.sub_self _
    have hz2 : triEval (triSub (termToTriPoly a2) (termToTriPoly b2)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h2]; exact Int.sub_self _
    rcases h with ((hu1 | hu2) | hus) | hua
    · exact triStrongUnsatR20_sound _ hu1 x y1 y2 hz1
    · exact triStrongUnsatR20_sound _ hu2 x y1 y2 hz2
    · exact triStrongUnsatR20_sound _ hus x y1 y2 (by rw [triEval_sub, hz1, hz2]; ring)
    · exact triStrongUnsatR20_sound _ hua x y1 y2 (by rw [triEval_add, hz1, hz2]; ring)
  · trivial

/-- `∃y1 ∃y2. (a1 = b1 ∧ ¬(a2 = b2))`: check `triStrongUnsatR20` on `a1 - b1` → `.unsat`. -/
private def r20ExExEqAndNotEq (a1 b1 : Term 2) : Verdict :=
  if triStrongUnsatR20 (triSub (termToTriPoly a1) (termToTriPoly b1)) then .unsat else .unknown

private theorem r20ExExEqAndNotEq_sound (a1 b1 a2 b2 : Term 2) :
    (r20ExExEqAndNotEq a1 b1).Holds (.ex (.ex (.and (.eq a1 b1) (.not (.eq a2 b2))))) := by
  unfold r20ExExEqAndNotEq
  split
  · rename_i h
    intro x ⟨y1, y2, h1, _⟩
    have hz1 : triEval (triSub (termToTriPoly a1) (termToTriPoly b1)) (x : Int) (y1 : Int) (y2 : Int) = 0 := by
      rw [triEval_sub, eval_termToTriPoly, eval_termToTriPoly, h1]; exact Int.sub_self _
    exact triStrongUnsatR20_sound _ h x y1 y2 hz1
  · trivial

private def verdictRound20 : Formula 0 → Verdict
  | .ex (.not (.ex (.eq a b))) => r20ExNotEx a b
  | .not (.ex (.eq a b)) => r20NotEx a b
  | .ex (.not (.ex (.ex (.eq a b)))) => r20ExNotExEx a b
  | .not (.ex (.ex (.not (.ex (.eq a b))))) => r20NotExExNotEx a b
  | .not (.ex (.ex (.not (.ex (.ex (.eq a b)))))) => r20NotExExNotExEx a b
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) => r20NotExExNotExNot a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => r20ExExEqAndEq a1 b1 a2 b2
  | .ex (.ex (.and (.eq a1 b1) (.not (.eq _ _)))) => r20ExExEqAndNotEq a1 b1
  | .ex (.ex (.and (.not (.eq _ _)) (.eq a1 b1))) => r20ExExEqAndNotEq a1 b1
  | _ => .unknown

private theorem verdictRound20_sound (φ : Formula 0) : (verdictRound20 φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.eq a b))) => exact r20ExNotEx_sound a b
  | .not (.ex (.eq a b)) => exact r20NotEx_sound a b
  | .ex (.not (.ex (.ex (.eq a b)))) => exact r20ExNotExEx_sound a b
  | .not (.ex (.ex (.not (.ex (.eq a b))))) => exact r20NotExExNotEx_sound a b
  | .not (.ex (.ex (.not (.ex (.ex (.eq a b)))))) => exact r20NotExExNotExEx_sound a b
  | .not (.ex (.ex (.not (.ex (.not (.eq a b)))))) => exact r20NotExExNotExNot_sound a b
  | .ex (.ex (.and (.eq a1 b1) (.eq a2 b2))) => exact r20ExExEqAndEq_sound a1 b1 a2 b2
  | .ex (.ex (.and (.eq a1 b1) (.not (.eq a2 b2)))) => exact r20ExExEqAndNotEq_sound a1 b1 a2 b2
  | .ex (.ex (.and (.not (.eq a2 b2)) (.eq a1 b1))) =>
    have h := r20ExExEqAndNotEq_sound a1 b1 a2 b2
    simp only [verdictRound20]
    cases hv : r20ExExEqAndNotEq a1 b1 with
    | unsat => rw [hv] at h; intro x ⟨y1, y2, h1, h2⟩; exact h x ⟨y1, y2, h2, h1⟩
    | unknown => trivial
    | witness _ | constSat | allLe _ | notUnique _ =>
      unfold r20ExExEqAndNotEq at hv; split at hv <;> cases hv
  | .eq _ _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _)))) | .ex (.not (.ex (.ex (.ex _))))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.ex _))
  | .ex (.ex (.and (.eq _ _) (.and _ _))) | .ex (.ex (.and (.eq _ _) (.ex _)))
  | .ex (.ex (.and (.eq _ _) (.not (.not _)))) | .ex (.ex (.and (.eq _ _) (.not (.and _ _)))) | .ex (.ex (.and (.eq _ _) (.not (.ex _))))
  | .ex (.ex (.and (.not (.eq _ _)) (.not _))) | .ex (.ex (.and (.not (.eq _ _)) (.and _ _))) | .ex (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .ex (.ex (.and (.not (.not _)) _)) | .ex (.ex (.and (.not (.and _ _)) _)) | .ex (.ex (.and (.not (.ex _)) _))
  | .ex (.ex (.and (.and _ _) _)) | .ex (.ex (.and (.ex _) _))
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.not (.eq _ _)))) | .not (.ex (.ex (.not (.not _)))) | .not (.ex (.ex (.not (.and _ _))))
  | .not (.ex (.ex (.not (.ex (.and _ _)))))
  | .not (.ex (.ex (.not (.ex (.not (.not _)))))) | .not (.ex (.ex (.not (.ex (.not (.and _ _)))))) | .not (.ex (.ex (.not (.ex (.not (.ex _))))))
  | .not (.ex (.ex (.not (.ex (.ex (.not _)))))) | .not (.ex (.ex (.not (.ex (.ex (.and _ _)))))) | .not (.ex (.ex (.not (.ex (.ex (.ex _)))))) =>
    trivial

/-- Combined Round-2 decider: runs `simplifyF2` (additive cancellation + `1=p*q`/`0=p+q` + `∃y. ¬EQ → ⊤` + prenexing + `var 1` elim),
    and if `φ` changed re-runs `deepSimplifyDecider`, then runs Rounds 11–20. -/
private def verdictSize15Round2 (ex1Dec ex2Dec : Decider) (φ : Formula 0) : Verdict :=
  let φ' := simplifyF2 φ
  if φ' == tautF then .witness 0
  else if φ' == contraF then .unsat
  else
    orElseV (if φ' != φ then (deepSimplifyDecider ex1Dec ex2Dec).run φ' else .unknown) fun () =>
    orElseV (verdictRound11 φ') fun () =>
    orElseV (verdictRound12 φ') fun () =>
    orElseV (verdictRound13 φ') fun () =>
    orElseV (verdictRound14 φ') fun () =>
    orElseV (verdictRound15 φ') fun () =>
    orElseV (verdictRound16 φ') fun () =>
    orElseV (verdictRound17 φ') fun () =>
    orElseV (verdictRound18 φ') fun () =>
    orElseV (verdictRound19 φ') fun () =>
      verdictRound20 φ'

private theorem verdictSize15Round2_sound (ex1Dec ex2Dec : Decider) (φ : Formula 0) :
    (verdictSize15Round2 ex1Dec ex2Dec φ).Holds φ := by
  unfold verdictSize15Round2
  have heq : ∀ m, Sat (simplifyF2 φ) m ↔ Sat φ m := simplifyF2_eval φ
  dsimp only
  split
  · rename_i ht; simp only [beq_iff_eq] at ht
    exact (heq 0).mp (by rw [ht]; rfl)
  · split
    · rename_i _ hc; simp only [beq_iff_eq] at hc
      intro m hm; have := (heq m).mpr hm; rw [hc] at this; exact this rfl
    · refine verdict_holds_of_equiv heq ?_
      refine orElseV_sound (by split <;> [exact (deepSimplifyDecider ex1Dec ex2Dec).sound _; trivial]) ?_
      refine orElseV_sound (verdictRound11_sound _) ?_
      refine orElseV_sound (verdictRound12_sound _) ?_
      refine orElseV_sound (verdictRound13_sound _) ?_
      refine orElseV_sound (verdictRound14_sound _) ?_
      refine orElseV_sound (verdictRound15_sound _) ?_
      refine orElseV_sound (verdictRound16_sound _) ?_
      refine orElseV_sound (verdictRound17_sound _) ?_
      refine orElseV_sound (verdictRound18_sound _) ?_
      refine orElseV_sound (verdictRound19_sound _) ?_
      exact verdictRound20_sound _

end Size15Round2

/-- Round 11–20 Size 15 decider pipeline (0 `sorry`, 0 `WellFounded.fix`). -/
def size15Round2Decider (ex1Dec ex2Dec : Decider) : Decider :=
  ⟨Size15Round2.verdictSize15Round2 ex1Dec ex2Dec,
   Size15Round2.verdictSize15Round2_sound ex1Dec ex2Dec⟩

end RayoFOA
