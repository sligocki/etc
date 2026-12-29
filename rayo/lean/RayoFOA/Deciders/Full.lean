import RayoFOA.DFSEnum
import RayoFOA.Deciders.Size15New
import RayoFOA.Deciders.Size15Round3

/-!
# Unified Hierarchy-Dispatched Full Decider Pipeline (`RayoFOA.Deciders.Full`)

Combines all kernel-verified deciders (`ds14Fast k ++ ds15Extra`) plus a
closure-free pure-`Nat` `fastEx2Dec` evaluator, and routes each formula in O(1)
time via `dispatchByHier` to only the deciders relevant to its arithmetic-hierarchy
prefix (`Δ₀`, `exEq`, `exExEq`, `exOther`, `Π₁`, `Σ₂`, `Π₂`, `higher`, `boolComb`).
-/

namespace RayoFOA

/-! ## Closure-Free Fast `ex(ex(eq))` Evaluator (`fastEx2Dec`) -/

private def evalT2Full (y2 y1 x : Nat) : Term 2 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y2
  | .var ⟨1, _⟩ => y1
  | .var ⟨2, _⟩ => x
  | .succ t => evalT2Full y2 y1 x t + 1
  | .add a b => evalT2Full y2 y1 x a + evalT2Full y2 y1 x b
  | .mul a b => evalT2Full y2 y1 x a * evalT2Full y2 y1 x b

private theorem evalT2Full_eq (y2 y1 x : Nat) (t : Term 2) :
    evalT2Full y2 y1 x t = t.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  | succ t ih => simp [evalT2Full, Term.eval, ih]
  | add a b iha ihb => simp [evalT2Full, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT2Full, Term.eval, iha, ihb]

private def checkEq2Full (a b : Term 2) (x y1 y2 : Nat) : Bool :=
  evalT2Full y2 y1 x a == evalT2Full y2 y1 x b

private theorem checkEq2Full_sound (a b : Term 2) (x y1 y2 : Nat)
    (h : checkEq2Full a b x y1 y2 = true) :
    Sat (.ex (.ex (.eq a b))) x := by
  simp only [checkEq2Full, beq_iff_eq, evalT2Full_eq] at h
  exact ⟨y1, y2, h⟩

private def satAtEx2Full (a b : Term 2) (x : Nat) : Bool :=
  checkEq2Full a b x 0 0 || checkEq2Full a b x 1 1 || checkEq2Full a b x 0 1 ||
  checkEq2Full a b x 1 0 || checkEq2Full a b x 2 2 || checkEq2Full a b x 0 2 ||
  checkEq2Full a b x 2 0 || checkEq2Full a b x 1 2 || checkEq2Full a b x 2 1

private theorem satAtEx2Full_sound (a b : Term 2) (x : Nat) (h : satAtEx2Full a b x = true) :
    Sat (.ex (.ex (.eq a b))) x := by
  unfold satAtEx2Full at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact checkEq2Full_sound a b x _ _ h

private def verdictFastEx2Full : Formula 0 → Verdict
  | .ex (.ex (.eq a b)) =>
    if satAtEx2Full a b 0 then .witness 0
    else if satAtEx2Full a b 1 then .witness 1
    else if satAtEx2Full a b 2 then .witness 2
    else .unknown
  | _ => .unknown

private theorem verdictFastEx2Full_sound (φ : Formula 0) : (verdictFastEx2Full φ).Holds φ := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [verdictFastEx2Full]
    split
    · rename_i h; exact satAtEx2Full_sound a b 0 h
    · split
      · rename_i h; exact satAtEx2Full_sound a b 1 h
      · split
        · rename_i h; exact satAtEx2Full_sound a b 2 h
        · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _)) =>
    trivial

def fastEx2FullDecider : Decider :=
  ⟨verdictFastEx2Full, verdictFastEx2Full_sound⟩

/-! ## Closure-Free Fast `ex(eq)` Evaluator + Linear Lower/Upper Bound (`fastEx1FullDecider`) -/

private def evalT1Full (y x : Nat) : Term 1 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y
  | .var ⟨1, _⟩ => x
  | .succ t => evalT1Full y x t + 1
  | .add a b => evalT1Full y x a + evalT1Full y x b
  | .mul a b => evalT1Full y x a * evalT1Full y x b

private theorem evalT1Full_eq (y x : Nat) (t : Term 1) :
    evalT1Full y x t = t.eval (extendEnv y (fun _ => x)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
  | succ t ih => simp [evalT1Full, Term.eval, ih]
  | add a b iha ihb => simp [evalT1Full, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT1Full, Term.eval, iha, ihb]

private def checkEq1Full (a b : Term 1) (x y : Nat) : Bool :=
  evalT1Full y x a == evalT1Full y x b

private theorem checkEq1Full_sound (a b : Term 1) (x y : Nat)
    (h : checkEq1Full a b x y = true) :
    Sat (.ex (.eq a b)) x := by
  simp only [checkEq1Full, beq_iff_eq, evalT1Full_eq] at h
  exact ⟨y, h⟩

private def satAtEx1Full (a b : Term 1) (x : Nat) : Bool :=
  checkEq1Full a b x 0 || checkEq1Full a b x 1 ||
  checkEq1Full a b x 2 || checkEq1Full a b x 3 || checkEq1Full a b x 4

private theorem satAtEx1Full_sound (a b : Term 1) (x : Nat) (h : satAtEx1Full a b x = true) :
    Sat (.ex (.eq a b)) x := by
  unfold satAtEx1Full at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h <;> exact checkEq1Full_sound a b x _ h

/-- Pure-`Nat` linear lower bound `(c, ay, ax)` such that `c + ay * y + ax * x ≤ evalT1Full y x t`. -/
private def linLB1 : Term 1 → Nat × Nat × Nat
  | .zero => (0, 0, 0)
  | .var ⟨0, _⟩ => (0, 1, 0)
  | .var ⟨1, _⟩ => (0, 0, 1)
  | .succ t =>
    let (c, ay, ax) := linLB1 t
    (c + 1, ay, ax)
  | .add a b =>
    let (ca, aya, axa) := linLB1 a
    let (cb, ayb, axb) := linLB1 b
    (ca + cb, aya + ayb, axa + axb)
  | .mul a b =>
    let (ca, aya, axa) := linLB1 a
    let (cb, ayb, axb) := linLB1 b
    (ca * cb, ca * ayb + cb * aya + aya * ayb, ca * axb + cb * axa + axa * axb)

private theorem linLB1_mul_step (ca aya axa cb ayb axb y x : Nat) :
    ca * cb + (ca * ayb + cb * aya + aya * ayb) * y + (ca * axb + cb * axa + axa * axb) * x ≤
      (ca + aya * y + axa * x) * (cb + ayb * y + axb * x) := by
  have hy : aya * ayb * y ≤ (aya * y) * (ayb * y) := by
    have h1 : y ≤ y * y := Nat.le_mul_self y
    have h2 : aya * ayb * y ≤ aya * ayb * (y * y) := Nat.mul_le_mul_left _ h1
    have h3 : aya * ayb * (y * y) = (aya * y) * (ayb * y) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm ayb y y, ← Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hx : axa * axb * x ≤ (axa * x) * (axb * x) := by
    have h1 : x ≤ x * x := Nat.le_mul_self x
    have h2 : axa * axb * x ≤ axa * axb * (x * x) := Nat.mul_le_mul_left _ h1
    have h3 : axa * axb * (x * x) = (axa * x) * (axb * x) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm axb x x, ← Nat.mul_assoc, Nat.mul_assoc]
    omega
  have e1 : ca * ayb * y = ca * (ayb * y) := Nat.mul_assoc ca ayb y
  have e2 : cb * aya * y = aya * y * cb := by
    rw [Nat.mul_comm cb aya, Nat.mul_assoc, Nat.mul_comm cb y, ← Nat.mul_assoc]
  have e3 : ca * axb * x = ca * (axb * x) := Nat.mul_assoc ca axb x
  have e4 : cb * axa * x = axa * x * cb := by
    rw [Nat.mul_comm cb axa, Nat.mul_assoc, Nat.mul_comm cb x, ← Nat.mul_assoc]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem linLB1_sound (y x : Nat) (t : Term 1) :
    (linLB1 t).1 + (linLB1 t).2.1 * y + (linLB1 t).2.2 * x ≤ evalT1Full y x t := by
  induction t with
  | zero => simp [linLB1, evalT1Full]
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => simp [linLB1, evalT1Full]
    | 1 => simp [linLB1, evalT1Full]
  | succ t ih =>
    simp only [linLB1, evalT1Full]
    rcases h : linLB1 t with ⟨c, ay, ax⟩
    rw [h] at ih
    dsimp only at ih ⊢
    omega
  | add a b iha ihb =>
    simp only [linLB1, evalT1Full]
    rcases ha : linLB1 a with ⟨ca, aya, axa⟩
    rcases hb : linLB1 b with ⟨cb, ayb, axb⟩
    rw [ha] at iha; rw [hb] at ihb
    dsimp only at iha ihb ⊢
    simp only [Nat.add_mul]
    omega
  | mul a b iha ihb =>
    simp only [linLB1, evalT1Full]
    exact Nat.le_trans
      (linLB1_mul_step (linLB1 a).1 (linLB1 a).2.1 (linLB1 a).2.2
                       (linLB1 b).1 (linLB1 b).2.1 (linLB1 b).2.2 y x)
      (Nat.mul_le_mul iha ihb)

/-- Exact linear upper bound for multiplication-free `Term 1`s. -/
private def linUB1? : Term 1 → Option (Nat × Nat × Nat)
  | .zero => some (0, 0, 0)
  | .var ⟨0, _⟩ => some (0, 1, 0)
  | .var ⟨1, _⟩ => some (0, 0, 1)
  | .succ t =>
    match linUB1? t with
    | some (c, ay, ax) => some (c + 1, ay, ax)
    | none => none
  | .add a b =>
    match linUB1? a, linUB1? b with
    | some (ca, aya, axa), some (cb, ayb, axb) => some (ca + cb, aya + ayb, axa + axb)
    | _, _ => none
  | .mul _ _ => none

private theorem linUB1?_sound (y x : Nat) (t : Term 1) (c ay ax : Nat)
    (h : linUB1? t = some (c, ay, ax)) :
    evalT1Full y x t ≤ c + ay * y + ax * x := by
  induction t generalizing c ay ax with
  | zero =>
    simp only [linUB1?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; simp [evalT1Full]
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 =>
      simp only [linUB1?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; simp [evalT1Full]
    | 1 =>
      simp only [linUB1?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; simp [evalT1Full]
  | succ t ih =>
    simp only [linUB1?] at h
    cases ht : linUB1? t with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨c', ay', ax'⟩
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have := ih c' ay' ax' ht
      simp only [evalT1Full]; omega
  | add a b iha ihb =>
    simp only [linUB1?] at h
    cases ha : linUB1? a with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨ca, aya, axa⟩
      cases hb : linUB1? b with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨cb, ayb, axb⟩
        simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have h1 := iha ca aya axa ha
        have h2 := ihb cb ayb axb hb
        simp only [evalT1Full, Nat.add_mul]; omega
  | mul _ _ => simp [linUB1?] at h

private def strictLinUnsat1 (a b : Term 1) : Bool :=
  match linUB1? a with
  | some (ca, aya, axa) =>
    let (cb, ayb, axb) := linLB1 b
    decide (ca < cb ∧ aya ≤ ayb ∧ axa ≤ axb)
  | none => false

private theorem strictLinUnsat1_sound (a b : Term 1) (h : strictLinUnsat1 a b = true) :
    ∀ x y, evalT1Full y x a ≠ evalT1Full y x b := by
  intro x y heq
  unfold strictLinUnsat1 at h
  cases ha : linUB1? a with
  | none => simp [ha] at h
  | some pa =>
    rcases pa with ⟨ca, aya, axa⟩
    simp only [ha, decide_eq_true_eq] at h
    rcases h with ⟨hc, hay, hax⟩
    have hub := linUB1?_sound y x a ca aya axa ha
    have hlb := linLB1_sound y x b
    have hmy : aya * y ≤ (linLB1 b).2.1 * y := Nat.mul_le_mul_right y hay
    have hmx : axa * x ≤ (linLB1 b).2.2 * x := Nat.mul_le_mul_right x hax
    omega

private def verdictFastEx1Full : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if satAtEx1Full a b 0 then .witness 0
    else if satAtEx1Full a b 1 then .witness 1
    else if satAtEx1Full a b 2 then .witness 2
    else if satAtEx1Full a b 3 then .witness 3
    else if satAtEx1Full a b 4 then .witness 4
    else if strictLinUnsat1 a b || strictLinUnsat1 b a then .unsat
    else .unknown
  | _ => .unknown

private theorem verdictFastEx1Full_sound (φ : Formula 0) : (verdictFastEx1Full φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictFastEx1Full]
    split
    · rename_i h; exact satAtEx1Full_sound a b 0 h
    · split
      · rename_i h; exact satAtEx1Full_sound a b 1 h
      · split
        · rename_i h; exact satAtEx1Full_sound a b 2 h
        · split
          · rename_i h; exact satAtEx1Full_sound a b 3 h
          · split
            · rename_i h; exact satAtEx1Full_sound a b 4 h
            · split
              · rename_i h
                simp only [Bool.or_eq_true] at h
                intro m ⟨y, hy⟩
                simp only [Formula.eval, ← evalT1Full_eq] at hy
                rcases h with h | h
                · exact strictLinUnsat1_sound a b h m y hy
                · exact strictLinUnsat1_sound b a h m y hy.symm
              · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) =>
    trivial

def fastEx1FullDecider : Decider :=
  ⟨verdictFastEx1Full, verdictFastEx1Full_sound⟩

/-! ## Closure-Free Fast `ex(ex(ex(eq)))` & `ex(ex(ex(ex(eq))))` Evaluators -/

private def evalT3Full (y3 y2 y1 x : Nat) : Term 3 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y3
  | .var ⟨1, _⟩ => y2
  | .var ⟨2, _⟩ => y1
  | .var ⟨3, _⟩ => x
  | .succ t => evalT3Full y3 y2 y1 x t + 1
  | .add a b => evalT3Full y3 y2 y1 x a + evalT3Full y3 y2 y1 x b
  | .mul a b => evalT3Full y3 y2 y1 x a * evalT3Full y3 y2 y1 x b

private theorem evalT3Full_eq (y3 y2 y1 x : Nat) (t : Term 3) :
    evalT3Full y3 y2 y1 x t =
      t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  | succ t ih => simp [evalT3Full, Term.eval, ih]
  | add a b iha ihb => simp [evalT3Full, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT3Full, Term.eval, iha, ihb]

private def checkEq3Full (a b : Term 3) (x y1 y2 y3 : Nat) : Bool :=
  evalT3Full y3 y2 y1 x a == evalT3Full y3 y2 y1 x b

private theorem checkEq3Full_sound (a b : Term 3) (x y1 y2 y3 : Nat)
    (h : checkEq3Full a b x y1 y2 y3 = true) :
    Sat (.ex (.ex (.ex (.eq a b)))) x := by
  simp only [checkEq3Full, beq_iff_eq, evalT3Full_eq] at h
  exact ⟨y1, y2, y3, h⟩

private def satAtEx3Full (a b : Term 3) (x : Nat) : Bool :=
  checkEq3Full a b x 0 0 0 || checkEq3Full a b x 1 0 0 ||
  checkEq3Full a b x 0 1 0 || checkEq3Full a b x 0 0 1 ||
  checkEq3Full a b x 1 1 0 || checkEq3Full a b x 1 0 1 ||
  checkEq3Full a b x 0 1 1 || checkEq3Full a b x 1 1 1 ||
  checkEq3Full a b x 2 0 0 || checkEq3Full a b x 0 2 0 || checkEq3Full a b x 0 0 2

private theorem satAtEx3Full_sound (a b : Term 3) (x : Nat)
    (h : satAtEx3Full a b x = true) : Sat (.ex (.ex (.ex (.eq a b)))) x := by
  unfold satAtEx3Full at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    exact checkEq3Full_sound a b x _ _ _ h

private def verdictFastEx3Full : Formula 0 → Verdict
  | .ex (.ex (.ex (.eq a b))) =>
    if satAtEx3Full a b 0 then .witness 0
    else if satAtEx3Full a b 1 then .witness 1
    else if satAtEx3Full a b 2 then .witness 2
    else .unknown
  | _ => .unknown

private theorem verdictFastEx3Full_sound (φ : Formula 0) : (verdictFastEx3Full φ).Holds φ := by
  match φ with
  | .ex (.ex (.ex (.eq a b))) =>
    simp only [verdictFastEx3Full]
    split
    · rename_i h; exact satAtEx3Full_sound a b 0 h
    · split
      · rename_i h; exact satAtEx3Full_sound a b 1 h
      · split
        · rename_i h; exact satAtEx3Full_sound a b 2 h
        · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.and _ _))
  | .ex (.ex (.ex (.not _))) | .ex (.ex (.ex (.and _ _))) | .ex (.ex (.ex (.ex _))) =>
    trivial

def fastEx3FullDecider : Decider :=
  ⟨verdictFastEx3Full, verdictFastEx3Full_sound⟩

private def evalT4Full (y4 y3 y2 y1 x : Nat) : Term 4 → Nat
  | .zero => 0
  | .var ⟨0, _⟩ => y4
  | .var ⟨1, _⟩ => y3
  | .var ⟨2, _⟩ => y2
  | .var ⟨3, _⟩ => y1
  | .var ⟨4, _⟩ => x
  | .succ t => evalT4Full y4 y3 y2 y1 x t + 1
  | .add a b => evalT4Full y4 y3 y2 y1 x a + evalT4Full y4 y3 y2 y1 x b
  | .mul a b => evalT4Full y4 y3 y2 y1 x a * evalT4Full y4 y3 y2 y1 x b

private theorem evalT4Full_eq (y4 y3 y2 y1 x : Nat) (t : Term 4) :
    evalT4Full y4 y3 y2 y1 x t =
      t.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
  | succ t ih => simp [evalT4Full, Term.eval, ih]
  | add a b iha ihb => simp [evalT4Full, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [evalT4Full, Term.eval, iha, ihb]

private def checkEq4Full (a b : Term 4) (x y1 y2 y3 y4 : Nat) : Bool :=
  evalT4Full y4 y3 y2 y1 x a == evalT4Full y4 y3 y2 y1 x b

private theorem checkEq4Full_sound (a b : Term 4) (x y1 y2 y3 y4 : Nat)
    (h : checkEq4Full a b x y1 y2 y3 y4 = true) :
    Sat (.ex (.ex (.ex (.ex (.eq a b))))) x := by
  simp only [checkEq4Full, beq_iff_eq, evalT4Full_eq] at h
  exact ⟨y1, y2, y3, y4, h⟩

private def satAtEx4Full (a b : Term 4) (x : Nat) : Bool :=
  checkEq4Full a b x 0 0 0 0 || checkEq4Full a b x 1 0 0 0 ||
  checkEq4Full a b x 0 1 0 0 || checkEq4Full a b x 0 0 1 0 ||
  checkEq4Full a b x 0 0 0 1 || checkEq4Full a b x 1 1 1 1

private theorem satAtEx4Full_sound (a b : Term 4) (x : Nat)
    (h : satAtEx4Full a b x = true) : Sat (.ex (.ex (.ex (.ex (.eq a b))))) x := by
  unfold satAtEx4Full at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) <;>
    exact checkEq4Full_sound a b x _ _ _ _ h

private def verdictFastEx4Full : Formula 0 → Verdict
  | .ex (.ex (.ex (.ex (.eq a b)))) =>
    if satAtEx4Full a b 0 then .witness 0
    else if satAtEx4Full a b 1 then .witness 1
    else .unknown
  | _ => .unknown

private theorem verdictFastEx4Full_sound (φ : Formula 0) : (verdictFastEx4Full φ).Holds φ := by
  match φ with
  | .ex (.ex (.ex (.ex (.eq a b)))) =>
    simp only [verdictFastEx4Full]
    split
    · rename_i h; exact satAtEx4Full_sound a b 0 h
    · split
      · rename_i h; exact satAtEx4Full_sound a b 1 h
      · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.and _ _))
  | .ex (.ex (.ex (.eq _ _))) | .ex (.ex (.ex (.not _))) | .ex (.ex (.ex (.and _ _)))
  | .ex (.ex (.ex (.ex (.not _)))) | .ex (.ex (.ex (.ex (.and _ _))))
  | .ex (.ex (.ex (.ex (.ex _)))) =>
    trivial

def fastEx4FullDecider : Decider :=
  ⟨verdictFastEx4Full, verdictFastEx4Full_sound⟩

private def dsS15 : Decider :=
  deepSimplifyDecider fastEx1FullDecider fastEx2FullDecider

private def dsS15R2 : Decider :=
  size15Round2Decider fastEx1FullDecider fastEx2FullDecider

private def dsS15R3 : Decider :=
  size15Round3Decider

/-! ## Per-Hierarchy Specialized Decider Lists -/

/-- Fast quantifier-free (`Δ₀`: `eq`, `not(eq)`) decider pipeline. -/
def dsFull_delta0 : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider ]

/-- Top-level Boolean combination (`and`, `not(and)`) decider pipeline. -/
def dsFull_boolComb (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, polyQFDecider, pnfDecider
  , topAndRefuteDecider, topAndSubRefuteDecider k, conjDecider k
  , conjSubstDecider, conjSubst2Decider, conjCancelSubstDecider
  , evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- 1-quantifier Diophantine (`ex(eq _ _)`) decider pipeline:
    runs closure-free `fastEx1FullDecider` (small witnesses + O(size) linear lower/upper bound UNSAT) FIRST. -/
def dsFull_exEq (k : Nat) : List Decider :=
  [ fastEx1FullDecider, diophDecider k, bivModDecider, exBivBoundDecider k
  , fastExWitnessDecider, unitSuccDecider, bivModExtDecider, bivDivRefuteDecider
  , mulFactorDivDecider, succEqVarMulPairDecider, exSuccDivSelfDecider, quadSandwichDecider
  , conicDiscDecider, symPolyWitnessUnsatDecider, qrFactorDecider
  , monotoneSandwichDecider, pnfDecider, exLinY1WitnessDecider k, evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- 2-quantifier Diophantine (`ex(ex(eq _ _))`) decider pipeline:
    runs closure-free `fastEx2FullDecider` FIRST (decides >90% in microseconds!). -/
def dsFull_exExEq (k : Nat) : List Decider :=
  [ fastEx2FullDecider, freeVarDecider, mulFactorDivDecider, unitSuccDecider
  , exExPosDecider, exExPosXSplitDecider, exSuccDivSelfDecider
  , quadSandwichDecider, qrFactorDecider, multiVarModDecider, fastExWitnessDecider
  , pnfDecider, evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- Other `Σ₁` (`ex(not(eq _ _))`, `ex(and _ _)`) decider pipeline. -/
def dsFull_exOther (k : Nat) : List Decider :=
  [ freeVarDecider, evalDecider 2 3, fastExWitnessDecider, pnfDecider
  , exAndFlattenDecider, exExAndSubstDecider, conjDecider k, conjSubstDecider
  , conjSubst2Decider, conjCancelSubstDecider, exConjTripleAndMulSplitDecider
  , exConjForceZeroUnsatDecider, exNotEqEqForceUnsatDecider
  , exNotEqForceTwoZeroUnsatDecider, exSubstXConjDecider, polyPosDecider
  , diophDecider k, unitSuccDecider, bivModDecider, bivModExtDecider
  , bivDivRefuteDecider, exBivBoundDecider k, multiVarModDecider, exLinY1WitnessDecider k
  , evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- `Π₁` (`not(ex(eq))`, `not(ex(ex(eq)))`, `not(ex(not(eq)))`, `not(ex(and))`) pipeline. -/
def dsFull_pi1 (k : Nat) : List Decider :=
  [ freeVarDecider, pnfDecider, univInstDecider, evalDecider 2 3
  , notExParamExtDecider, notExAndWitnessDecider, notExAndFirstUnsatDecider
  , notExExWitnessDecider, notExExAndWitnessDecider, notExExModAndOvershootDecider
  , notExAddBoundDecider k, notExPolyIdentUnsatDecider, notExAndNotNotOvershootDecider
  , notExExDom2Decider, notExExGridDecider 3, paramWitnessDecider
  , notExExParamWitnessDecider, notExAndExEqWitnessDecider, notExExNotEqEqDecider
  , notExEqCommonXFactorDecider, notExAndNotEqExEqUnsatDecider
  , notExExAndEqSymUnsatDecider, notExExQuadAndParityUnsatDecider
  , notExEqFactorXUnsatDecider, notExExMonoRhsWitnessDecider
  , forall1AndFirstBoundDecider, exSubstXConjDecider
  , higherDecider, higherExtDecider, higherLinearElimDecider
  , forallExUnsatDecider, forallExBoundDecider k, qrFactorDecider
  , evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- `Σ₂` (`ex(not(ex _))`, `ex(ex(not(ex _)))`) decider pipeline. -/
def dsFull_sigma2 (k : Nat) : List Decider :=
  [ freeVarDecider, pnfDecider, evalDecider 2 3, innerExTautDecider
  , exNotExWitnessDecider, exNotExDecider, exForallEq2Decider
  , exForallEqBoundDecider k, exForall2EqDecider k, exForallExInstDecider
  , exForallExLinearDecider, exNotExExDomDecider, exNotExExGridDomDecider
  , ex1Forall1AndUnsatDecider, exNotEx3EqWitnessDecider
  , exNotExNotEqLinCombDecider, exExNotExEqDecider, exExNotExExTrivUnsatDecider
  , exNotExExAndEqWitnessDecider, exForallExModAndForceUnsatDecider
  , exNotExExEqSymUnsatDecider, exNotExEqCommonFactorDecider
  , exForall2AndEqUnsatDecider, exNotExExAndNotEqEqUnsatDecider
  , exForallExSplitUnsatDecider, higherDecider, higherExtDecider
  , higherLinearElimDecider, evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- `Π₂` (`not(ex(not(ex _)))`) decider pipeline. -/
def dsFull_pi2 (k : Nat) : List Decider :=
  [ freeVarDecider, pnfDecider, univInstDecider, evalDecider 2 3
  , notExNotExParamDecider, forallExUnsatDecider, forallExBoundDecider k
  , forallExDom2Decider, forallExDiv2DomDecider, forallExOvershootAndModDecider
  , forallExNeqWitnessDecider, forall2ExInstDecider k, forall1Ex2InstDecider
  , forall2ExNeqDecider, forall2ExSymInstDecider
  , forall1Ex1NotAndDecider, forall1Ex1QuadUnsatDecider
  , forall1Ex1Forall1NeqDecider, forall1Ex1ConstWitnessDecider
  , forall1Ex1NotEqEqUnsatDecider, forall1Ex1Forall1UnsatDecider
  , fourQuantOvershootModDecider, higherDecider, higherExtDecider
  , higherLinearElimDecider, evalExactDecider 3 12 k, dsS15, dsS15R2, dsS15R3 ]

/-- Deeper quantifier prefixes (`3+` quantifiers / mixed alternations). -/
def dsFull_higher (k : Nat) : List Decider :=
  [ fastEx3FullDecider, fastEx4FullDecider, fastEx2FullDecider
  , freeVarDecider, evalDecider 2 3, fastExWitnessDecider, pnfDecider ] ++
  ds14Fast k ++ ds15Extra ++ [dsS15, dsS15R2, dsS15R3]

/-- Arithmetic-hierarchy dispatch table for the full decider set. -/
def fullHierTable (k : Nat) : HierClass → List Decider
  | .delta0   => dsFull_delta0
  | .exEq     => dsFull_exEq k
  | .exExEq   => dsFull_exExEq k
  | .exOther  => dsFull_exOther k
  | .pi1      => dsFull_pi1 k
  | .sigma2   => dsFull_sigma2 k
  | .pi2      => dsFull_pi2 k
  | .higher   => dsFull_higher k
  | .boolComb => dsFull_boolComb k

/-- Full kernel-verified decider pipeline, dispatched in O(1) by arithmetic hierarchy. -/
def dsFull (k : Nat) : List Decider :=
  [ dispatchByHier (fullHierTable k) .both k ]

end RayoFOA
