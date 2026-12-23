import RayoFOA.Defs

/-!
# Fast 4-Variable Multivariate Polynomial Arithmetic (`Poly4`)

Pure Lean 4 multivariate polynomial normalizer for `Term d` (`d ≤ 3`, i.e., up to 4 variables).
Provides kernel-fast, 0-`sorry` proofs of:
- `polyStrictNeq`: `a.eval env ≠ b.eval env` for all `env` (when `a - b` or `b - a` has all coeffs ≥ 0 and const > 0)
- `polyGe`: `b.eval env ≤ a.eval env` for all `env` (when `a - b` has all coeffs ≥ 0)
-/

namespace RayoFOA

abbrev Mono4 := Nat × Nat × Nat × Nat

def Mono4.one : Mono4 := (0, 0, 0, 0)

def Mono4.var : Fin 4 → Mono4
  | ⟨0, _⟩ => (1, 0, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1, 0)
  | ⟨3, _⟩ => (0, 0, 0, 1)

def Mono4.mul (m1 m2 : Mono4) : Mono4 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2)

def Mono4.eval (env : Fin 4 → Nat) (m : Mono4) : Nat :=
  (env 0) ^ m.1 * ((env 1) ^ m.2.1 * ((env 2) ^ m.2.2.1 * (env 3) ^ m.2.2.2))

theorem Mono4.eval_one (env : Fin 4 → Nat) : Mono4.one.eval env = 1 := by
  simp [Mono4.one, Mono4.eval]

theorem Mono4.eval_var (env : Fin 4 → Nat) (i : Fin 4) : (Mono4.var i).eval env = env i := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [Mono4.var, Mono4.eval]
  | 1 => simp [Mono4.var, Mono4.eval]
  | 2 => simp [Mono4.var, Mono4.eval]
  | 3 => simp [Mono4.var, Mono4.eval]

theorem Mono4.eval_mul (env : Fin 4 → Nat) (m1 m2 : Mono4) :
    (m1.mul m2).eval env = m1.eval env * m2.eval env := by
  rcases m1 with ⟨a0, a1, a2, a3⟩
  rcases m2 with ⟨b0, b1, b2, b3⟩
  simp only [Mono4.mul, Mono4.eval, Nat.pow_add]
  ac_rfl

abbrev Poly4 := List (Mono4 × Int)

def Poly4.eval (env : Fin 4 → Nat) : Poly4 → Int
  | [] => 0
  | (m, c) :: rest => c * (m.eval env : Int) + Poly4.eval env rest

def Poly4.addTerm (m : Mono4) (c : Int) : Poly4 → Poly4
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if s == 0 then rest else (m', s) :: rest
    else
      (m', c') :: Poly4.addTerm m c rest

theorem Poly4.eval_addTerm (env : Fin 4 → Nat) (m : Mono4) (c : Int) (p : Poly4) :
    (Poly4.addTerm m c p).eval env = c * (m.eval env : Int) + p.eval env := by
  induction p with
  | nil =>
    simp only [Poly4.addTerm, Poly4.eval]
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [Poly4.eval]
    · simp [Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    simp only [Poly4.addTerm]
    split
    · rename_i hm
      simp only [beq_iff_eq] at hm
      subst hm
      split
      · rename_i hs
        simp only [beq_iff_eq] at hs
        simp only [Poly4.eval]
        have : c * (m.eval env : Int) + c' * (m.eval env : Int) = (c + c') * (m.eval env : Int) := by
          rw [Int.add_mul]
        rw [← Int.add_assoc, this, hs, Int.zero_mul, Int.zero_add]
      · simp only [Poly4.eval, Int.add_mul, Int.add_assoc]
    · simp only [Poly4.eval, ih]
      omega

def Poly4.add : Poly4 → Poly4 → Poly4
  | [], q => q
  | (m, c) :: rest, q => Poly4.addTerm m c (Poly4.add rest q)

theorem Poly4.eval_add (env : Fin 4 → Nat) (p q : Poly4) :
    (Poly4.add p q).eval env = p.eval env + q.eval env := by
  induction p with
  | nil => simp [Poly4.add, Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4.add, Poly4.eval, Poly4.eval_addTerm, ih]
    omega

def Poly4.neg (p : Poly4) : Poly4 :=
  p.map fun (m, c) => (m, -c)

theorem Poly4.eval_neg (env : Fin 4 → Nat) (p : Poly4) :
    (Poly4.neg p).eval env = - p.eval env := by
  induction p with
  | nil => simp [Poly4.neg, Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4.neg] at ih ⊢
    simp only [List.map, Poly4.eval, Int.neg_mul, ih]
    omega

def Poly4.mulTerm (m : Mono4) (c : Int) : Poly4 → Poly4
  | [] => []
  | (m', c') :: rest => Poly4.addTerm (m.mul m') (c * c') (Poly4.mulTerm m c rest)

theorem Poly4.eval_mulTerm (env : Fin 4 → Nat) (m : Mono4) (c : Int) (q : Poly4) :
    (Poly4.mulTerm m c q).eval env = (c * (m.eval env : Int)) * q.eval env := by
  induction q with
  | nil => simp [Poly4.mulTerm, Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    simp only [Poly4.mulTerm, Poly4.eval_addTerm, ih, Poly4.eval, Mono4.eval_mul]
    rw [Int.natCast_mul, Int.mul_add]
    congr 1
    rw [Int.mul_assoc, Int.mul_left_comm c' (m.eval env : Int) (m'.eval env : Int), ← Int.mul_assoc]

def Poly4.mul : Poly4 → Poly4 → Poly4
  | [], _ => []
  | (m, c) :: rest, q => Poly4.add (Poly4.mulTerm m c q) (Poly4.mul rest q)

theorem Poly4.eval_mul (env : Fin 4 → Nat) (p q : Poly4) :
    (Poly4.mul p q).eval env = p.eval env * q.eval env := by
  induction p with
  | nil => simp [Poly4.mul, Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4.mul, Poly4.eval_add, Poly4.eval_mulTerm, ih, Poly4.eval, Int.add_mul]

def Poly4.allNonneg (p : Poly4) : Bool :=
  p.all fun (_, c) => decide (0 ≤ c)

def Poly4.hasPosConst (p : Poly4) : Bool :=
  p.any fun (m, c) => m == Mono4.one && decide (0 < c)

theorem Poly4.eval_nonneg (env : Fin 4 → Nat) (p : Poly4) (h : p.allNonneg = true) :
    0 ≤ p.eval env := by
  induction p with
  | nil => simp [Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4.allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := ih h.2
    have hm : (0 : Int) ≤ (m.eval env : Int) := Int.natCast_nonneg _
    have hterm : 0 ≤ c * (m.eval env : Int) := Int.mul_nonneg h.1 hm
    simp only [Poly4.eval]
    omega

theorem Poly4.eval_pos (env : Fin 4 → Nat) (p : Poly4)
    (hnn : p.allNonneg = true) (hpos : p.hasPosConst = true) :
    0 < p.eval env := by
  induction p with
  | nil => simp [Poly4.hasPosConst] at hpos
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4.allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
    simp only [Poly4.hasPosConst, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
               beq_iff_eq, decide_eq_true_eq] at hpos
    simp only [Poly4.eval]
    rcases hpos with ⟨rfl, hc⟩ | hrest
    · rw [Mono4.eval_one]
      have := Poly4.eval_nonneg env rest hnn.2
      omega
    · have := ih hnn.2 hrest
      have hterm : 0 ≤ c * (m.eval env : Int) := Int.mul_nonneg hnn.1 (Int.natCast_nonneg _)
      omega

/-- Pad an environment `Fin (d + 1) → Nat` (for `d ≤ 3`) to `Fin 4 → Nat`. -/
def padEnv4 {d : Nat} (_hd : d ≤ 3) (env : Fin (d + 1) → Nat) : Fin 4 → Nat :=
  fun i => if hi : i.val < d + 1 then env ⟨i.val, hi⟩ else 0

/-- Convert a `Term d` (`d ≤ 3`) to a `Poly4`. -/
def Term.toPoly4 {d : Nat} (hd : d ≤ 3) : Term d → Poly4
  | .zero => []
  | .var i => [(Mono4.var ⟨i.val, by omega⟩, 1)]
  | .succ t => Poly4.addTerm Mono4.one 1 (t.toPoly4 hd)
  | .add a b => Poly4.add (a.toPoly4 hd) (b.toPoly4 hd)
  | .mul a b => Poly4.mul (a.toPoly4 hd) (b.toPoly4 hd)

theorem Term.eval_toPoly4 {d : Nat} (hd : d ≤ 3) (env : Fin (d + 1) → Nat) (t : Term d) :
    (t.toPoly4 hd).eval (padEnv4 hd env) = (t.eval env : Int) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.toPoly4, Poly4.eval, Mono4.eval_var, padEnv4, i.isLt, ↓reduceDIte,
               Int.one_mul, Int.add_zero, Term.eval]
  | succ t ih =>
    simp only [Term.toPoly4, Poly4.eval_addTerm, Mono4.eval_one, ih, Term.eval, Int.natCast_add]
    omega
  | add a b iha ihb =>
    simp only [Term.toPoly4, Poly4.eval_add, iha, ihb, Term.eval, Int.natCast_add]
  | mul a b iha ihb =>
    simp only [Term.toPoly4, Poly4.eval_mul, iha, ihb, Term.eval, Int.natCast_mul]

/-- Check if `a ≠ b` for all variable assignments via multivariate polynomial difference. -/
def polyStrictNeq {d : Nat} (hd : d ≤ 3) (a b : Term d) : Bool :=
  let pa := a.toPoly4 hd
  let pb := b.toPoly4 hd
  let d1 := Poly4.add pb (Poly4.neg pa)
  let d2 := Poly4.add pa (Poly4.neg pb)
  (d1.allNonneg && d1.hasPosConst) || (d2.allNonneg && d2.hasPosConst)

theorem polyStrictNeq_sound {d : Nat} (hd : d ≤ 3) (a b : Term d)
    (h : polyStrictNeq hd a b = true) (env : Fin (d + 1) → Nat) :
    a.eval env ≠ b.eval env := by
  simp only [polyStrictNeq, Bool.or_eq_true, Bool.and_eq_true] at h
  intro heq
  have ha := Term.eval_toPoly4 hd env a
  have hb := Term.eval_toPoly4 hd env b
  rcases h with ⟨hnn, hpos⟩ | ⟨hnn, hpos⟩
  · have hp := Poly4.eval_pos (padEnv4 hd env) _ hnn hpos
    rw [Poly4.eval_add, Poly4.eval_neg, ha, hb, heq] at hp
    omega
  · have hp := Poly4.eval_pos (padEnv4 hd env) _ hnn hpos
    rw [Poly4.eval_add, Poly4.eval_neg, ha, hb, heq] at hp
    omega

/-- Check if `b.eval env ≤ a.eval env` for all variable assignments. -/
def polyGe {d : Nat} (hd : d ≤ 3) (a b : Term d) : Bool :=
  (Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))).allNonneg

theorem polyGe_sound {d : Nat} (hd : d ≤ 3) (a b : Term d)
    (h : polyGe hd a b = true) (env : Fin (d + 1) → Nat) :
    b.eval env ≤ a.eval env := by
  have hnn := Poly4.eval_nonneg (padEnv4 hd env) _ h
  rw [Poly4.eval_add, Poly4.eval_neg, Term.eval_toPoly4, Term.eval_toPoly4] at hnn
  omega

/-- Check if `a.eval env = b.eval env` identically for all variable assignments. -/
def polyIdentEq {d : Nat} (hd : d ≤ 3) (a b : Term d) : Bool :=
  (Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))).isEmpty

theorem polyIdentEq_sound {d : Nat} (hd : d ≤ 3) (a b : Term d)
    (h : polyIdentEq hd a b = true) (env : Fin (d + 1) → Nat) :
    a.eval env = b.eval env := by
  simp only [polyIdentEq, List.isEmpty_iff] at h
  have hev := congrArg (Poly4.eval (padEnv4 hd env)) h
  rw [Poly4.eval_add, Poly4.eval_neg, Term.eval_toPoly4, Term.eval_toPoly4] at hev
  simp only [Poly4.eval] at hev
  omega

/-! ## Quadratic Sandwich (`y² ≠ A*y + B` when `k*(A+k) < B < (k+1)*(A+k+1)`) -/

def Mono4.degAt (v : Fin 4) (m : Mono4) : Nat :=
  match v with
  | ⟨0, _⟩ => m.1
  | ⟨1, _⟩ => m.2.1
  | ⟨2, _⟩ => m.2.2.1
  | ⟨3, _⟩ => m.2.2.2

def Mono4.clearAt (v : Fin 4) (m : Mono4) : Mono4 :=
  match v with
  | ⟨0, _⟩ => (0, m.2.1, m.2.2.1, m.2.2.2)
  | ⟨1, _⟩ => (m.1, 0, m.2.2.1, m.2.2.2)
  | ⟨2, _⟩ => (m.1, m.2.1, 0, m.2.2.2)
  | ⟨3, _⟩ => (m.1, m.2.1, m.2.2.1, 0)

theorem Mono4.eval_clearAt (env : Fin 4 → Nat) (v : Fin 4) (m : Mono4) :
    m.eval env = (env v) ^ (m.degAt v) * (m.clearAt v).eval env := by
  rcases m with ⟨e0, e1, e2, e3⟩
  rcases v with ⟨v, hv⟩
  match v with
  | 0 => simp [Mono4.degAt, Mono4.clearAt, Mono4.eval]
  | 1 =>
    have : (⟨1, hv⟩ : Fin 4) = 1 := rfl
    rw [this]; simp only [Mono4.degAt, Mono4.clearAt, Mono4.eval, Nat.pow_zero, Nat.one_mul]; ac_rfl
  | 2 =>
    have : (⟨2, hv⟩ : Fin 4) = 2 := rfl
    rw [this]; simp only [Mono4.degAt, Mono4.clearAt, Mono4.eval, Nat.pow_zero, Nat.one_mul]; ac_rfl
  | 3 =>
    have : (⟨3, hv⟩ : Fin 4) = 3 := rfl
    rw [this]; simp only [Mono4.degAt, Mono4.clearAt, Mono4.eval, Nat.pow_zero, Nat.mul_one]; ac_rfl

def Poly4.splitQuad (v : Fin 4) : Poly4 → Option (Poly4 × Poly4 × Poly4)
  | [] => some ([], [], [])
  | (m, c) :: rest =>
    match Poly4.splitQuad v rest with
    | none => none
    | some (c2, c1, c0) =>
      match m.degAt v with
      | 0 => some (c2, c1, Poly4.addTerm (m.clearAt v) c c0)
      | 1 => some (c2, Poly4.addTerm (m.clearAt v) c c1, c0)
      | 2 => some (Poly4.addTerm (m.clearAt v) c c2, c1, c0)
      | _ => none

theorem Poly4.eval_splitQuad (env : Fin 4 → Nat) (v : Fin 4) (p c2 c1 c0 : Poly4)
    (h : Poly4.splitQuad v p = some (c2, c1, c0)) :
    p.eval env = c2.eval env * ((env v : Int) * (env v : Int)) +
                 c1.eval env * (env v : Int) + c0.eval env := by
  induction p generalizing c2 c1 c0 with
  | nil =>
    simp only [Poly4.splitQuad, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [Poly4.eval]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4.splitQuad] at h
    cases hr : Poly4.splitQuad v rest with
    | none => simp [hr] at h
    | some tri =>
      rcases tri with ⟨r2, r1, r0⟩
      simp only [hr] at h
      have hrest := ih r2 r1 r0 hr
      have hm := Mono4.eval_clearAt env v m
      cases hd0 : m.degAt v with
      | zero =>
        simp only [hd0, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rw [hd0, Nat.pow_zero, Nat.one_mul] at hm
        simp only [Poly4.eval, Poly4.eval_addTerm, hm, hrest]
        omega
      | succ d1 =>
        cases d1 with
        | zero =>
          simp only [hd0, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rw [hd0, Nat.pow_one] at hm
          simp only [Poly4.eval, Poly4.eval_addTerm, hm, hrest, Int.natCast_mul, Int.add_mul]
          have hcm : c * ((env v : Int) * ((m.clearAt v).eval env : Int)) =
                     c * ((m.clearAt v).eval env : Int) * (env v : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (env v : Int), ← Int.mul_assoc]
          omega
        | succ d2 =>
          cases d2 with
          | zero =>
            simp only [hd0, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rw [hd0, Nat.pow_succ, Nat.pow_one] at hm
            simp only [Poly4.eval, Poly4.eval_addTerm, hm, hrest, Int.natCast_mul, Int.add_mul]
            have hcm : c * ((env v : Int) * (env v : Int) * ((m.clearAt v).eval env : Int)) =
                       c * ((m.clearAt v).eval env : Int) * ((env v : Int) * (env v : Int)) := by
              ac_rfl
            omega
          | succ _ => simp [hd0] at h

private theorem quad_sandwich_int (y A B k : Int)
    (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hlo : k * (A + k) < B) (hhi : B < (k + 1) * (A + k + 1)) :
    y * y ≠ A * y + B := by
  intro h
  by_cases hle : y ≤ A + k
  · have m1 : y * y ≤ (A + k) * y := Int.mul_le_mul_of_nonneg_right hle hy
    have m2 : k * y ≤ k * (A + k) := Int.mul_le_mul_of_nonneg_left hle hk
    have eq1 : (A + k) * y = A * y + k * y := Int.add_mul A k y
    omega
  · have hge : A + k + 1 ≤ y := by omega
    have m1 : (A + k + 1) * y ≤ y * y := Int.mul_le_mul_of_nonneg_right hge hy
    have m2 : (k + 1) * (A + k + 1) ≤ (k + 1) * y := Int.mul_le_mul_of_nonneg_left hge (by omega)
    have eq1 : (A + k + 1) * y = A * y + (k + 1) * y := by
      rw [Int.add_assoc, Int.add_mul]
    omega

private def checkSandwichK (A B : Poly4) (k : Nat) : Bool :=
  let ki : Int := (k : Int)
  let k1i : Int := ((k + 1 : Nat) : Int)
  let Ak := Poly4.addTerm Mono4.one ki A
  let Ak1 := Poly4.addTerm Mono4.one k1i A
  let lo := Poly4.addTerm Mono4.one (-1) (Poly4.add B (Poly4.neg (Poly4.mulTerm Mono4.one ki Ak)))
  let hi := Poly4.addTerm Mono4.one (-1) (Poly4.add (Poly4.mulTerm Mono4.one k1i Ak1) (Poly4.neg B))
  lo.allNonneg && hi.allNonneg

private theorem checkSandwichK_sound (env : Fin 4 → Nat) (A B : Poly4) (k : Nat)
    (h : checkSandwichK A B k = true) :
    (k : Int) * (A.eval env + (k : Int)) < B.eval env ∧
    B.eval env < ((k : Int) + 1) * (A.eval env + (k : Int) + 1) := by
  simp only [checkSandwichK, Bool.and_eq_true] at h
  have hlo := Poly4.eval_nonneg env _ h.1
  have hhi := Poly4.eval_nonneg env _ h.2
  simp only [Poly4.eval_addTerm, Poly4.eval_add, Poly4.eval_neg, Poly4.eval_mulTerm,
             Mono4.eval_one, Int.mul_one, Int.natCast_add, Int.natCast_one] at hlo hhi
  have h1 : (k : Int) + A.eval env = A.eval env + (k : Int) := Int.add_comm _ _
  have h2 : (k : Int) + 1 + A.eval env = A.eval env + (k : Int) + 1 := by omega
  rw [h1] at hlo; rw [h2] at hhi
  constructor <;> omega

def polyQuadSandwichOne (v : Fin 4) (p : Poly4) : Bool :=
  match Poly4.splitQuad v p with
  | some (c2, c1, c0) =>
    if c2 == [(Mono4.one, 1)] then
      let A := Poly4.neg c1
      let B := Poly4.neg c0
      checkSandwichK A B 0 || checkSandwichK A B 1 || checkSandwichK A B 2 ||
      checkSandwichK A B 3 || checkSandwichK A B 4
    else false
  | none => false

private theorem polyQuadSandwichOne_sound (env : Fin 4 → Nat) (v : Fin 4) (p : Poly4)
    (h : polyQuadSandwichOne v p = true) :
    p.eval env ≠ 0 := by
  simp only [polyQuadSandwichOne] at h
  cases hs : Poly4.splitQuad v p with
  | none => simp [hs] at h
  | some tri =>
    rcases tri with ⟨c2, c1, c0⟩
    simp only [hs] at h
    split at h
    · rename_i hc2
      simp only [beq_iff_eq] at hc2
      have hsp := Poly4.eval_splitQuad env v p c2 c1 c0 hs
      rw [hc2] at hsp
      simp only [Poly4.eval, Mono4.eval_one, Int.add_zero, Int.one_mul] at hsp
      intro hzero
      have heq : (env v : Int) * (env v : Int) =
                 (Poly4.neg c1).eval env * (env v : Int) + (Poly4.neg c0).eval env := by
        rw [Poly4.eval_neg, Poly4.eval_neg, Int.neg_mul]
        omega
      simp only [Bool.or_eq_true] at h
      have useK : ∀ k : Nat, checkSandwichK (Poly4.neg c1) (Poly4.neg c0) k = true → False := by
        intro k hk
        have ⟨hlo, hhi⟩ := checkSandwichK_sound env (Poly4.neg c1) (Poly4.neg c0) k hk
        exact quad_sandwich_int (env v : Int) _ _ (k : Int) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) hlo hhi heq
      rcases h with (((h0 | h1) | h2) | h3) | h4
      · exact useK 0 h0
      · exact useK 1 h1
      · exact useK 2 h2
      · exact useK 3 h3
      · exact useK 4 h4
    · cases h

/-- Check if `a ≠ b` for all variable assignments via quadratic sandwich in variable `v`. -/
def polyQuadSandwich {d : Nat} (hd : d ≤ 3) (v : Fin 4) (a b : Term d) : Bool :=
  let diff := Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))
  polyQuadSandwichOne v diff || polyQuadSandwichOne v (Poly4.neg diff)

theorem polyQuadSandwich_sound {d : Nat} (hd : d ≤ 3) (v : Fin 4) (a b : Term d)
    (h : polyQuadSandwich hd v a b = true) (env : Fin (d + 1) → Nat) :
    a.eval env ≠ b.eval env := by
  simp only [polyQuadSandwich, Bool.or_eq_true] at h
  intro heq
  have ha := Term.eval_toPoly4 hd env a
  have hb := Term.eval_toPoly4 hd env b
  have hdiff : (Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))).eval (padEnv4 hd env) = 0 := by
    rw [Poly4.eval_add, Poly4.eval_neg, ha, hb, heq]; omega
  rcases h with h1 | h2
  · exact polyQuadSandwichOne_sound (padEnv4 hd env) v _ h1 hdiff
  · exact polyQuadSandwichOne_sound (padEnv4 hd env) v _ h2 (by rw [Poly4.eval_neg, hdiff]; rfl)

/-! ## General Polynomial-Shift Quadratic Sandwich (`M*(A+M) < B < (M+1)*(A+M+1)`) -/

private def checkSandwichM (A B M : Poly4) : Bool :=
  let AM := Poly4.add A M
  let M1 := Poly4.addTerm Mono4.one 1 M
  let AM1 := Poly4.addTerm Mono4.one 1 AM
  let lo := Poly4.addTerm Mono4.one (-1) (Poly4.add B (Poly4.neg (Poly4.mul M AM)))
  let hi := Poly4.addTerm Mono4.one (-1) (Poly4.add (Poly4.mul M1 AM1) (Poly4.neg B))
  M.allNonneg && lo.allNonneg && hi.allNonneg

private theorem checkSandwichM_sound (env : Fin 4 → Nat) (A B M : Poly4)
    (h : checkSandwichM A B M = true) :
    0 ≤ M.eval env ∧
    M.eval env * (A.eval env + M.eval env) < B.eval env ∧
    B.eval env < (M.eval env + 1) * (A.eval env + M.eval env + 1) := by
  simp only [checkSandwichM, Bool.and_eq_true] at h
  have hM := Poly4.eval_nonneg env M h.1.1
  have hlo := Poly4.eval_nonneg env _ h.1.2
  have hhi := Poly4.eval_nonneg env _ h.2
  simp only [Poly4.eval_addTerm, Poly4.eval_add, Poly4.eval_neg, Poly4.eval_mul,
             Mono4.eval_one, Int.natCast_one, Int.mul_one] at hlo hhi
  have h1 : 1 + M.eval env = M.eval env + 1 := by omega
  have h2 : 1 + (A.eval env + M.eval env) = A.eval env + M.eval env + 1 := by omega
  rw [h1, h2] at hhi
  exact ⟨hM, by omega, by omega⟩

private def shiftPolyCands : List Poly4 :=
  let x : Poly4 := [(Mono4.var 2, 1)]
  let x1 : Poly4 := [(Mono4.var 1, 1)]
  let c (n : Int) : Poly4 := if n == 0 then [] else [(Mono4.one, n)]
  [ c 0, c 1, c 2, c 3
  , x, Poly4.addTerm Mono4.one 1 x, Poly4.addTerm Mono4.one 2 x, Poly4.addTerm Mono4.one 3 x
  , Poly4.add x x, Poly4.addTerm Mono4.one 1 (Poly4.add x x)
  , x1, Poly4.addTerm Mono4.one 1 x1, Poly4.addTerm Mono4.one 2 x1, Poly4.addTerm Mono4.one 3 x1
  , Poly4.add x1 x1, Poly4.addTerm Mono4.one 1 (Poly4.add x1 x1) ]

def polyQuadSandwichPolyOne (v : Fin 4) (p : Poly4) : Bool :=
  match Poly4.splitQuad v p with
  | some (c2, c1, c0) =>
    if c2 == [(Mono4.one, 1)] then
      let A := Poly4.neg c1
      let B := Poly4.neg c0
      shiftPolyCands.any fun M => checkSandwichM A B M
    else false
  | none => false

private theorem polyQuadSandwichPolyOne_sound (env : Fin 4 → Nat) (v : Fin 4) (p : Poly4)
    (h : polyQuadSandwichPolyOne v p = true) : p.eval env ≠ 0 := by
  simp only [polyQuadSandwichPolyOne] at h
  cases hs : Poly4.splitQuad v p with
  | none => simp [hs] at h
  | some tri =>
    rcases tri with ⟨c2, c1, c0⟩
    simp only [hs] at h
    split at h
    · rename_i hc2
      simp only [beq_iff_eq] at hc2
      simp only [List.any_eq_true] at h
      obtain ⟨M, _, hM⟩ := h
      have hsp := Poly4.eval_splitQuad env v p c2 c1 c0 hs
      rw [hc2] at hsp
      simp only [Poly4.eval, Mono4.eval_one, Int.add_zero, Int.one_mul] at hsp
      intro hzero
      have heq : (env v : Int) * (env v : Int) =
                 (Poly4.neg c1).eval env * (env v : Int) + (Poly4.neg c0).eval env := by
        rw [Poly4.eval_neg, Poly4.eval_neg, Int.neg_mul]; omega
      have ⟨hMnn, hlo, hhi⟩ := checkSandwichM_sound env (Poly4.neg c1) (Poly4.neg c0) M hM
      exact quad_sandwich_int (env v : Int) _ _ (M.eval env) (Int.natCast_nonneg _) hMnn hlo hhi heq
    · cases h

/-- Check if `a ≠ b` via polynomial-shift quadratic sandwich in variable `v`. -/
def polyQuadSandwichPoly {d : Nat} (hd : d ≤ 3) (v : Fin 4) (a b : Term d) : Bool :=
  let diff := Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))
  polyQuadSandwichPolyOne v diff || polyQuadSandwichPolyOne v (Poly4.neg diff)

theorem polyQuadSandwichPoly_sound {d : Nat} (hd : d ≤ 3) (v : Fin 4) (a b : Term d)
    (h : polyQuadSandwichPoly hd v a b = true) (env : Fin (d + 1) → Nat) :
    a.eval env ≠ b.eval env := by
  simp only [polyQuadSandwichPoly, Bool.or_eq_true] at h
  intro heq
  have ha := Term.eval_toPoly4 hd env a
  have hb := Term.eval_toPoly4 hd env b
  have hdiff : (Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))).eval (padEnv4 hd env) = 0 := by
    rw [Poly4.eval_add, Poly4.eval_neg, ha, hb, heq]; omega
  rcases h with h1 | h2
  · exact polyQuadSandwichPolyOne_sound (padEnv4 hd env) v _ h1 hdiff
  · exact polyQuadSandwichPolyOne_sound (padEnv4 hd env) v _ h2 (by rw [Poly4.eval_neg, hdiff]; rfl)

/-! ## Conic Discriminant (`Δ < 0` or `Δ = d * Q²` with `d` non-square, `Q > 0`) -/

private theorem sq_dvd_of_sqfree (d : Nat)
    (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 17)
    (a : Nat) (h : (a * a) % d = 0) : a % d = 0 := by
  have hmod : ((a % d) * (a % d)) % d = 0 := by rw [← Nat.mul_mod]; exact h
  have check : ∀ (k : Nat), (∀ r : Fin k, (r.val * r.val) % k = 0 → r.val = 0) →
      (a % k * (a % k)) % k = 0 → 0 < k → a % k = 0 := by
    intro k hall hm hk
    exact hall ⟨a % k, Nat.mod_lt a hk⟩ hm
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check 2 (by decide) hmod (by omega)
  · exact check 3 (by decide) hmod (by omega)
  · exact check 5 (by decide) hmod (by omega)
  · exact check 6 (by decide) hmod (by omega)
  · exact check 7 (by decide) hmod (by omega)
  · exact check 10 (by decide) hmod (by omega)
  · exact check 13 (by decide) hmod (by omega)
  · exact check 14 (by decide) hmod (by omega)
  · exact check 15 (by decide) hmod (by omega)
  · exact check 17 (by decide) hmod (by omega)

private theorem sq_ne_sqfree_mul_sq_aux (d : Nat)
    (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 17) :
    ∀ n b, b ≤ n → 0 < b → ∀ a, a * a ≠ d * (b * b) := by
  have hd2 : 2 ≤ d := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro n
  induction n with
  | zero => intro b hb hpos; omega
  | succ m ih =>
    intro b hbn hbpos a heq
    have hdvd : (a * a) % d = 0 := by rw [heq, Nat.mul_mod_right]
    have ha0 : a % d = 0 := sq_dvd_of_sqfree d hd a hdvd
    let a' := a / d
    have ha_eq : a = d * a' := by
      have hdiv := Nat.div_add_mod a d
      rw [ha0, Nat.add_zero] at hdiv
      exact hdiv.symm
    have hstep : d * (d * (a' * a')) = d * (b * b) := by
      have : a * a = d * (d * (a' * a')) := by rw [ha_eq]; ac_rfl
      rw [← this, heq]
    have hbb : b * b = d * (a' * a') := (Nat.eq_of_mul_eq_mul_left (by omega) hstep).symm
    have ha'_pos : 0 < a' := by
      match h0 : a' with
      | 0 =>
        simp at hbb
        exact absurd hbb (Nat.mul_ne_zero (by omega) (by omega))
      | _ + 1 => omega
    have ha'_lt : a' < b := by
      rcases Nat.lt_or_ge a' b with hlt | hle
      · exact hlt
      · exfalso
        have hsq : b * b ≤ a' * a' := Nat.mul_le_mul hle hle
        have h2 : 2 * (a' * a') ≤ d * (a' * a') := Nat.mul_le_mul_right _ hd2
        have hpos_sq : 0 < a' * a' := Nat.mul_pos ha'_pos ha'_pos
        omega
    exact ih a' (by omega) ha'_pos b hbb

private theorem sq_ne_nonsq_mul_sq_int (d : Int)
    (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 13 ∨
          d = 14 ∨ d = 15 ∨ d = 17 ∨ d = 18 ∨ d = 20 ∨ d = 24 ∨ d = 28)
    (u v : Int) (hv : 0 < v) : u * u ≠ d * (v * v) := by
  intro h
  have hnat : ∀ (dn : Nat), (d = (dn : Int)) →
      u.natAbs * u.natAbs = dn * (v.natAbs * v.natAbs) := by
    intro dn hdn
    have h1 : ((u.natAbs * u.natAbs : Nat) : Int) = u * u := Int.natAbs_mul_self
    have h2 : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    have h3 : ((u.natAbs * u.natAbs : Nat) : Int) = ((dn * (v.natAbs * v.natAbs) : Nat) : Int) := by
      rw [h1, Int.natCast_mul, ← hdn, h2]; exact h
    exact Int.ofNat.inj h3
  have hvpos : 0 < v.natAbs := by omega
  have useSF : ∀ dn : Nat,
      (dn = 2 ∨ dn = 3 ∨ dn = 5 ∨ dn = 6 ∨ dn = 7 ∨ dn = 10 ∨ dn = 13 ∨ dn = 14 ∨ dn = 15 ∨ dn = 17) →
      ∀ b, 0 < b → u.natAbs * u.natAbs = dn * (b * b) → False := by
    intro dn hdn b hb heq
    exact sq_ne_sqfree_mul_sq_aux dn hdn b b (Nat.le_refl _) hb u.natAbs heq
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useSF 2 (by omega) v.natAbs hvpos (hnat 2 rfl)
  · exact useSF 3 (by omega) v.natAbs hvpos (hnat 3 rfl)
  · exact useSF 5 (by omega) v.natAbs hvpos (hnat 5 rfl)
  · exact useSF 6 (by omega) v.natAbs hvpos (hnat 6 rfl)
  · exact useSF 7 (by omega) v.natAbs hvpos (hnat 7 rfl)
  · have h8 := hnat 8 rfl
    exact useSF 2 (by omega) (2 * v.natAbs) (by omega) (by rw [h8]; ac_rfl)
  · exact useSF 10 (by omega) v.natAbs hvpos (hnat 10 rfl)
  · have h12 := hnat 12 rfl
    exact useSF 3 (by omega) (2 * v.natAbs) (by omega) (by rw [h12]; ac_rfl)
  · exact useSF 13 (by omega) v.natAbs hvpos (hnat 13 rfl)
  · exact useSF 14 (by omega) v.natAbs hvpos (hnat 14 rfl)
  · exact useSF 15 (by omega) v.natAbs hvpos (hnat 15 rfl)
  · exact useSF 17 (by omega) v.natAbs hvpos (hnat 17 rfl)
  · have h18 := hnat 18 rfl
    exact useSF 2 (by omega) (3 * v.natAbs) (by omega) (by rw [h18]; ac_rfl)
  · have h20 := hnat 20 rfl
    exact useSF 5 (by omega) (2 * v.natAbs) (by omega) (by rw [h20]; ac_rfl)
  · have h24 := hnat 24 rfl
    exact useSF 6 (by omega) (2 * v.natAbs) (by omega) (by rw [h24]; ac_rfl)
  · have h28 := hnat 28 rfl
    exact useSF 7 (by omega) (2 * v.natAbs) (by omega) (by rw [h28]; ac_rfl)

private def nonSqList : List Int :=
  [2, 3, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 20, 24, 28]

private def posLinPolyCands : List Poly4 :=
  ([0, 1, 2] : List Nat).flatMap fun vIdx =>
    ([0, 1, 2, 3] : List Int).flatMap fun k1 =>
      ([1, 2, 3, 4] : List Int).map fun k0 =>
        let base : Poly4 := [(Mono4.one, k0)]
        if k1 == 0 then base
        else match vIdx with
          | 0 => Poly4.addTerm (Mono4.var 0) k1 base
          | 1 => Poly4.addTerm (Mono4.var 1) k1 base
          | _ => Poly4.addTerm (Mono4.var 2) k1 base

private theorem posLinPolyCands_pos (env : Fin 4 → Nat) (q : Poly4) (h : q ∈ posLinPolyCands) :
    0 < q.eval env := by
  simp only [posLinPolyCands, List.mem_flatMap, List.mem_map] at h
  obtain ⟨vIdx, _, k1, hk1, k0, hk0, rfl⟩ := h
  have hk0pos : 0 < k0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk0
    rcases hk0 with rfl | rfl | rfl | rfl <;> omega
  have hk1nn : 0 ≤ k1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
    rcases hk1 with rfl | rfl | rfl | rfl <;> omega
  split
  · simp only [Poly4.eval, Mono4.eval_one, Int.natCast_one, Int.mul_one, Int.add_zero]
    exact hk0pos
  · match vIdx with
    | 0 =>
      simp only [Poly4.eval_addTerm, Poly4.eval, Mono4.eval_one, Int.natCast_one, Int.mul_one, Int.add_zero]
      have : 0 ≤ k1 * ((Mono4.var 0).eval env : Int) := Int.mul_nonneg hk1nn (Int.natCast_nonneg _)
      omega
    | 1 =>
      simp only [Poly4.eval_addTerm, Poly4.eval, Mono4.eval_one, Int.natCast_one, Int.mul_one, Int.add_zero]
      have : 0 ≤ k1 * ((Mono4.var 1).eval env : Int) := Int.mul_nonneg hk1nn (Int.natCast_nonneg _)
      omega
    | _ + 2 =>
      simp only [Poly4.eval_addTerm, Poly4.eval, Mono4.eval_one, Int.natCast_one, Int.mul_one, Int.add_zero]
      have : 0 ≤ k1 * ((Mono4.var 2).eval env : Int) := Int.mul_nonneg hk1nn (Int.natCast_nonneg _)
      omega

def polyConicUnsatOne (v : Fin 4) (p : Poly4) : Bool :=
  match Poly4.splitQuad v p with
  | some ([(m2, a)], c1, c0) =>
    if m2 == Mono4.one && decide (0 < a) then
      let fourAc := Poly4.mulTerm Mono4.one (4 * a) c0
      let b2 := Poly4.mul c1 c1
      let negD := Poly4.add fourAc (Poly4.neg b2)
      if negD.allNonneg && negD.hasPosConst then true
      else
        let disc := Poly4.add b2 (Poly4.neg fourAc)
        nonSqList.any fun d =>
          posLinPolyCands.any fun q =>
            (Poly4.add disc (Poly4.neg (Poly4.mulTerm Mono4.one d (Poly4.mul q q)))).isEmpty
    else false
  | _ => false

private theorem polyConicUnsatOne_sound (env : Fin 4 → Nat) (v : Fin 4) (p : Poly4)
    (h : polyConicUnsatOne v p = true) : p.eval env ≠ 0 := by
  simp only [polyConicUnsatOne] at h
  cases hs : Poly4.splitQuad v p with
  | none => simp [hs] at h
  | some tri =>
    rcases tri with ⟨c2, c1, c0⟩
    cases c2 with
    | nil => simp [hs] at h
    | cons hd tl =>
      cases tl with
      | cons _ _ => simp [hs] at h
      | nil =>
        rcases hd with ⟨m2, a⟩
        simp only [hs] at h
        split at h
        · rename_i hma
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hma
          rcases hma with ⟨rfl, ha⟩
          have hsp := Poly4.eval_splitQuad env v p [(Mono4.one, a)] c1 c0 hs
          simp only [Poly4.eval, Mono4.eval_one, Int.natCast_one, Int.mul_one, Int.add_zero] at hsp
          intro hzero
          have hcomp : (2 * a * (env v : Int) + c1.eval env) * (2 * a * (env v : Int) + c1.eval env) =
                       c1.eval env * c1.eval env - 4 * a * c0.eval env := by
            have h0 : a * ((env v : Int) * (env v : Int)) + c1.eval env * (env v : Int) + c0.eval env = 0 := by
              rw [← hsp, hzero]
            have h4 : 4 * a * (a * ((env v : Int) * (env v : Int)) + c1.eval env * (env v : Int) + c0.eval env) = 0 := by
              rw [h0, Int.mul_zero]
            have hexp : (2 * a * (env v : Int) + c1.eval env) * (2 * a * (env v : Int) + c1.eval env) -
                        (c1.eval env * c1.eval env - 4 * a * c0.eval env) =
                        4 * a * (a * ((env v : Int) * (env v : Int)) + c1.eval env * (env v : Int) + c0.eval env) := by
              have e1 : (2 * a * (env v : Int) + c1.eval env) * (2 * a * (env v : Int) + c1.eval env) =
                        4 * a * (a * ((env v : Int) * (env v : Int))) + 4 * a * (c1.eval env * (env v : Int)) +
                        c1.eval env * c1.eval env := by
                rw [Int.add_mul, Int.mul_add, Int.mul_add]
                have t1 : 2 * a * (env v : Int) * (2 * a * (env v : Int)) =
                          4 * a * (a * ((env v : Int) * (env v : Int))) := by
                  have : (2 : Int) * 2 = 4 := rfl
                  calc 2 * a * (env v : Int) * (2 * a * (env v : Int))
                      = (2 * 2) * a * (a * ((env v : Int) * (env v : Int))) := by ac_rfl
                    _ = 4 * a * (a * ((env v : Int) * (env v : Int))) := by rw [this]
                have t2 : 2 * a * (env v : Int) * c1.eval env + c1.eval env * (2 * a * (env v : Int)) =
                          4 * a * (c1.eval env * (env v : Int)) := by
                  have s1 : c1.eval env * (2 * a * (env v : Int)) = 2 * a * (env v : Int) * c1.eval env := Int.mul_comm _ _
                  rw [s1]
                  have : (2 : Int) + 2 = 4 := rfl
                  calc 2 * a * (env v : Int) * c1.eval env + 2 * a * (env v : Int) * c1.eval env
                      = (2 + 2) * (a * (c1.eval env * (env v : Int))) := by
                        rw [Int.add_mul]; congr 1 <;> ac_rfl
                    _ = 4 * a * (c1.eval env * (env v : Int)) := by rw [this, Int.mul_assoc]
                omega
              rw [e1, Int.mul_add, Int.mul_add]; omega
            omega
          split at h
          · rename_i hneg
            simp only [Bool.and_eq_true] at hneg
            have hpos := Poly4.eval_pos env _ hneg.1 hneg.2
            simp only [Poly4.eval_add, Poly4.eval_neg, Poly4.eval_mulTerm, Poly4.eval_mul,
                       Mono4.eval_one, Int.natCast_one, Int.mul_one] at hpos
            have hsq : 0 ≤ (2 * a * (env v : Int) + c1.eval env) * (2 * a * (env v : Int) + c1.eval env) := by
              rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
            omega
          · simp only [List.any_eq_true, List.isEmpty_iff] at h
            obtain ⟨d, hd_mem, q, hq_mem, hemp⟩ := h
            have hev := congrArg (Poly4.eval env) hemp
            simp only [Poly4.eval_add, Poly4.eval_neg, Poly4.eval_mulTerm, Poly4.eval_mul,
                       Mono4.eval_one, Int.natCast_one, Int.mul_one, Poly4.eval] at hev
            have hdisc : c1.eval env * c1.eval env - 4 * a * c0.eval env = d * (q.eval env * q.eval env) := by
              omega
            rw [hdisc] at hcomp
            have hqpos : 0 < q.eval env := posLinPolyCands_pos env q hq_mem
            have hd_disj : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 13 ∨
                           d = 14 ∨ d = 15 ∨ d = 17 ∨ d = 18 ∨ d = 20 ∨ d = 24 ∨ d = 28 := by
              simp only [nonSqList, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
              exact hd_mem
            exact sq_ne_nonsq_mul_sq_int d hd_disj _ _ hqpos hcomp
        · cases h

/-- Check if `a ≠ b` via conic discriminant (`Δ < 0` or `Δ = d * Q²` with `d` non-square, `Q > 0`). -/
def polyConicUnsat {d : Nat} (hd : d ≤ 3) (v : Fin 4) (a b : Term d) : Bool :=
  let diff := Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))
  polyConicUnsatOne v diff || polyConicUnsatOne v (Poly4.neg diff)

theorem polyConicUnsat_sound {d : Nat} (hd : d ≤ 3) (v : Fin 4) (a b : Term d)
    (h : polyConicUnsat hd v a b = true) (env : Fin (d + 1) → Nat) :
    a.eval env ≠ b.eval env := by
  simp only [polyConicUnsat, Bool.or_eq_true] at h
  intro heq
  have ha := Term.eval_toPoly4 hd env a
  have hb := Term.eval_toPoly4 hd env b
  have hdiff : (Poly4.add (a.toPoly4 hd) (Poly4.neg (b.toPoly4 hd))).eval (padEnv4 hd env) = 0 := by
    rw [Poly4.eval_add, Poly4.eval_neg, ha, hb, heq]; omega
  rcases h with h1 | h2
  · exact polyConicUnsatOne_sound (padEnv4 hd env) v _ h1 hdiff
  · exact polyConicUnsatOne_sound (padEnv4 hd env) v _ h2 (by rw [Poly4.eval_neg, hdiff]; rfl)

end RayoFOA
