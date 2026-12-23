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

end RayoFOA
