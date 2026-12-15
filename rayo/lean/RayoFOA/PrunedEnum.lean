import RayoFOA.Defs
import RayoFOA.Enum
import RayoFOA.Deciders.FreeVar

/-!
# Proven-Sound Pruned Enumerator (`PrunedEnum`)

Enumerates a drastically smaller subset of terms and formulas while proving
`IsSoundCover n (enumPrunedCover n)`: every unique solution of any size-`n`
formula is also uniquely defined by some formula in `enumPrunedCover n`.

Pruning rules proved sound here:
1. Term identities: skip `0 + t`, `t + 0`, `0 * t`, `t * 0`, `S(0) * t`, `t * S(0)`.
2. Commutativity: canonical ordering `(size, cmp)` on `+`, `*`, `=`, `∧`.
3. Reflexivity / idempotence: skip `t = t` (replaced by `0 = 0` of size 3) and `a ∧ a`.
4. Double negation: skip `¬(¬φ)`.
5. Unused existential: skip `∃y. φ` when `y` does not occur in `φ`.
6. Top-level free variable: filter `d = 0` formulas by `Formula.usesFreeVar`.

All definitions are structurally recursive on `s : Nat` so `enumPrunedCover`
reduces directly in Lean's kernel.
-/

namespace RayoFOA

/-! ## Canonical structural ordering on `Term` and `Formula` -/

def Term.cmp {d : Nat} : Term d → Term d → Ordering
  | .zero, .zero => .eq
  | .zero, _ => .lt
  | _, .zero => .gt
  | .var i, .var j => compare i.val j.val
  | .var _, _ => .lt
  | _, .var _ => .gt
  | .succ a, .succ b => a.cmp b
  | .succ _, _ => .lt
  | _, .succ _ => .gt
  | .add a1 b1, .add a2 b2 =>
    match a1.cmp a2 with
    | .eq => b1.cmp b2
    | o => o
  | .add _ _, _ => .lt
  | _, .add _ _ => .gt
  | .mul a1 b1, .mul a2 b2 =>
    match a1.cmp a2 with
    | .eq => b1.cmp b2
    | o => o

theorem Term.cmp_eq_iff {d : Nat} (a b : Term d) : a.cmp b = .eq → a = b := by
  induction a generalizing b with
  | zero => cases b <;> simp [Term.cmp]
  | var i =>
    cases b with
    | var j =>
      simp only [Term.cmp]
      intro h
      have : i.val = j.val := by
        simp [compare, compareOfLessAndEq] at h
        split at h
        · contradiction
        · split at h
          · assumption
          · contradiction
      exact congrArg Term.var (Fin.ext this)
    | _ => simp [Term.cmp]
  | succ a ih =>
    cases b with
    | succ b => intro h; exact congrArg Term.succ (ih b h)
    | _ => simp [Term.cmp]
  | add a1 b1 iha ihb =>
    cases b with
    | add a2 b2 =>
      simp only [Term.cmp]
      cases h1 : a1.cmp a2 with
      | eq => intro h2; rw [iha a2 h1, ihb b2 h2]
      | lt => intro h; contradiction
      | gt => intro h; contradiction
    | _ => simp [Term.cmp]
  | mul a1 b1 iha ihb =>
    cases b with
    | mul a2 b2 =>
      simp only [Term.cmp]
      cases h1 : a1.cmp a2 with
      | eq => intro h2; rw [iha a2 h1, ihb b2 h2]
      | lt => intro h; contradiction
      | gt => intro h; contradiction
    | _ => simp [Term.cmp]

theorem Term.cmp_gt_iff_lt {d : Nat} (a b : Term d) : a.cmp b = .gt → b.cmp a = .lt := by
  induction a generalizing b with
  | zero => cases b <;> simp [Term.cmp]
  | var i =>
    cases b with
    | var j =>
      simp only [Term.cmp, compare, compareOfLessAndEq]
      intro h
      split at h
      · contradiction
      · split at h
        · contradiction
        · split
          · rfl
          · omega
    | _ => simp [Term.cmp]
  | succ a ih =>
    cases b with
    | succ b => exact ih b
    | _ => simp [Term.cmp]
  | add a1 b1 iha ihb =>
    cases b with
    | add a2 b2 =>
      simp only [Term.cmp]
      cases h1 : a1.cmp a2 with
      | eq =>
        have heq := Term.cmp_eq_iff a1 a2 h1
        subst heq
        intro h2
        have hself : a1.cmp a1 = .eq := h1
        rw [hself]
        exact ihb b2 h2
      | lt => intro h; contradiction
      | gt =>
        intro _
        rw [iha a2 h1]
    | _ => simp [Term.cmp]
  | mul a1 b1 iha ihb =>
    cases b with
    | mul a2 b2 =>
      simp only [Term.cmp]
      cases h1 : a1.cmp a2 with
      | eq =>
        have heq := Term.cmp_eq_iff a1 a2 h1
        subst heq
        intro h2
        have hself : a1.cmp a1 = .eq := h1
        rw [hself]
        exact ihb b2 h2
      | lt => intro h; contradiction
      | gt =>
        intro _
        rw [iha a2 h1]
    | _ => simp [Term.cmp]

theorem Term.cmp_trichotomy {d : Nat} (a b : Term d) :
    a = b ∨ a.cmp b = .lt ∨ b.cmp a = .lt := by
  cases h : a.cmp b with
  | eq => exact Or.inl (Term.cmp_eq_iff a b h)
  | lt => exact Or.inr (Or.inl rfl)
  | gt => exact Or.inr (Or.inr (Term.cmp_gt_iff_lt a b h))

def Formula.cmp {d : Nat} : Formula d → Formula d → Ordering
  | .eq a1 b1, .eq a2 b2 =>
    match a1.cmp a2 with
    | .eq => b1.cmp b2
    | o => o
  | .eq _ _, _ => .lt
  | _, .eq _ _ => .gt
  | .not f1, .not f2 => f1.cmp f2
  | .not _, _ => .lt
  | _, .not _ => .gt
  | .and a1 b1, .and a2 b2 =>
    match a1.cmp a2 with
    | .eq => b1.cmp b2
    | o => o
  | .and _ _, _ => .lt
  | _, .and _ _ => .gt
  | .ex f1, .ex f2 => f1.cmp f2

theorem Formula.cmp_eq_iff {d : Nat} (a b : Formula d) : a.cmp b = .eq → a = b := by
  induction a with
  | eq a1 b1 =>
    cases b with
    | eq a2 b2 =>
      simp only [Formula.cmp]
      cases h1 : a1.cmp a2 with
      | eq => intro h2; rw [Term.cmp_eq_iff a1 a2 h1, Term.cmp_eq_iff b1 b2 h2]
      | lt => intro h; contradiction
      | gt => intro h; contradiction
    | _ => simp [Formula.cmp]
  | not f1 ih =>
    cases b with
    | not f2 => intro h; exact congrArg Formula.not (ih f2 h)
    | _ => simp [Formula.cmp]
  | and a1 b1 iha ihb =>
    cases b with
    | and a2 b2 =>
      simp only [Formula.cmp]
      cases h1 : a1.cmp a2 with
      | eq => intro h2; rw [iha a2 h1, ihb b2 h2]
      | lt => intro h; contradiction
      | gt => intro h; contradiction
    | _ => simp [Formula.cmp]
  | ex f1 ih =>
    cases b with
    | ex f2 => intro h; exact congrArg Formula.ex (ih f2 h)
    | _ => simp [Formula.cmp]

theorem Formula.cmp_gt_iff_lt {d : Nat} (a b : Formula d) : a.cmp b = .gt → b.cmp a = .lt := by
  induction a with
  | eq a1 b1 =>
    cases b with
    | eq a2 b2 =>
      simp only [Formula.cmp]
      cases h1 : a1.cmp a2 with
      | eq =>
        have heq := Term.cmp_eq_iff a1 a2 h1
        subst heq
        intro h2
        rw [h1]
        exact Term.cmp_gt_iff_lt b1 b2 h2
      | lt => intro h; contradiction
      | gt => intro _; rw [Term.cmp_gt_iff_lt a1 a2 h1]
    | _ => simp [Formula.cmp]
  | not f1 ih =>
    cases b with
    | not f2 => exact ih f2
    | _ => simp [Formula.cmp]
  | and a1 b1 iha ihb =>
    cases b with
    | and a2 b2 =>
      simp only [Formula.cmp]
      cases h1 : a1.cmp a2 with
      | eq =>
        have heq := Formula.cmp_eq_iff a1 a2 h1
        subst heq
        intro h2
        rw [h1]
        exact ihb b2 h2
      | lt => intro h; contradiction
      | gt => intro _; rw [iha a2 h1]
    | _ => simp [Formula.cmp]
  | ex f1 ih =>
    cases b with
    | ex f2 => exact ih f2
    | _ => simp [Formula.cmp]

theorem Formula.cmp_trichotomy {d : Nat} (a b : Formula d) :
    a = b ∨ a.cmp b = .lt ∨ b.cmp a = .lt := by
  cases h : a.cmp b with
  | eq => exact Or.inl (Formula.cmp_eq_iff a b h)
  | lt => exact Or.inr (Or.inl rfl)
  | gt => exact Or.inr (Or.inr (Formula.cmp_gt_iff_lt a b h))

/-! ## Lowering (removing an unused bound variable) -/

theorem Term.cmp_self_ne_gt {d : Nat} (a : Term d) : a.cmp a ≠ .gt := by
  intro h
  have hlt := Term.cmp_gt_iff_lt a a h
  rw [h] at hlt
  contradiction

/-- Insert value `v` at de Bruijn index `k` in environment `env`. -/
def insertEnv {d : Nat} (k : Nat) (v : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 2) → Nat
  | ⟨i, hi⟩ =>
    if i < k then
      if hlt' : i < d + 1 then env ⟨i, hlt'⟩ else 0
    else if i = k then
      v
    else
      env ⟨i - 1, by omega⟩

private theorem insertEnv_zero {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    insertEnv 0 v env = extendEnv v env := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [insertEnv, extendEnv]
  | succ j => simp [insertEnv, extendEnv]

private theorem extendEnv_insertEnv {d : Nat} (k v u : Nat) (env : Fin (d + 1) → Nat) :
    extendEnv u (insertEnv k v env) = insertEnv (k + 1) v (extendEnv u env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [extendEnv, insertEnv]
  | succ j =>
    simp only [extendEnv, insertEnv]
    split
    · rename_i hlt
      have hlt' : j + 1 < k + 1 := by omega
      simp only [hlt', ↓reduceIte]
      split
      · rename_i hj
        have hj' : j + 1 < d + 1 + 1 := by omega
        simp [hj']
      · rename_i hj
        have hj' : ¬ (j + 1 < d + 1 + 1) := by omega
        simp [hj']
    · rename_i hge
      split
      · rename_i heq
        have h2 : j + 1 = k + 1 := by omega
        simp [h2]
      · rename_i hne
        have h1 : ¬ (j + 1 < k + 1) := by omega
        have h2 : ¬ (j + 1 = k + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        cases j with
        | zero => omega
        | succ j' => simp

/-- Lower `t : Term (d + 1)` to `Term d` by removing variable index `k` if unused. -/
def Term.lowerAt {d : Nat} (k : Nat) : Term (d + 1) → Option (Term d)
  | .zero => some .zero
  | .var ⟨i, hi⟩ =>
    if hlt : i < k then
      if hlt' : i < d + 1 then some (.var ⟨i, hlt'⟩) else none
    else if i == k then
      none
    else
      some (.var ⟨i - 1, by omega⟩)
  | .succ t => (t.lowerAt k).map .succ
  | .add a b =>
    match a.lowerAt k, b.lowerAt k with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match a.lowerAt k, b.lowerAt k with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

theorem Term.lowerAt_size {d : Nat} (k : Nat) (t : Term (d + 1)) (t' : Term d)
    (h : t.lowerAt k = some t') : t'.size = t.size := by
  induction t generalizing t' with
  | zero => simp [Term.lowerAt] at h; subst h; rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    simp only [Term.lowerAt] at h
    split at h
    · split at h
      · simp at h; subst h; rfl
      · simp at h
    · split at h
      · simp at h
      · simp at h; subst h; rfl
  | succ t ih =>
    simp only [Term.lowerAt, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp [Term.size, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.size, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.size, iha a' ha, ihb b' hb]

theorem Term.lowerAt_eval {d : Nat} (k : Nat) (t : Term (d + 1)) (t' : Term d)
    (v : Nat) (env : Fin (d + 1) → Nat)
    (h : t.lowerAt k = some t') :
    t'.eval env = t.eval (insertEnv k v env) := by
  induction t generalizing t' with
  | zero => simp [Term.lowerAt] at h; subst h; rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    simp only [Term.lowerAt] at h
    split at h
    · rename_i hlt
      split at h
      · rename_i hlt'
        simp at h; subst h
        simp [Term.eval, insertEnv, hlt, hlt']
      · simp at h
    · rename_i hge
      split at h
      · simp at h
      · rename_i hne
        simp at h; subst h
        have hne' : idx ≠ k := by intro heq; simp [heq] at hne
        simp [Term.eval, insertEnv, hge, hne']
  | succ t ih =>
    simp only [Term.lowerAt, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp [Term.eval, ih s' hs']
  | add a b iha ihb =>
    simp only [Term.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [Term.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Term.eval, iha a' ha, ihb b' hb]

/-- Lower `φ : Formula (d + 1)` to `Formula d` by removing variable index `k` if unused. -/
def Formula.lowerAt {d : Nat} (k : Nat) : Formula (d + 1) → Option (Formula d)
  | .eq a b =>
    match a.lowerAt k, b.lowerAt k with
    | some a', some b' => some (.eq a' b')
    | _, _ => none
  | .not f => (f.lowerAt k).map .not
  | .and a b =>
    match a.lowerAt k, b.lowerAt k with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .ex f => (f.lowerAt (k + 1)).map .ex

theorem Formula.lowerAt_size {d : Nat} (k : Nat) :
    ∀ (φ : Formula (d + 1)) (φ' : Formula d), φ.lowerAt k = some φ' → φ'.size = φ.size
  | .eq a b, φ', h => by
    simp only [Formula.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Formula.size, Term.lowerAt_size k a a' ha, Term.lowerAt_size k b b' hb]
  | .not f, φ', h => by
    simp only [Formula.lowerAt, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp [Formula.size, Formula.lowerAt_size k f f' hf']
  | .and a b, φ', h => by
    simp only [Formula.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Formula.size, Formula.lowerAt_size k a a' ha, Formula.lowerAt_size k b b' hb]
  | .ex f, φ', h => by
    simp only [Formula.lowerAt, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp [Formula.size, Formula.lowerAt_size (k + 1) f f' hf']

theorem Formula.lowerAt_eval {d : Nat} (k : Nat) :
    ∀ (φ : Formula (d + 1)) (φ' : Formula d) (v : Nat) (env : Fin (d + 1) → Nat),
      φ.lowerAt k = some φ' → (φ'.eval env ↔ φ.eval (insertEnv k v env))
  | .eq a b, φ', v, env, h => by
    simp only [Formula.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp [Formula.eval, Term.lowerAt_eval k a a' v env ha, Term.lowerAt_eval k b b' v env hb]
  | .not f, φ', v, env, h => by
    simp only [Formula.lowerAt, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp only [Formula.eval]
    exact not_congr (Formula.lowerAt_eval k f f' v env hf')
  | .and a b, φ', v, env, h => by
    simp only [Formula.lowerAt] at h
    cases ha : a.lowerAt k with
    | none => simp [ha] at h
    | some a' =>
      cases hb : b.lowerAt k with
      | none => simp [ha, hb] at h
      | some b' =>
        simp [ha, hb] at h; subst h
        simp only [Formula.eval]
        exact and_congr (Formula.lowerAt_eval k a a' v env ha) (Formula.lowerAt_eval k b b' v env hb)
  | .ex f, φ', v, env, h => by
    simp only [Formula.lowerAt, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    simp only [Formula.eval]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [extendEnv_insertEnv]
      exact (Formula.lowerAt_eval (k + 1) f f' v (extendEnv u env) hf').mp hu
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [extendEnv_insertEnv] at hu
      exact (Formula.lowerAt_eval (k + 1) f f' v (extendEnv u env) hf').mpr hu

/-- Structurally recursive check whether de Bruijn index `k` occurs in `t`. -/
def Term.usesVarAt {d : Nat} (k : Nat) : Term d → Bool
  | .zero => false
  | .var i => i.val == k
  | .succ t => t.usesVarAt k
  | .add a b => a.usesVarAt k || b.usesVarAt k
  | .mul a b => a.usesVarAt k || b.usesVarAt k

/-- Structurally recursive check whether de Bruijn index `k` occurs in `φ`.
    Purely structural on free `{d : Nat}` so it reduces directly in Lean's kernel. -/
def Formula.usesVarAt {d : Nat} (k : Nat) : Formula d → Bool
  | .eq a b => a.usesVarAt k || b.usesVarAt k
  | .not f => f.usesVarAt k
  | .and a b => a.usesVarAt k || b.usesVarAt k
  | .ex f => f.usesVarAt (k + 1)

theorem Term.lowerAt_of_not_usesVarAt {d : Nat} (k : Nat) (hk : k ≤ d + 1) (t : Term (d + 1))
    (h : t.usesVarAt k = false) : ∃ t', t.lowerAt k = some t' := by
  induction t with
  | zero => exact ⟨.zero, rfl⟩
  | var i =>
    rcases i with ⟨idx, hidx⟩
    simp only [Term.usesVarAt, beq_eq_false_iff_ne] at h
    simp only [Term.lowerAt]
    split
    · rename_i hlt
      have hlt' : idx < d + 1 := by omega
      exact ⟨.var ⟨idx, hlt'⟩, by simp [hlt']⟩
    · have hne : (idx == k) = false := beq_eq_false_iff_ne.mpr h
      simp [hne]
  | succ t ih =>
    obtain ⟨t', ht'⟩ := ih h
    exact ⟨.succ t', by simp [Term.lowerAt, ht']⟩
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    obtain ⟨a', ha'⟩ := iha h.1
    obtain ⟨b', hb'⟩ := ihb h.2
    exact ⟨.add a' b', by simp [Term.lowerAt, ha', hb']⟩
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    obtain ⟨a', ha'⟩ := iha h.1
    obtain ⟨b', hb'⟩ := ihb h.2
    exact ⟨.mul a' b', by simp [Term.lowerAt, ha', hb']⟩

theorem Formula.lowerAt_of_not_usesVarAt {d : Nat} (k : Nat) :
    k ≤ d + 1 → ∀ (φ : Formula (d + 1)),
      φ.usesVarAt k = false → ∃ φ', φ.lowerAt k = some φ'
  | hk, .eq a b, h => by
    simp only [Formula.usesVarAt, Bool.or_eq_false_iff] at h
    obtain ⟨a', ha'⟩ := Term.lowerAt_of_not_usesVarAt k hk a h.1
    obtain ⟨b', hb'⟩ := Term.lowerAt_of_not_usesVarAt k hk b h.2
    exact ⟨.eq a' b', by simp [Formula.lowerAt, ha', hb']⟩
  | hk, .not f, h => by
    obtain ⟨f', hf'⟩ := Formula.lowerAt_of_not_usesVarAt k hk f h
    exact ⟨.not f', by simp [Formula.lowerAt, hf']⟩
  | hk, .and a b, h => by
    simp only [Formula.usesVarAt, Bool.or_eq_false_iff] at h
    obtain ⟨a', ha'⟩ := Formula.lowerAt_of_not_usesVarAt k hk a h.1
    obtain ⟨b', hb'⟩ := Formula.lowerAt_of_not_usesVarAt k hk b h.2
    exact ⟨.and a' b', by simp [Formula.lowerAt, ha', hb']⟩
  | _hk, .ex f, h => by
    obtain ⟨f', hf'⟩ := Formula.lowerAt_of_not_usesVarAt (k + 1) (by omega) f h
    exact ⟨.ex f', by simp [Formula.lowerAt, hf']⟩

/-! ## Pruned Term & Formula Enumerators -/

def Term.isZero {d : Nat} : Term d → Bool
  | .zero => true
  | _ => false

def Term.isOne {d : Nat} : Term d → Bool
  | .succ .zero => true
  | _ => false

def Term.isSucc {d : Nat} : Term d → Bool
  | .succ _ => true
  | _ => false

def Formula.isNot {d : Nat} : Formula d → Bool
  | .not _ => true
  | _ => false

def Formula.isTautZero {d : Nat} : Formula d → Bool
  | .eq .zero .zero => true
  | _ => false

def Formula.isSplittableAnd {d : Nat} : Formula d → Bool
  | .and a b => !a.usesVarAt 0 || !b.usesVarAt 0
  | _ => false

/-- Build table `[L_0, ..., L_s]` of pruned terms at depth `d` of exact size `0..s`.
    Prunes `0+t`, `0*t`, `1*t`, `S(a)+b`, `a+S(b)`, and commutes `+`, `*`. -/
def enumPrunedTermsTable (d : Nat) : Nat → List (List (Term d))
  | 0 => [[]]
  | 1 => [[], .zero :: (List.finRange (d + 1)).map .var]
  | s' + 2 =>
    let prev := enumPrunedTermsTable d (s' + 1)
    let succs := (prev.getD (s' + 1) []).map .succ
    let bins := (List.range ((s' + 1) / 2 + 1)).flatMap fun sa =>
      let sb := s' + 1 - sa
      (prev.getD sa []).flatMap fun a =>
        if a.isZero then []
        else
          (prev.getD sb []).flatMap fun b =>
            if b.isZero then []
            else if sa < sb || a.cmp b != .gt then
              let addList := if a.isSucc || b.isSucc then [] else [.add a b]
              let mulList := if a.isOne || b.isOne then [] else [.mul a b]
              addList ++ mulList
            else []
    prev ++ [succs ++ bins]

def enumPrunedTerms (d s : Nat) : List (Term d) :=
  (enumPrunedTermsTable d s).getD s []

private theorem enumPrunedTermsTable_length (d : Nat) :
    ∀ s : Nat, (enumPrunedTermsTable d s).length = s + 1
  | 0 => rfl
  | 1 => rfl
  | s' + 2 => by simp [enumPrunedTermsTable, enumPrunedTermsTable_length d (s' + 1)]

private theorem enumPrunedTermsTable_prefix (d : Nat) :
    ∀ (s i : Nat), i ≤ s →
      (enumPrunedTermsTable d s).getD i [] = (enumPrunedTermsTable d i).getD i []
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | 1, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have : i = 0 := by omega
      subst this; rfl
  | s' + 2, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hle : i ≤ s' + 1 := Nat.le_of_lt_succ hlt
      have hlen : i < (enumPrunedTermsTable d (s' + 1)).length := by
        rw [enumPrunedTermsTable_length]; omega
      simp only [enumPrunedTermsTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact enumPrunedTermsTable_prefix d (s' + 1) i hle

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem enumPrunedTerms_step (d s' : Nat) :
    enumPrunedTerms d (s' + 2) =
      (enumPrunedTerms d (s' + 1)).map .succ ++
      (List.range ((s' + 1) / 2 + 1)).flatMap fun sa =>
        let sb := s' + 1 - sa
        (enumPrunedTerms d sa).flatMap fun a =>
          if a.isZero then []
          else
            (enumPrunedTerms d sb).flatMap fun b =>
              if b.isZero then []
              else if sa < sb || a.cmp b != .gt then
                let addList := if a.isSucc || b.isSucc then [] else [.add a b]
                let mulList := if a.isOne || b.isOne then [] else [.mul a b]
                addList ++ mulList
              else [] := by
  simp only [enumPrunedTerms, enumPrunedTermsTable]
  have hlen : (enumPrunedTermsTable d (s' + 1)).length = s' + 2 :=
    enumPrunedTermsTable_length d (s' + 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  apply congrArg (List.map Term.succ ((enumPrunedTermsTable d (s' + 1)).getD (s' + 1) []) ++ ·)
  apply flatMap_congr
  intro sa hsa
  rw [List.mem_range] at hsa
  rw [enumPrunedTermsTable_prefix d (s' + 1) sa (by omega)]
  apply flatMap_congr
  intro a _
  split
  · rfl
  · rw [enumPrunedTermsTable_prefix d (s' + 1) (s' + 1 - sa) (by omega)]

/-- Strong induction on size: every term `t` has an equivalent pruned term `t'`
    of size `≤ t.size`. -/
theorem exists_prunedTerm_aux {d : Nat} :
    ∀ (bound : Nat) (t : Term d), t.size ≤ bound →
      ∃ s' ≤ t.size, ∃ t' ∈ enumPrunedTerms d s', t'.size = s' ∧
        ∀ env, t'.eval env = t.eval env
  | 0, t, h => by have := t.size_pos; omega
  | bound + 1, t, hbound => by
    cases t with
    | zero =>
      refine ⟨1, Nat.le_refl 1, .zero, ?_, rfl, fun _ => rfl⟩
      simp [enumPrunedTerms, enumPrunedTermsTable]
    | var i =>
      refine ⟨1, Nat.le_refl 1, .var i, ?_, rfl, fun _ => rfl⟩
      simp [enumPrunedTerms, enumPrunedTermsTable]
    | succ t =>
      have htb : t.size ≤ bound := by simp [Term.size] at hbound; omega
      obtain ⟨s', hs', t', ht', hsz, hev⟩ := exists_prunedTerm_aux bound t htb
      have hpos : 0 < s' := hsz ▸ t'.size_pos
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      refine ⟨k + 2, by simp [Term.size]; omega, .succ t', ?_, by simp [Term.size, hsz]; omega, ?_⟩
      · rw [enumPrunedTerms_step]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t', ht', rfl⟩)
      · intro env; simp [Term.eval, hev env]
    | add a b =>
      have ha_pos := a.size_pos
      have hb_pos := b.size_pos
      have hab : a.size ≤ bound := by simp [Term.size] at hbound; omega
      have hbb : b.size ≤ bound := by simp [Term.size] at hbound; omega
      obtain ⟨sa, hsa, a', ha', hsza, heva⟩ := exists_prunedTerm_aux bound a hab
      obtain ⟨sb, hsb, b', hb', hszb, hevb⟩ := exists_prunedTerm_aux bound b hbb
      by_cases haz : a'.isZero = true
      · cases a' with
        | zero =>
          refine ⟨sb, by simp [Term.size]; omega, b', hb', hszb, ?_⟩
          intro env; simp [Term.eval, ← heva env, ← hevb env]
        | _ => simp [Term.isZero] at haz
      · by_cases hbz : b'.isZero = true
        · cases b' with
          | zero =>
            refine ⟨sa, by simp [Term.size]; omega, a', ha', hsza, ?_⟩
            intro env; simp [Term.eval, ← heva env, ← hevb env]
          | _ => simp [Term.isZero] at hbz
        · by_cases has : a'.isSucc = true
          · cases a' with
            | succ a'' =>
              have hsmall : (Term.add a'' b').size ≤ bound := by
                simp [Term.size] at hsza hszb hbound ⊢; omega
              obtain ⟨su, hsu, u, hu, hszu, hevu⟩ := exists_prunedTerm_aux bound (.add a'' b') hsmall
              have hupos : 0 < su := hszu ▸ u.size_pos
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hupos)
              refine ⟨k + 2, by simp [Term.size] at hsza hszb hsu ⊢; omega,
                .succ u, ?_, by simp [Term.size, hszu]; omega, ?_⟩
              · rw [enumPrunedTerms_step]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
              · intro env
                simp only [Term.eval, hevu env, ← heva env, ← hevb env]
                omega
            | _ => simp [Term.isSucc] at has
          · by_cases hbs : b'.isSucc = true
            · cases b' with
              | succ b'' =>
                have hsmall : (Term.add a' b'').size ≤ bound := by
                  simp [Term.size] at hsza hszb hbound ⊢; omega
                obtain ⟨su, hsu, u, hu, hszu, hevu⟩ := exists_prunedTerm_aux bound (.add a' b'') hsmall
                have hupos : 0 < su := hszu ▸ u.size_pos
                obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hupos)
                refine ⟨k + 2, by simp [Term.size] at hsza hszb hsu ⊢; omega,
                  .succ u, ?_, by simp [Term.size, hszu]; omega, ?_⟩
                · rw [enumPrunedTerms_step]
                  exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
                · intro env
                  simp only [Term.eval, hevu env, ← heva env, ← hevb env]
                  omega
              | _ => simp [Term.isSucc] at hbs
            · have hapos : 0 < sa := hsza ▸ a'.size_pos
              have hbpos : 0 < sb := hszb ▸ b'.size_pos
              have haz' : a'.isZero = false := Bool.eq_false_iff.mpr haz
              have hbz' : b'.isZero = false := Bool.eq_false_iff.mpr hbz
              have has' : a'.isSucc = false := Bool.eq_false_iff.mpr has
              have hbs' : b'.isSucc = false := Bool.eq_false_iff.mpr hbs
              have emit : ∀ (su sv : Nat) (u v : Term d),
                  su + sv = sa + sb →
                  u ∈ enumPrunedTerms d su → v ∈ enumPrunedTerms d sv →
                  u.size = su → v.size = sv →
                  u.isZero = false → v.isZero = false →
                  u.isSucc = false → v.isSucc = false →
                  su ≤ sv → (su < sv ∨ u.cmp v ≠ .gt) →
                  (∀ env, u.eval env + v.eval env = a.eval env + b.eval env) →
                  ∃ s' ≤ (Term.add a b).size, ∃ t' ∈ enumPrunedTerms d s',
                    t'.size = s' ∧ ∀ env, t'.eval env = (Term.add a b).eval env := by
                intro su sv u v hss hu hv hszu hszv huz hvz hus hvs hle hord hev_uv
                refine ⟨su + sv + 1, by simp [Term.size]; omega, .add u v, ?_,
                  by simp [Term.size, hszu, hszv]; omega, fun env => by simpa [Term.eval] using hev_uv env⟩
                have hstep : su + sv + 1 = (su + sv - 1) + 2 := by omega
                rw [hstep, enumPrunedTerms_step]
                apply List.mem_append_right
                rw [List.mem_flatMap]
                refine ⟨su, List.mem_range.mpr (by omega), ?_⟩
                rw [List.mem_flatMap]
                refine ⟨u, hu, ?_⟩
                simp only [huz, Bool.false_eq_true, ↓reduceIte]
                rw [List.mem_flatMap]
                have hrem : su + sv - 1 + 1 - su = sv := by omega
                refine ⟨v, by simpa [hrem] using hv, ?_⟩
                simp only [hvz, Bool.false_eq_true, ↓reduceIte]
                have hcond : (decide (su < su + sv - 1 + 1 - su) || (u.cmp v != .gt)) = true := by
                  rw [hrem]
                  rcases hord with hlt | hcmp
                  · simp [hlt]
                  · simp [hcmp]
                simp only [hcond, ↓reduceIte, hus, hvs, Bool.or_self, Bool.false_eq_true]
                simp
              rcases Nat.lt_trichotomy sa sb with hlt | rfl | hgt
              · exact emit sa sb a' b' rfl ha' hb' hsza hszb haz' hbz' has' hbs' (by omega) (Or.inl hlt)
                  (fun env => by rw [heva env, hevb env])
              · rcases Term.cmp_trichotomy a' b' with rfl | hlt | hlt
                · exact emit sa sa a' a' rfl ha' hb' hsza hszb haz' hbz' has' hbs' (Nat.le_refl _)
                    (Or.inr (Term.cmp_self_ne_gt a'))
                    (fun env => by have h1 := heva env; have h2 := hevb env; exact h1 ▸ h2 ▸ rfl)
                · exact emit sa sa a' b' rfl ha' hb' hsza hszb haz' hbz' has' hbs' (Nat.le_refl _)
                    (Or.inr (by simp [hlt])) (fun env => by rw [heva env, hevb env])
                · exact emit sa sa b' a' rfl hb' ha' hszb hsza hbz' haz' hbs' has' (Nat.le_refl _)
                    (Or.inr (by simp [hlt])) (fun env => by rw [heva env, hevb env, Nat.add_comm])
              · exact emit sb sa b' a' (Nat.add_comm sb sa) hb' ha' hszb hsza hbz' haz' hbs' has' (by omega)
                  (Or.inl hgt) (fun env => by rw [heva env, hevb env, Nat.add_comm])
    | mul a b =>
      have ha_pos := a.size_pos
      have hb_pos := b.size_pos
      have hab : a.size ≤ bound := by simp [Term.size] at hbound; omega
      have hbb : b.size ≤ bound := by simp [Term.size] at hbound; omega
      obtain ⟨sa, hsa, a', ha', hsza, heva⟩ := exists_prunedTerm_aux bound a hab
      obtain ⟨sb, hsb, b', hb', hszb, hevb⟩ := exists_prunedTerm_aux bound b hbb
      by_cases haz : a'.isZero = true
      · cases a' with
        | zero =>
          refine ⟨1, by simp [Term.size]; omega,
            .zero, by simp [enumPrunedTerms, enumPrunedTermsTable], rfl, ?_⟩
          intro env; simp [Term.eval, ← heva env]
        | _ => simp [Term.isZero] at haz
      · by_cases hbz : b'.isZero = true
        · cases b' with
          | zero =>
            refine ⟨1, by simp [Term.size]; omega,
              .zero, by simp [enumPrunedTerms, enumPrunedTermsTable], rfl, ?_⟩
            intro env; simp [Term.eval, ← hevb env]
          | _ => simp [Term.isZero] at hbz
        · by_cases ha1 : a'.isOne = true
          · cases a' with
            | succ z =>
              cases z with
              | zero =>
                refine ⟨sb, by simp [Term.size]; omega, b', hb', hszb, ?_⟩
                intro env; simp [Term.eval, ← heva env, ← hevb env]
              | _ => simp [Term.isOne] at ha1
            | _ => simp [Term.isOne] at ha1
          · by_cases hb1 : b'.isOne = true
            · cases b' with
              | succ z =>
                cases z with
                | zero =>
                  refine ⟨sa, by simp [Term.size]; omega, a', ha', hsza, ?_⟩
                  intro env; simp [Term.eval, ← heva env, ← hevb env]
                | _ => simp [Term.isOne] at hb1
              | _ => simp [Term.isOne] at hb1
            · have hapos : 0 < sa := hsza ▸ a'.size_pos
              have hbpos : 0 < sb := hszb ▸ b'.size_pos
              have haz' : a'.isZero = false := Bool.eq_false_iff.mpr haz
              have hbz' : b'.isZero = false := Bool.eq_false_iff.mpr hbz
              have ha1' : a'.isOne = false := Bool.eq_false_iff.mpr ha1
              have hb1' : b'.isOne = false := Bool.eq_false_iff.mpr hb1
              have emit : ∀ (su sv : Nat) (u v : Term d),
                  su + sv = sa + sb →
                  u ∈ enumPrunedTerms d su → v ∈ enumPrunedTerms d sv →
                  u.size = su → v.size = sv →
                  u.isZero = false → v.isZero = false →
                  u.isOne = false → v.isOne = false →
                  su ≤ sv → (su < sv ∨ u.cmp v ≠ .gt) →
                  (∀ env, u.eval env * v.eval env = a.eval env * b.eval env) →
                  ∃ s' ≤ (Term.mul a b).size, ∃ t' ∈ enumPrunedTerms d s',
                    t'.size = s' ∧ ∀ env, t'.eval env = (Term.mul a b).eval env := by
                intro su sv u v hss hu hv hszu hszv huz hvz hu1 hv1 hle hord hev_uv
                refine ⟨su + sv + 1, by simp [Term.size]; omega, .mul u v, ?_,
                  by simp [Term.size, hszu, hszv]; omega, fun env => by simpa [Term.eval] using hev_uv env⟩
                have hstep : su + sv + 1 = (su + sv - 1) + 2 := by omega
                rw [hstep, enumPrunedTerms_step]
                apply List.mem_append_right
                rw [List.mem_flatMap]
                refine ⟨su, List.mem_range.mpr (by omega), ?_⟩
                rw [List.mem_flatMap]
                refine ⟨u, hu, ?_⟩
                simp only [huz, Bool.false_eq_true, ↓reduceIte]
                rw [List.mem_flatMap]
                have hrem : su + sv - 1 + 1 - su = sv := by omega
                refine ⟨v, by simpa [hrem] using hv, ?_⟩
                simp only [hvz, Bool.false_eq_true, ↓reduceIte]
                have hcond : (decide (su < su + sv - 1 + 1 - su) || (u.cmp v != .gt)) = true := by
                  rw [hrem]
                  rcases hord with hlt | hcmp
                  · simp [hlt]
                  · simp [hcmp]
                simp only [hcond, ↓reduceIte, hu1, hv1, Bool.or_self, Bool.false_eq_true]
                simp
              rcases Nat.lt_trichotomy sa sb with hlt | rfl | hgt
              · exact emit sa sb a' b' rfl ha' hb' hsza hszb haz' hbz' ha1' hb1' (by omega)
                  (Or.inl hlt) (fun env => by rw [heva env, hevb env])
              · rcases Term.cmp_trichotomy a' b' with rfl | hlt | hlt
                · exact emit sa sa a' a' rfl ha' hb' hsza hszb haz' hbz' ha1' hb1' (Nat.le_refl _)
                    (Or.inr (Term.cmp_self_ne_gt a'))
                    (fun env => by have h1 := heva env; have h2 := hevb env; exact h1 ▸ h2 ▸ rfl)
                · exact emit sa sa a' b' rfl ha' hb' hsza hszb haz' hbz' ha1' hb1' (Nat.le_refl _)
                    (Or.inr (by simp [hlt])) (fun env => by rw [heva env, hevb env])
                · exact emit sa sa b' a' rfl hb' ha' hszb hsza hbz' haz' hb1' ha1' (Nat.le_refl _)
                    (Or.inr (by simp [hlt])) (fun env => by rw [heva env, hevb env, Nat.mul_comm])
              · exact emit sb sa b' a' (Nat.add_comm sb sa) hb' ha' hszb hsza hbz' haz' hb1' ha1'
                  (by omega) (Or.inl hgt) (fun env => by rw [heva env, hevb env, Nat.mul_comm])

/-- Every term `t` has an equivalent pruned term `t'` of size `≤ t.size`. -/
theorem exists_prunedTerm {d : Nat} (t : Term d) :
    ∃ s' ≤ t.size, ∃ t' ∈ enumPrunedTerms d s', t'.size = s' ∧
      ∀ env, t'.eval env = t.eval env :=
  exists_prunedTerm_aux t.size t (Nat.le_refl _)

/-- Build table `[L_0, ..., L_s]` of pruned formulas at depth `d` given the
    already-computed `termTbl` (for depth `d`) and `nextTbl` (for depth `d + 1`).
    Runs in O(s) steps with zero redundant recursion across depths. -/
def enumPrunedLayer (d : Nat) (termTbl : List (List (Term d)))
    (nextTbl : List (List (Formula (d + 1)))) : Nat → List (List (Formula d))
  | 0 => [[]]
  | s' + 1 =>
    let prev := enumPrunedLayer d termTbl nextTbl s'
    let taut : List (Formula d) := if s' == 2 then [.eq .zero .zero] else []
    let eqs := taut ++ (List.range (s' / 2 + 1)).flatMap fun sa =>
      let sb := s' - sa
      (termTbl.getD sa []).flatMap fun a =>
        (termTbl.getD sb []).flatMap fun b =>
          if sa < sb || a.cmp b == .lt then [.eq a b] else []
    let nots := (prev.getD s' []).flatMap fun f =>
      if f.isNot then [] else [.not f]
    let exs := (nextTbl.getD s' []).flatMap fun f =>
      if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []
    let ands := (List.range (s' / 2 + 1)).flatMap fun sa =>
      let sb := s' - sa
      (prev.getD sa []).flatMap fun a =>
        if a.isTautZero then []
        else
          (prev.getD sb []).flatMap fun b =>
            if b.isTautZero then []
            else if sa < sb || a.cmp b == .lt then [.and a b] else []
    prev ++ [eqs ++ nots ++ exs ++ ands]

/-- Build table `[L_0, ..., L_s]` of pruned formulas at depth `d` of exact size `0..s`.
    Computes each depth `d, d+1, ..., d+s` only ONCE (linear in `s`, not exponential!). -/
def enumPrunedFormulasTable : Nat → (d : Nat) → List (List (Formula d))
  | 0, _ => [[]]
  | s' + 1, d =>
    let termTbl := enumPrunedTermsTable d s'
    let nextTbl := enumPrunedFormulasTable s' (d + 1)
    enumPrunedLayer d termTbl nextTbl (s' + 1)

def enumPrunedFormulas (d s : Nat) : List (Formula d) :=
  (enumPrunedFormulasTable s d).getD s []

private theorem enumPrunedLayer_length (d : Nat) (termTbl : List (List (Term d)))
    (nextTbl : List (List (Formula (d + 1)))) :
    ∀ s : Nat, (enumPrunedLayer d termTbl nextTbl s).length = s + 1
  | 0 => rfl
  | s' + 1 => by simp [enumPrunedLayer, enumPrunedLayer_length d termTbl nextTbl s']

private theorem enumPrunedLayer_prefix (d : Nat) (termTbl : List (List (Term d)))
    (nextTbl : List (List (Formula (d + 1)))) :
    ∀ (s i : Nat), i ≤ s →
      (enumPrunedLayer d termTbl nextTbl s).getD i [] =
      (enumPrunedLayer d termTbl nextTbl i).getD i []
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | s' + 1, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hle : i ≤ s' := Nat.le_of_lt_succ hlt
      have hlen : i < (enumPrunedLayer d termTbl nextTbl s').length := by
        rw [enumPrunedLayer_length]; omega
      simp only [enumPrunedLayer, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact enumPrunedLayer_prefix d termTbl nextTbl s' i hle

private theorem enumPrunedLayer_congr (d : Nat)
    (t1 t2 : List (List (Term d))) (n1 n2 : List (List (Formula (d + 1)))) :
    ∀ s : Nat,
      (∀ i < s, t1.getD i [] = t2.getD i []) →
      (∀ i < s, n1.getD i [] = n2.getD i []) →
      enumPrunedLayer d t1 n1 s = enumPrunedLayer d t2 n2 s
  | 0, _, _ => rfl
  | s' + 1, ht, hn => by
    have hprev := enumPrunedLayer_congr d t1 t2 n1 n2 s'
      (fun i hi => ht i (by omega)) (fun i hi => hn i (by omega))
    simp only [enumPrunedLayer, hprev, hn s' (Nat.lt_succ_self s')]
    have heqs :
        ((List.range (s' / 2 + 1)).flatMap fun sa =>
          (t1.getD sa []).flatMap fun a =>
            (t1.getD (s' - sa) []).flatMap fun b =>
              if sa < s' - sa || a.cmp b == .lt then [Formula.eq a b] else []) =
        ((List.range (s' / 2 + 1)).flatMap fun sa =>
          (t2.getD sa []).flatMap fun a =>
            (t2.getD (s' - sa) []).flatMap fun b =>
              if sa < s' - sa || a.cmp b == .lt then [Formula.eq a b] else []) := by
      apply flatMap_congr
      intro sa hsa
      rw [List.mem_range] at hsa
      rw [ht sa (by omega)]
      apply flatMap_congr
      intro a _
      rw [ht (s' - sa) (by omega)]
    rw [heqs]

private theorem enumPrunedFormulasTable_prefix :
    ∀ (s d i : Nat), i ≤ s →
      (enumPrunedFormulasTable s d).getD i [] = (enumPrunedFormulasTable i d).getD i []
  | 0, _, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | s' + 1, d, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · cases i with
      | zero =>
        simp only [enumPrunedFormulasTable]
        rw [enumPrunedLayer_prefix d _ _ (s' + 1) 0 (Nat.zero_le _)]
        rfl
      | succ i' =>
        simp only [enumPrunedFormulasTable]
        rw [enumPrunedLayer_prefix d _ _ (s' + 1) (i' + 1) hi]
        have hcongr := enumPrunedLayer_congr d
          (enumPrunedTermsTable d s') (enumPrunedTermsTable d i')
          (enumPrunedFormulasTable s' (d + 1)) (enumPrunedFormulasTable i' (d + 1))
          (i' + 1)
          (fun j hj => by
            rw [enumPrunedTermsTable_prefix d s' j (by omega),
                enumPrunedTermsTable_prefix d i' j (by omega)])
          (fun j hj => by
            rw [enumPrunedFormulasTable_prefix s' (d + 1) j (by omega),
                enumPrunedFormulasTable_prefix i' (d + 1) j (by omega)])
        rw [hcongr]

theorem enumPrunedFormulas_step (d s' : Nat) :
    enumPrunedFormulas d (s' + 1) =
      ((if s' == 2 then [.eq .zero .zero] else []) ++
       (List.range (s' / 2 + 1)).flatMap fun sa =>
         let sb := s' - sa
         (enumPrunedTerms d sa).flatMap fun a =>
           (enumPrunedTerms d sb).flatMap fun b =>
             if sa < sb || a.cmp b == .lt then [.eq a b] else []) ++
      ((enumPrunedFormulas d s').flatMap fun f =>
        if f.isNot then [] else [.not f]) ++
      ((enumPrunedFormulas (d + 1) s').flatMap fun f =>
        if f.usesVarAt 0 && !f.isSplittableAnd then [.ex f] else []) ++
      ((List.range (s' / 2 + 1)).flatMap fun sa =>
        let sb := s' - sa
        (enumPrunedFormulas d sa).flatMap fun a =>
          if a.isTautZero then []
          else
            (enumPrunedFormulas d sb).flatMap fun b =>
              if b.isTautZero then []
              else if sa < sb || a.cmp b == .lt then [.and a b] else []) := by
  simp only [enumPrunedFormulas, enumPrunedFormulasTable]
  rw [enumPrunedLayer]
  have hlen : (enumPrunedLayer d (enumPrunedTermsTable d s')
      (enumPrunedFormulasTable s' (d + 1)) s').length = s' + 1 :=
    enumPrunedLayer_length d _ _ s'
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  have hget_prev : ∀ j ≤ s',
      (enumPrunedLayer d (enumPrunedTermsTable d s')
        (enumPrunedFormulasTable s' (d + 1)) s').getD j [] =
      enumPrunedFormulas d j := by
    intro j hj
    have h1 : (enumPrunedFormulasTable (s' + 1) d).getD j [] =
        (enumPrunedFormulasTable j d).getD j [] :=
      enumPrunedFormulasTable_prefix (s' + 1) d j (by omega)
    have h2 : (enumPrunedFormulasTable (s' + 1) d).getD j [] =
        (enumPrunedLayer d (enumPrunedTermsTable d s')
          (enumPrunedFormulasTable s' (d + 1)) s').getD j [] := by
      simp only [enumPrunedFormulasTable]
      rw [enumPrunedLayer_prefix d _ _ (s' + 1) j (by omega),
          enumPrunedLayer_prefix d _ _ s' j hj]
    rw [← h2, h1]; rfl
  have heq_eqs :
      ((List.range (s' / 2 + 1)).flatMap fun sa =>
        ((enumPrunedTermsTable d s').getD sa []).flatMap fun a =>
          ((enumPrunedTermsTable d s').getD (s' - sa) []).flatMap fun b =>
            if sa < s' - sa || a.cmp b == .lt then [Formula.eq a b] else []) =
      ((List.range (s' / 2 + 1)).flatMap fun sa =>
        (enumPrunedTerms d sa).flatMap fun a =>
          (enumPrunedTerms d (s' - sa)).flatMap fun b =>
            if sa < s' - sa || a.cmp b == .lt then [Formula.eq a b] else []) := by
    apply flatMap_congr
    intro sa hsa
    rw [List.mem_range] at hsa
    simp only [enumPrunedTerms]
    rw [enumPrunedTermsTable_prefix d s' sa (by omega)]
    apply flatMap_congr
    intro a _
    rw [enumPrunedTermsTable_prefix d s' (s' - sa) (by omega)]
  have heq_ands :
      ((List.range (s' / 2 + 1)).flatMap fun sa =>
        ((enumPrunedLayer d (enumPrunedTermsTable d s')
          (enumPrunedFormulasTable s' (d + 1)) s').getD sa []).flatMap fun a =>
          if a.isTautZero then []
          else
            ((enumPrunedLayer d (enumPrunedTermsTable d s')
              (enumPrunedFormulasTable s' (d + 1)) s').getD (s' - sa) []).flatMap fun b =>
              if b.isTautZero then []
              else if sa < s' - sa || a.cmp b == .lt then [Formula.and a b] else []) =
      ((List.range (s' / 2 + 1)).flatMap fun sa =>
        (enumPrunedFormulas d sa).flatMap fun a =>
          if a.isTautZero then []
          else
            (enumPrunedFormulas d (s' - sa)).flatMap fun b =>
              if b.isTautZero then []
              else if sa < s' - sa || a.cmp b == .lt then [Formula.and a b] else []) := by
    apply flatMap_congr
    intro sa hsa
    rw [List.mem_range] at hsa
    rw [hget_prev sa (by omega)]
    apply flatMap_congr
    intro a _
    split
    · rfl
    · rw [hget_prev (s' - sa) (by omega)]
  rw [heq_eqs, heq_ands, hget_prev s' (Nat.le_refl s')]; rfl

/-- Helper: combine two pruned formulas `a' ∈ enumPrunedFormulas d sa` and
    `b' ∈ enumPrunedFormulas d sb` into an equivalent pruned formula of size `≤ sa + sb + 1`. -/
private theorem combinePrunedAnd {d : Nat} {sa sb : Nat} {a' b' : Formula d}
    (ha' : a' ∈ enumPrunedFormulas d sa) (hb' : b' ∈ enumPrunedFormulas d sb)
    (hsza : a'.size = sa) (hszb : b'.size = sb) :
    ∃ s' ≤ sa + sb + 1, ∃ φ' ∈ enumPrunedFormulas d s', φ'.size = s' ∧
      ∀ env, φ'.eval env ↔ (a'.eval env ∧ b'.eval env) := by
  by_cases hat : a'.isTautZero = true
  · cases a' with
    | eq t1 t2 =>
      cases t1 with
      | zero =>
        cases t2 with
        | zero =>
          refine ⟨sb, by omega, b', hb', hszb, fun env => by simp [Formula.eval]⟩
        | _ => simp [Formula.isTautZero] at hat
      | _ => simp [Formula.isTautZero] at hat
    | _ => simp [Formula.isTautZero] at hat
  · by_cases hbt : b'.isTautZero = true
    · cases b' with
      | eq t1 t2 =>
        cases t1 with
        | zero =>
          cases t2 with
          | zero =>
            refine ⟨sa, by omega, a', ha', hsza, fun env => by simp [Formula.eval]⟩
          | _ => simp [Formula.isTautZero] at hbt
        | _ => simp [Formula.isTautZero] at hbt
      | _ => simp [Formula.isTautZero] at hbt
    · have hat' : a'.isTautZero = false := Bool.eq_false_iff.mpr hat
      have hbt' : b'.isTautZero = false := Bool.eq_false_iff.mpr hbt
      have emitAnd : ∀ (su sv : Nat) (u v : Formula d),
          su + sv = sa + sb →
          u ∈ enumPrunedFormulas d su → v ∈ enumPrunedFormulas d sv →
          u.size = su → v.size = sv →
          u.isTautZero = false → v.isTautZero = false →
          su ≤ sv → (su < sv ∨ u.cmp v = .lt) →
          (∀ env, (u.eval env ∧ v.eval env) ↔ (a'.eval env ∧ b'.eval env)) →
          ∃ s' ≤ sa + sb + 1, ∃ φ' ∈ enumPrunedFormulas d s',
            φ'.size = s' ∧ ∀ env, φ'.eval env ↔ (a'.eval env ∧ b'.eval env) := by
        intro su sv u v hss hu hv hszu hszv hut hvt hle hord hev
        refine ⟨su + sv + 1, by omega, .and u v, ?_,
          by simp [Formula.size, hszu, hszv]; omega, fun env => by simpa [Formula.eval] using hev env⟩
        rw [enumPrunedFormulas_step]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨su, List.mem_range.mpr (by omega), ?_⟩
        rw [List.mem_flatMap]
        refine ⟨u, hu, ?_⟩
        simp only [hut, Bool.false_eq_true, ↓reduceIte]
        rw [List.mem_flatMap]
        have hrem : su + sv - su = sv := by omega
        refine ⟨v, by simpa [hrem] using hv, ?_⟩
        simp only [hvt, Bool.false_eq_true, ↓reduceIte]
        rw [hrem]
        rcases hord with hlt | hcmp
        · simp [hlt]
        · simp [hcmp]
      rcases Nat.lt_trichotomy sa sb with hlt | rfl | hgt
      · exact emitAnd sa sb a' b' rfl ha' hb' hsza hszb hat' hbt' (by omega) (Or.inl hlt)
          (fun _ => Iff.rfl)
      · rcases Formula.cmp_trichotomy a' b' with rfl | hlt | hlt
        · refine ⟨sa, by omega, a', ha', hsza, fun _ => by simp⟩
        · exact emitAnd sa sa a' b' rfl ha' hb' hsza hszb hat' hbt' (Nat.le_refl _) (Or.inr hlt)
            (fun _ => Iff.rfl)
        · exact emitAnd sa sa b' a' rfl hb' ha' hszb hsza hbt' hat' (Nat.le_refl _) (Or.inr hlt)
            (fun _ => and_comm)
      · exact emitAnd sb sa b' a' (Nat.add_comm sb sa) hb' ha' hszb hsza hbt' hat' (by omega)
          (Or.inl hgt) (fun _ => and_comm)

/-- Strong induction on size: every formula `φ` has an equivalent pruned formula
    `φ' ∈ enumPrunedFormulas d s'` with `s' ≤ φ.size`. -/
theorem exists_prunedFormula_aux :
    ∀ (bound : Nat) {d : Nat} (φ : Formula d), φ.size ≤ bound →
      ∃ s' ≤ φ.size, ∃ φ' ∈ enumPrunedFormulas d s', φ'.size = s' ∧
        ∀ env, φ'.eval env ↔ φ.eval env
  | 0, _, φ, h => by have := φ.size_pos; omega
  | bound + 1, d, φ, hbound => by
    cases φ with
    | eq a b =>
      obtain ⟨sa, hsa, a', ha', hsza, heva⟩ := exists_prunedTerm a
      obtain ⟨sb, hsb, b', hb', hszb, hevb⟩ := exists_prunedTerm b
      have emitEq : ∀ (su sv : Nat) (u v : Term d),
          su + sv = sa + sb →
          u ∈ enumPrunedTerms d su → v ∈ enumPrunedTerms d sv →
          u.size = su → v.size = sv →
          su ≤ sv → (su < sv ∨ u.cmp v = .lt) →
          (∀ env, u.eval env = v.eval env ↔ a.eval env = b.eval env) →
          ∃ s' ≤ (Formula.eq a b).size, ∃ φ' ∈ enumPrunedFormulas d s',
            φ'.size = s' ∧ ∀ env, φ'.eval env ↔ (Formula.eq a b).eval env := by
        intro su sv u v hss hu hv hszu hszv hle hord hev
        refine ⟨su + sv + 1, by simp [Formula.size]; omega, .eq u v, ?_,
          by simp [Formula.size, hszu, hszv]; omega, fun env => by simpa [Formula.eval] using hev env⟩
        rw [enumPrunedFormulas_step]
        apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨su, List.mem_range.mpr (by omega), ?_⟩
        rw [List.mem_flatMap]
        refine ⟨u, hu, ?_⟩
        rw [List.mem_flatMap]
        have hrem : su + sv - su = sv := by omega
        refine ⟨v, by simpa [hrem] using hv, ?_⟩
        rw [hrem]
        rcases hord with hlt | hcmp
        · simp [hlt]
        · simp [hcmp]
      rcases Nat.lt_trichotomy sa sb with hlt | rfl | hgt
      · exact emitEq sa sb a' b' rfl ha' hb' hsza hszb (by omega) (Or.inl hlt)
          (fun env => by rw [heva env, hevb env])
      · rcases Term.cmp_trichotomy a' b' with rfl | hlt | hlt
        · -- `a' = b'`, so `a = b` is identically true; represent by `0 = 0` (size 3)
          have ha_pos := a.size_pos
          have hb_pos := b.size_pos
          refine ⟨3, by simp [Formula.size]; omega, .eq .zero .zero, ?_, rfl, ?_⟩
          · rw [show (3 : Nat) = 2 + 1 from rfl, enumPrunedFormulas_step]
            simp
          · intro env; simp [Formula.eval, ← heva env, ← hevb env]
        · exact emitEq sa sa a' b' rfl ha' hb' hsza hszb (Nat.le_refl _) (Or.inr hlt)
            (fun env => by rw [heva env, hevb env])
        · exact emitEq sa sa b' a' rfl hb' ha' hszb hsza (Nat.le_refl _) (Or.inr hlt)
            (fun env => by rw [heva env, hevb env, eq_comm])
      · exact emitEq sb sa b' a' (Nat.add_comm sb sa) hb' ha' hszb hsza (by omega) (Or.inl hgt)
          (fun env => by rw [heva env, hevb env, eq_comm])
    | not f =>
      have hfb : f.size ≤ bound := by simp [Formula.size] at hbound; omega
      obtain ⟨sf, hsf, f', hf', hszf, hevf⟩ := exists_prunedFormula_aux bound f hfb
      cases hfn : f' with
      | not g =>
        -- `¬¬g ↔ g`, and `g.size < f'.size ≤ f.size < (Formula.not f).size`
        rw [hfn] at hszf
        have hgb : g.size ≤ bound := by simp [Formula.size] at hszf hbound; omega
        obtain ⟨sg, hsg, g', hg', hszg, hevg⟩ := exists_prunedFormula_aux bound g hgb
        refine ⟨sg, by simp [Formula.size] at hszf ⊢; omega, g', hg', hszg, ?_⟩
        intro env
        rw [hevg env]
        have hf' := hevf env
        rw [hfn] at hf'
        simp only [Formula.eval] at hf' ⊢
        rw [← hf', Classical.not_not]
      | eq _ _ | and _ _ | ex _ =>
        have hnot_is : f'.isNot = false := by rw [hfn]; rfl
        refine ⟨sf + 1, by simp [Formula.size]; omega, .not f', ?_,
          by simp [Formula.size, hszf]; omega, ?_⟩
        · rw [enumPrunedFormulas_step]
          apply List.mem_append_left
          apply List.mem_append_left
          apply List.mem_append_right
          rw [List.mem_flatMap]
          refine ⟨f', hf', ?_⟩
          simp [hnot_is]
        · intro env; simp [Formula.eval, hevf env]
    | ex f =>
      have hfb : f.size ≤ bound := by simp [Formula.size] at hbound; omega
      obtain ⟨sf, hsf, f', hf', hszf, hevf⟩ := exists_prunedFormula_aux bound f hfb
      cases huse : f'.usesVarAt 0 with
      | true =>
        cases hsplit : f'.isSplittableAnd with
        | false =>
          refine ⟨sf + 1, by simp [Formula.size]; omega, .ex f', ?_,
            by simp [Formula.size, hszf]; omega, ?_⟩
          · rw [enumPrunedFormulas_step]
            apply List.mem_append_left
            apply List.mem_append_right
            rw [List.mem_flatMap]
            refine ⟨f', hf', ?_⟩
            simp [huse, hsplit]
          · intro env
            simp only [Formula.eval]
            exact exists_congr (fun v => hevf (extendEnv v env))
        | true =>
          cases hfeq : f' with
          | and a b =>
            rw [hfeq] at hsplit hszf
            simp only [Formula.isSplittableAnd, Bool.or_eq_true, Bool.not_eq_true'] at hsplit
            have ha_pos := a.size_pos
            have hb_pos := b.size_pos
            rcases hsplit with ha0 | hb0
            · -- `a` does not use var 0: `∃y. (a ∧ b) ↔ a0 ∧ ∃y. b`
              obtain ⟨a0, hlow⟩ := Formula.lowerAt_of_not_usesVarAt 0 (Nat.zero_le _) a ha0
              have hsza0 : a0.size = a.size := Formula.lowerAt_size 0 a a0 hlow
              have ha0b : a0.size ≤ bound := by simp [Formula.size] at hszf hbound; omega
              have hxb : (Formula.ex b).size ≤ bound := by simp [Formula.size] at hszf hbound ⊢; omega
              obtain ⟨sa, hsa, a', ha', hsza', heva'⟩ := exists_prunedFormula_aux bound a0 ha0b
              obtain ⟨sb, hsb, b', hb', hszb', hevb'⟩ := exists_prunedFormula_aux bound (.ex b) hxb
              obtain ⟨s', hs', φ', hφ', hsz', hev'⟩ := combinePrunedAnd ha' hb' hsza' hszb'
              refine ⟨s', by simp [Formula.size] at hszf hsb ⊢; omega, φ', hφ', hsz', ?_⟩
              intro env
              rw [hev' env, heva' env, hevb' env]
              simp only [Formula.eval]
              constructor
              · rintro ⟨ha0_ev, v, hv⟩
                refine ⟨v, (hevf (extendEnv v env)).mp ?_⟩
                rw [hfeq]; simp only [Formula.eval]
                have hle := Formula.lowerAt_eval 0 a a0 v env hlow
                rw [insertEnv_zero] at hle
                exact ⟨hle.mp ha0_ev, hv⟩
              · rintro ⟨v, hv⟩
                have hv' := (hevf (extendEnv v env)).mpr hv
                rw [hfeq] at hv'; simp only [Formula.eval] at hv'
                have hle := Formula.lowerAt_eval 0 a a0 v env hlow
                rw [insertEnv_zero] at hle
                exact ⟨hle.mpr hv'.1, v, hv'.2⟩
            · -- `b` does not use var 0: `∃y. (a ∧ b) ↔ (∃y. a) ∧ b0`
              obtain ⟨b0, hlow⟩ := Formula.lowerAt_of_not_usesVarAt 0 (Nat.zero_le _) b hb0
              have hszb0 : b0.size = b.size := Formula.lowerAt_size 0 b b0 hlow
              have hb0b : b0.size ≤ bound := by simp [Formula.size] at hszf hbound; omega
              have hxa : (Formula.ex a).size ≤ bound := by simp [Formula.size] at hszf hbound ⊢; omega
              obtain ⟨sa, hsa, a', ha', hsza', heva'⟩ := exists_prunedFormula_aux bound (.ex a) hxa
              obtain ⟨sb, hsb, b', hb', hszb', hevb'⟩ := exists_prunedFormula_aux bound b0 hb0b
              obtain ⟨s', hs', φ', hφ', hsz', hev'⟩ := combinePrunedAnd ha' hb' hsza' hszb'
              refine ⟨s', by simp [Formula.size] at hszf hsa ⊢; omega, φ', hφ', hsz', ?_⟩
              intro env
              rw [hev' env, heva' env, hevb' env]
              simp only [Formula.eval]
              constructor
              · rintro ⟨⟨v, hv⟩, hb0_ev⟩
                refine ⟨v, (hevf (extendEnv v env)).mp ?_⟩
                rw [hfeq]; simp only [Formula.eval]
                have hle := Formula.lowerAt_eval 0 b b0 v env hlow
                rw [insertEnv_zero] at hle
                exact ⟨hv, hle.mp hb0_ev⟩
              · rintro ⟨v, hv⟩
                have hv' := (hevf (extendEnv v env)).mpr hv
                rw [hfeq] at hv'; simp only [Formula.eval] at hv'
                have hle := Formula.lowerAt_eval 0 b b0 v env hlow
                rw [insertEnv_zero] at hle
                exact ⟨⟨v, hv'.1⟩, hle.mpr hv'.2⟩
          | eq _ _ | not _ | ex _ => rw [hfeq] at hsplit; simp [Formula.isSplittableAnd] at hsplit
      | false =>
        -- Variable 0 is unused in `f'`; lower to `f'' : Formula d` of size `sf ≤ bound`
        obtain ⟨f'', hlow⟩ := Formula.lowerAt_of_not_usesVarAt 0 (Nat.zero_le _) f' huse
        have hsz'' : f''.size = f'.size := Formula.lowerAt_size 0 f' f'' hlow
        have hfb'' : f''.size ≤ bound := by omega
        obtain ⟨s'', hs'', g', hg', hszg, hevg⟩ := exists_prunedFormula_aux bound f'' hfb''
        refine ⟨s'', by simp [Formula.size]; omega, g', hg', hszg, ?_⟩
        intro env
        rw [hevg env]
        simp only [Formula.eval]
        constructor
        · intro hsat
          refine ⟨0, (hevf (extendEnv 0 env)).mp ?_⟩
          have hle := Formula.lowerAt_eval 0 f' f'' 0 env hlow
          rw [insertEnv_zero] at hle
          exact hle.mp hsat
        · rintro ⟨v, hv⟩
          have hv' := (hevf (extendEnv v env)).mpr hv
          have hle := Formula.lowerAt_eval 0 f' f'' v env hlow
          rw [insertEnv_zero] at hle
          exact hle.mpr hv'
    | and a b =>
      have ha_pos := a.size_pos
      have hb_pos := b.size_pos
      have hab : a.size ≤ bound := by simp [Formula.size] at hbound; omega
      have hbb : b.size ≤ bound := by simp [Formula.size] at hbound; omega
      obtain ⟨sa, hsa, a', ha', hsza, heva⟩ := exists_prunedFormula_aux bound a hab
      obtain ⟨sb, hsb, b', hb', hszb, hevb⟩ := exists_prunedFormula_aux bound b hbb
      obtain ⟨s', hs', φ', hφ', hsz', hev'⟩ := combinePrunedAnd ha' hb' hsza hszb
      refine ⟨s', by simp [Formula.size]; omega, φ', hφ', hsz', ?_⟩
      intro env
      rw [hev' env]
      simp only [Formula.eval]
      exact and_congr (heva env) (hevb env)

/-- Pruned sound cover for size `n`: all pruned `Formula 0` of size `≤ n`
    that mention the free variable `x`. -/
def enumPrunedCover (n : Nat) : List (Formula 0) :=
  ((List.range (n + 1)).flatMap (enumPrunedFormulas 0)).filter Formula.usesFreeVar

theorem enumPrunedCover_isSoundCover (n : Nat) : IsSoundCover n (enumPrunedCover n) := by
  intro φ h_size m h_uniq
  obtain ⟨s', hs', φ', hmem, _, hev⟩ := exists_prunedFormula_aux n φ (by omega)
  have huniq' : UniqueSol φ' m := by
    refine ⟨(hev (fun _ => m)).mpr h_uniq.1, ?_⟩
    intro m' hm'
    exact h_uniq.2 m' ((hev (fun _ => m')).mp hm')
  have huses : φ'.usesFreeVar = true := by
    cases hu : φ'.usesFreeVar with
    | true => rfl
    | false =>
      exfalso
      exact decideNoFreeVar_sound φ' (by simp [decideNoFreeVar, hu]) m huniq'
  refine ⟨φ', ?_, huniq'⟩
  simp only [enumPrunedCover, List.mem_filter, List.mem_flatMap, List.mem_range]
  exact ⟨⟨s', by omega, hmem⟩, huses⟩

/-- Exact-size pruned formulas at depth `0` that mention the free variable `x`. -/
def enumPrunedExact (n : Nat) : List (Formula 0) :=
  (enumPrunedFormulas 0 n).filter Formula.usesFreeVar

theorem enumPrunedExact_step (n : Nat) (φ : Formula 0) (h_size : φ.size = n)
    (m : Nat) (h_uniq : UniqueSol φ m) :
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ UniqueSol ψ m) ∨
    (∃ ψ ∈ enumPrunedExact n, UniqueSol ψ m) := by
  obtain ⟨s', hs', φ', hmem, hsz, hev⟩ := exists_prunedFormula_aux n φ (by omega)
  have huniq' : UniqueSol φ' m := by
    refine ⟨(hev (fun _ => m)).mpr h_uniq.1, ?_⟩
    intro m' hm'
    exact h_uniq.2 m' ((hev (fun _ => m')).mp hm')
  rcases Nat.lt_or_eq_of_le (by omega : s' ≤ n) with hlt | rfl
  · exact Or.inl ⟨s', hlt, φ', hsz, huniq'⟩
  · have huses : φ'.usesFreeVar = true := by
      cases hu : φ'.usesFreeVar with
      | true => rfl
      | false =>
        exfalso
        exact decideNoFreeVar_sound φ' (by simp [decideNoFreeVar, hu]) m huniq'
    exact Or.inr ⟨φ', by simp [enumPrunedExact, hmem, huses], huniq'⟩

/-- Every `Formula d` has AST size at least 3. -/
theorem Formula.size_ge_three {d : Nat} (φ : Formula d) : 3 ≤ φ.size := by
  induction φ with
  | eq a b => have := a.size_pos; have := b.size_pos; simp [Formula.size]; omega
  | not f ih => simp [Formula.size]; omega
  | ex f ih => simp [Formula.size]; omega
  | and a b iha ihb => simp [Formula.size]; omega

end RayoFOA
