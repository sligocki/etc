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

/-- Pruned enumeration step for `MinSol`. -/
theorem enumPrunedExact_step_mayo (n : Nat) (φ : Formula 0) (h_size : φ.size = n)
    (m : Nat) (hm : MinSol φ m) :
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ MinSol ψ m) ∨
    (∃ ψ ∈ enumPrunedFormulas 0 n, MinSol ψ m) := by
  obtain ⟨s', hs', φ', hmem, hsz, hev⟩ := exists_prunedFormula_aux n φ (by omega)
  have hmin' : MinSol φ' m := minSol_of_equiv (fun k => (hev (fun _ => k)).symm) hm
  by_cases hlt : s' < n
  · exact Or.inl ⟨s', hlt, φ', hsz, hmin'⟩
  · have heq : s' = n := by omega
    subst heq
    exact Or.inr ⟨φ', hmem, hmin'⟩

/-- Every `Formula d` has AST size at least 3. -/
theorem Formula.size_ge_three {d : Nat} (φ : Formula d) : 3 ≤ φ.size := by
  induction φ with
  | eq a b => have := a.size_pos; have := b.size_pos; simp [Formula.size]; omega
  | not f ih => simp [Formula.size]; omega
  | ex f ih => simp [Formula.size]; omega
  | and a b iha ihb => simp [Formula.size]; omega


/-!
# Additional Proven-Sound Pruning Rules (`PrunedEnum2`)

Builds on top of `PrunedEnum` without modifying it (keeping `Size3..Size11` cached).
Adds 4 high-leverage pruning rules proved sound for `boundedUnique k`:
1. Trivial existential equality: `∃y. y = t` or `∃y. t = y` (where `y ∉ t`) → always true (`0 = 0`, size 3).
2. Size-1 binding equality: `∃y. (y = t ∧ Q)` (where `t` is `0` or a variable, `y ∉ t`) → `Q[y := t]` (strictly smaller).
3. Scope tightening: `∃y. (A ∧ B)` where `y ∉ A` or `y ∉ B` → `A ∧ ∃y. B` or `(∃y. A) ∧ B` (same size, strictly smaller in `Formula.cmp`).
4. Consecutive existential canonicalization: `∃y1. ∃y2. g` where `swap01 g < g` in `Formula.cmp` → `∃y1. ∃y2. swap01 g` (same size, strictly smaller in `Formula.cmp`).
-/


/-! ## Variable swapping `k ↔ k+1` -/

def Term.swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) : Term d → Term d
  | .zero => .zero
  | .var i =>
    if i.val == k then .var ⟨k + 1, hk⟩
    else if i.val == k + 1 then .var ⟨k, by omega⟩
    else .var i
  | .succ t => .succ (t.swapAt k hk)
  | .add a b => .add (a.swapAt k hk) (b.swapAt k hk)
  | .mul a b => .mul (a.swapAt k hk) (b.swapAt k hk)

def Formula.swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) : Formula d → Formula d
  | .eq a b => .eq (a.swapAt k hk) (b.swapAt k hk)
  | .not f => .not (f.swapAt k hk)
  | .and a b => .and (a.swapAt k hk) (b.swapAt k hk)
  | .ex f => .ex (f.swapAt (k + 1) (by omega))

def swapEnv {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (env : Fin (d + 1) → Nat) : Fin (d + 1) → Nat :=
  fun i =>
    if i.val == k then env ⟨k + 1, hk⟩
    else if i.val == k + 1 then env ⟨k, by omega⟩
    else env i

theorem Term.eval_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d)
    (env : Fin (d + 1) → Nat) :
    (t.swapAt k hk).eval env = t.eval (swapEnv k hk env) := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.swapAt]
    by_cases h1 : (i.val == k) = true
    · simp [h1, Term.eval, swapEnv]
    · by_cases h2 : (i.val == k + 1) = true
      · simp [h1, h2, Term.eval, swapEnv]
      · simp [h1, h2, Term.eval, swapEnv]
  | succ t ih => simp [Term.swapAt, Term.eval, ih]
  | add a b iha ihb => simp [Term.swapAt, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.eval, iha, ihb]

private theorem extendEnv_swapEnv {d : Nat} (k : Nat) (hk : k + 1 < d + 1)
    (v : Nat) (env : Fin (d + 1) → Nat) :
    extendEnv v (swapEnv k hk env) = swapEnv (k + 1) (by omega) (extendEnv v env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [extendEnv, swapEnv]
  | succ j =>
    simp only [extendEnv, swapEnv]
    by_cases h1 : j = k
    · subst h1; simp
    · by_cases h2 : j = k + 1
      · subst h2; simp
      · simp [h1, h2]

theorem Formula.eval_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d)
    (env : Fin (d + 1) → Nat) :
    (f.swapAt k hk).eval env ↔ f.eval (swapEnv k hk env) := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.eval, Term.eval_swapAt]
  | not f ih => simp [Formula.swapAt, Formula.eval, ih]
  | and a b iha ihb => simp [Formula.swapAt, Formula.eval, iha, ihb]
  | ex f ih =>
    simp only [Formula.swapAt, Formula.eval]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [extendEnv_swapEnv]
      exact (ih (k + 1) (by omega) (extendEnv v env)).mp hv
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [extendEnv_swapEnv] at hv
      exact (ih (k + 1) (by omega) (extendEnv v env)).mpr hv

theorem Formula.eval_ex_ex_swap01 {d : Nat} (g : Formula (d + 2)) (env : Fin (d + 1) → Nat) :
    (Formula.ex (Formula.ex (g.swapAt 0 (by omega)))).eval env ↔
    (Formula.ex (Formula.ex g)).eval env := by
  have henv : ∀ v1 v2, swapEnv 0 (by omega) (extendEnv v2 (extendEnv v1 env)) =
      extendEnv v1 (extendEnv v2 env) := by
    intro v1 v2
    funext ⟨i, hi⟩
    match i with
    | 0 => simp [extendEnv, swapEnv]
    | 1 => simp [extendEnv, swapEnv]
    | i + 2 => simp [extendEnv, swapEnv]
  simp only [Formula.eval]
  constructor
  · rintro ⟨v1, v2, h⟩
    rw [Formula.eval_swapAt, henv] at h
    exact ⟨v2, v1, h⟩
  · rintro ⟨v1, v2, h⟩
    refine ⟨v2, v1, ?_⟩
    rw [Formula.eval_swapAt, henv]
    exact h

theorem Term.size_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).size = t.size := by
  induction t with
  | zero => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ t ih => simp [Term.swapAt, Term.size, ih]
  | add a b iha ihb => simp [Term.swapAt, Term.size, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.size, iha, ihb]

theorem Formula.size_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).size = f.size := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.size, Term.size_swapAt]
  | not f ih => simp [Formula.swapAt, Formula.size, ih]
  | and a b iha ihb => simp [Formula.swapAt, Formula.size, iha, ihb]
  | ex f ih => simp [Formula.swapAt, Formula.size, ih]

/-! ## Pruning predicate `hasPrunable` -/

def Term.isSize1 {d : Nat} : Term d → Bool
  | .zero | .var _ => true
  | _ => false

def Term.isVar0 {d : Nat} : Term (d + 1) → Bool
  | .var ⟨0, _⟩ => true
  | _ => false

def Formula.isTrivialExEq {d : Nat} : Formula (d + 1) → Bool
  | .eq a b =>
    (a.isVar0 && !b.usesVarAt 0) ||
    (b.isVar0 && !a.usesVarAt 0)
  | _ => false

def Formula.isSize1Var0Eq {d : Nat} : Formula (d + 1) → Bool
  | .eq a b =>
    (a.isVar0 && b.isSize1 && !b.usesVarAt 0) ||
    (b.isVar0 && a.isSize1 && !a.usesVarAt 0)
  | _ => false

/-- Returns `true` if `f` contains a strictly-size-reducing prunable subformula:
    - Rule 1: `∃y. y = t` or `∃y. t = y` (where `y ∉ t`) → `0 = 0` (size 3 < size 4+)
    - Rule 2: `∃y. (y = t ∧ Q)` or `∃y. (Q ∧ y = t)` (where `t` is `0` or a variable, `y ∉ t`) → `Q[y := t]` (strictly smaller). -/
def Formula.hasStrictPrunable : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasStrictPrunable
  | _, .and a b => a.hasStrictPrunable || b.hasStrictPrunable
  | _, .ex f =>
    if f.isTrivialExEq then true
    else match f with
    | .and a b =>
      if a.isSize1Var0Eq || b.isSize1Var0Eq then true
      else f.hasStrictPrunable
    | _ => f.hasStrictPrunable

/-- Substitute `var k := t` (`t : Term d`, size 1) into `Term (d + 1)`, preserving `size`. -/
def Term.substAt1 {d : Nat} (k : Nat) (t : Term d) : Term (d + 1) → Term d
  | .zero => .zero
  | .var ⟨i, h⟩ =>
    if i == k then t
    else if hlt : i < k ∧ i < d + 1 then .var ⟨i, hlt.2⟩
    else .var ⟨i - 1, by omega⟩
  | .succ a => .succ (Term.substAt1 k t a)
  | .add a b => .add (Term.substAt1 k t a) (Term.substAt1 k t b)
  | .mul a b => .mul (Term.substAt1 k t a) (Term.substAt1 k t b)

theorem Term.size_substAt1_of_isSize1 {d : Nat} (k : Nat) (t : Term d) (ht : t.isSize1 = true)
    (u : Term (d + 1)) : (Term.substAt1 k t u).size = u.size := by
  have hts : t.size = 1 := by cases t <;> simp [Term.isSize1, Term.size] at ht ⊢
  induction u with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.substAt1]
    split
    · exact hts
    · split <;> rfl
  | succ a ih => simp [Term.substAt1, Term.size, ih]
  | add a b iha ihb => simp [Term.substAt1, Term.size, iha, ihb]
  | mul a b iha ihb => simp [Term.substAt1, Term.size, iha, ihb]

def insEnv {d : Nat} (k : Nat) (v : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 2) → Nat :=
  fun ⟨i, h⟩ =>
    if i == k then v
    else if hlt : i < k ∧ i < d + 1 then env ⟨i, hlt.2⟩
    else env ⟨i - 1, by omega⟩

theorem insEnv_zero {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) :
    insEnv 0 v env = extendEnv v env := by
  funext ⟨i, h⟩; cases i <;> rfl

theorem Term.eval_substAt1 {d : Nat} (k : Nat) (t : Term d) (u : Term (d + 1))
    (env : Fin (d + 1) → Nat) :
    (Term.substAt1 k t u).eval env = u.eval (insEnv k (t.eval env) env) := by
  induction u with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.substAt1]
    by_cases h1 : (v == k) = true
    · simp [h1, Term.eval, insEnv]
    · by_cases h2 : v < k ∧ v < d + 1
      · simp [h1, h2, Term.eval, insEnv]
      · simp [h1, h2, Term.eval, insEnv]
  | succ a ih => simp [Term.substAt1, Term.eval, ih]
  | add a b iha ihb => simp [Term.substAt1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substAt1, Term.eval, iha, ihb]

/-- Lift `Term d` into `Term (d + 1)` by shifting all variables up by 1. -/
def Term.shiftUp {d : Nat} : Term d → Term (d + 1)
  | .zero => .zero
  | .var ⟨i, h⟩ => .var ⟨i + 1, Nat.succ_lt_succ h⟩
  | .succ a => .succ a.shiftUp
  | .add a b => .add a.shiftUp b.shiftUp
  | .mul a b => .mul a.shiftUp b.shiftUp

theorem Term.isSize1_shiftUp {d : Nat} (t : Term d) (ht : t.isSize1 = true) :
    t.shiftUp.isSize1 = true := by
  cases t <;> simp [Term.isSize1, Term.shiftUp] at ht ⊢

theorem Term.eval_shiftUp {d : Nat} (t : Term d) (v : Nat) (env : Fin (d + 1) → Nat) :
    t.shiftUp.eval (extendEnv v env) = t.eval env := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ a ih => simp [Term.shiftUp, Term.eval, ih]
  | add a b iha ihb => simp [Term.shiftUp, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.shiftUp, Term.eval, iha, ihb]

/-- Substitute `var k := t` into `Formula (d + 1)`. -/
def Formula.substAt1 : {d : Nat} → Nat → Term d → Formula (d + 1) → Formula d
  | _, k, t, .eq a b => .eq (Term.substAt1 k t a) (Term.substAt1 k t b)
  | _, k, t, .not f => .not (Formula.substAt1 k t f)
  | _, k, t, .and a b => .and (Formula.substAt1 k t a) (Formula.substAt1 k t b)
  | _, k, t, .ex f => .ex (Formula.substAt1 (k + 1) t.shiftUp f)

theorem Formula.size_substAt1_of_isSize1 {d : Nat} (f : Formula (d + 1)) (k : Nat) (t : Term d)
    (ht : t.isSize1 = true) : (Formula.substAt1 k t f).size = f.size := by
  match f with
  | .eq a b =>
    simp [Formula.substAt1, Formula.size,
      Term.size_substAt1_of_isSize1 k t ht a, Term.size_substAt1_of_isSize1 k t ht b]
  | .not f => simp [Formula.substAt1, Formula.size, Formula.size_substAt1_of_isSize1 f k t ht]
  | .and a b =>
    simp [Formula.substAt1, Formula.size,
      Formula.size_substAt1_of_isSize1 a k t ht, Formula.size_substAt1_of_isSize1 b k t ht]
  | .ex f =>
    simp [Formula.substAt1, Formula.size,
      Formula.size_substAt1_of_isSize1 f (k + 1) t.shiftUp (Term.isSize1_shiftUp t ht)]

private theorem extendEnv_insEnv {d : Nat} (k : Nat) (v w : Nat) (env : Fin (d + 1) → Nat) :
    extendEnv v (insEnv k w env) = insEnv (k + 1) w (extendEnv v env) := by
  funext ⟨i, h⟩
  cases i with
  | zero => simp [extendEnv, insEnv]
  | succ j =>
    simp only [extendEnv, insEnv]
    by_cases h1 : j = k
    · subst h1; simp
    · by_cases h2 : j < k
      · have h1' : (j + 1 == k + 1) = false := beq_false_of_ne (by omega)
        have h1'' : (j == k) = false := beq_false_of_ne h1
        have h2' : j + 1 < k + 1 := by omega
        simp [h1', h1'', h2, h2']
        by_cases h3 : j < d + 1
        · simp [h3]
        · cases j with
          | zero => omega
          | succ j' => simp [h3]
      · have h1' : (j + 1 == k + 1) = false := beq_false_of_ne (by omega)
        have h1'' : (j == k) = false := beq_false_of_ne h1
        have h2' : ¬(j + 1 < k + 1) := by omega
        simp [h1', h1'', h2, h2']
        cases j with
        | zero => omega
        | succ j' => rfl

theorem Formula.eval_substAt1 {d : Nat} (f : Formula (d + 1)) (k : Nat) (t : Term d)
    (env : Fin (d + 1) → Nat) :
    (Formula.substAt1 k t f).eval env ↔ f.eval (insEnv k (t.eval env) env) := by
  match f with
  | .eq a b => simp [Formula.substAt1, Formula.eval, Term.eval_substAt1]
  | .not f => simp [Formula.substAt1, Formula.eval, Formula.eval_substAt1 f k t env]
  | .and a b =>
    simp [Formula.substAt1, Formula.eval,
      Formula.eval_substAt1 a k t env, Formula.eval_substAt1 b k t env]
  | .ex f =>
    simp only [Formula.substAt1, Formula.eval]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [Formula.eval_substAt1 f (k + 1) t.shiftUp (extendEnv v env), Term.eval_shiftUp] at hv
      rw [extendEnv_insEnv]; exact hv
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [Formula.eval_substAt1 f (k + 1) t.shiftUp (extendEnv v env), Term.eval_shiftUp]
      rw [← extendEnv_insEnv]; exact hv

/-- Lower a `Term (d + 1)` that does not use `var 0` to `Term d`. -/
def Term.lowerVar0 {d : Nat} : Term (d + 1) → Option (Term d)
  | .zero => some .zero
  | .var ⟨0, _⟩ => none
  | .var ⟨i + 1, h⟩ => some (.var ⟨i, Nat.lt_of_succ_lt_succ h⟩)
  | .succ a => (a.lowerVar0).map .succ
  | .add a b => do let a' ← a.lowerVar0; let b' ← b.lowerVar0; return .add a' b'
  | .mul a b => do let a' ← a.lowerVar0; let b' ← b.lowerVar0; return .mul a' b'

theorem Term.lowerVar0_of_not_usesVarAt0 {d : Nat} (t : Term (d + 1))
    (h : t.usesVarAt 0 = false) :
    ∃ t' : Term d, t.lowerVar0 = some t' ∧ (∀ v env, t.eval (extendEnv v env) = t'.eval env) ∧
      (t.isSize1 = true → t'.isSize1 = true) := by
  induction t with
  | zero => exact ⟨.zero, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [Term.usesVarAt] at h
    | succ j => exact ⟨.var ⟨j, Nat.lt_of_succ_lt_succ hidx⟩, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ a ih =>
    obtain ⟨a', ha', hev, _⟩ := ih h
    exact ⟨.succ a', by simp [Term.lowerVar0, ha'], fun v env => by simp [Term.eval, hev v env],
      fun hs => by simp [Term.isSize1] at hs⟩
  | add a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    obtain ⟨a', ha', heva, _⟩ := iha h.1
    obtain ⟨b', hb', hevb, _⟩ := ihb h.2
    exact ⟨.add a' b', by simp [Term.lowerVar0, ha', hb'],
      fun v env => by simp [Term.eval, heva v env, hevb v env],
      fun hs => by simp [Term.isSize1] at hs⟩
  | mul a b iha ihb =>
    simp only [Term.usesVarAt, Bool.or_eq_false_iff] at h
    obtain ⟨a', ha', heva, _⟩ := iha h.1
    obtain ⟨b', hb', hevb, _⟩ := ihb h.2
    exact ⟨.mul a' b', by simp [Term.lowerVar0, ha', hb'],
      fun v env => by simp [Term.eval, heva v env, hevb v env],
      fun hs => by simp [Term.isSize1] at hs⟩

/-- Any formula with `hasStrictPrunable = true` is equivalent to a strictly smaller formula! -/
theorem Formula.exists_smaller_of_hasStrictPrunable {d : Nat} (f : Formula d)
    (h : f.hasStrictPrunable = true) :
    ∃ f' : Formula d, f'.size < f.size ∧ ∀ env, f'.eval env ↔ f.eval env := by
  induction f with
  | eq _ _ => simp [Formula.hasStrictPrunable] at h
  | not f ih =>
    obtain ⟨f', hsz, hev⟩ := ih h
    exact ⟨.not f', by simp [Formula.size]; omega, fun env => by simp [Formula.eval, hev env]⟩
  | and a b iha ihb =>
    simp only [Formula.hasStrictPrunable, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨a', hsz, hev⟩ := iha ha
      exact ⟨.and a' b, by simp [Formula.size]; omega, fun env => by simp [Formula.eval, hev env]⟩
    · obtain ⟨b', hsz, hev⟩ := ihb hb
      exact ⟨.and a b', by simp [Formula.size]; omega, fun env => by simp [Formula.eval, hev env]⟩
  | ex f ih =>
    unfold Formula.hasStrictPrunable at h
    split at h
    · -- Rule 1: `∃y. y = t` or `∃y. t = y` (y ∉ t) → `0 = 0` (size 3 < 1 + f.size)
      rename_i htriv
      cases f with
      | eq a b =>
        simp only [Formula.isTrivialExEq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at htriv
        refine ⟨.eq .zero .zero, ?_, fun env => ?_⟩
        · have ha := a.size_pos; have hb := b.size_pos; simp [Formula.size, Term.size]; omega
        · simp only [Formula.eval, Term.eval, true_iff]
          rcases htriv with ⟨ha0, hbu⟩ | ⟨hb0, hau⟩
          · cases a with
            | var i =>
              rcases i with ⟨idx, hidx⟩
              cases idx with
              | zero =>
                obtain ⟨b', _, hevb, _⟩ := Term.lowerVar0_of_not_usesVarAt0 b hbu
                exact ⟨b'.eval env, by simp [Term.eval, extendEnv, hevb]⟩
              | succ _ => simp [Term.isVar0] at ha0
            | zero | succ _ | add _ _ | mul _ _ => simp [Term.isVar0] at ha0
          · cases b with
            | var i =>
              rcases i with ⟨idx, hidx⟩
              cases idx with
              | zero =>
                obtain ⟨a', _, heva, _⟩ := Term.lowerVar0_of_not_usesVarAt0 a hau
                exact ⟨a'.eval env, by simp [Term.eval, extendEnv, heva]⟩
              | succ _ => simp [Term.isVar0] at hb0
            | zero | succ _ | add _ _ | mul _ _ => simp [Term.isVar0] at hb0
      | not _ | and _ _ | ex _ => simp [Formula.isTrivialExEq] at htriv
    · cases f with
      | and a b =>
        simp only at h
        split at h
        · -- Rule 2: `∃y. (y = t ∧ Q)` with `t` size 1 → `Q[y := t]`
          rename_i hs1
          simp only [Bool.or_eq_true] at hs1
          have elim_pair : ∀ {d' : Nat} (eqf qf : Formula (d' + 1)), eqf.isSize1Var0Eq = true →
              ∃ f' : Formula d', f'.size < (Formula.ex (Formula.and eqf qf)).size ∧
                ∀ env, f'.eval env ↔ ∃ v, eqf.eval (extendEnv v env) ∧ qf.eval (extendEnv v env) := by
            intro d' eqf qf heqf
            cases eqf with
            | eq u w =>
              simp only [Formula.isSize1Var0Eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at heqf
              rcases heqf with ⟨⟨hu0, hws1⟩, hwu⟩ | ⟨⟨hw0, hus1⟩, huu⟩
              · cases u with
                | var i =>
                  rcases i with ⟨idx, _⟩
                  cases idx with
                  | zero =>
                    obtain ⟨w', _, hevw, hws1'⟩ := Term.lowerVar0_of_not_usesVarAt0 w hwu
                    refine ⟨Formula.substAt1 0 w' qf, ?_, fun env => ?_⟩
                    · rw [Formula.size_substAt1_of_isSize1 qf 0 w' (hws1' hws1)]
                      have := w.size_pos; simp [Formula.size]; omega
                    · rw [Formula.eval_substAt1, insEnv_zero]
                      constructor
                      · intro hq; exact ⟨w'.eval env, by simp [Formula.eval, Term.eval, extendEnv, hevw], hq⟩
                      · rintro ⟨v, hv, hq⟩
                        simp only [Formula.eval, Term.eval, extendEnv] at hv
                        rw [hevw v env] at hv; subst hv; exact hq
                  | succ _ => simp [Term.isVar0] at hu0
                | zero | succ _ | add _ _ | mul _ _ => simp [Term.isVar0] at hu0
              · cases w with
                | var i =>
                  rcases i with ⟨idx, _⟩
                  cases idx with
                  | zero =>
                    obtain ⟨u', _, hevu, hus1'⟩ := Term.lowerVar0_of_not_usesVarAt0 u huu
                    refine ⟨Formula.substAt1 0 u' qf, ?_, fun env => ?_⟩
                    · rw [Formula.size_substAt1_of_isSize1 qf 0 u' (hus1' hus1)]
                      have := u.size_pos; simp [Formula.size]; omega
                    · rw [Formula.eval_substAt1, insEnv_zero]
                      constructor
                      · intro hq; exact ⟨u'.eval env, by simp [Formula.eval, Term.eval, extendEnv, hevu], hq⟩
                      · rintro ⟨v, hv, hq⟩
                        simp only [Formula.eval, Term.eval, extendEnv] at hv
                        rw [hevu v env] at hv; have hv' : v = u'.eval env := hv.symm; subst hv'; exact hq
                  | succ _ => simp [Term.isVar0] at hw0
                | zero | succ _ | add _ _ | mul _ _ => simp [Term.isVar0] at hw0
            | not _ | and _ _ | ex _ => simp [Formula.isSize1Var0Eq] at heqf
          rcases hs1 with ha1 | hb1
          · exact elim_pair a b ha1
          · obtain ⟨f', hsz, hev⟩ := elim_pair b a hb1
            refine ⟨f', by simp [Formula.size] at hsz ⊢; omega, fun env => ?_⟩
            rw [hev env]; simp only [Formula.eval]
            exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
        · obtain ⟨f', hsz, hev⟩ := ih h
          exact ⟨.ex f', by simp [Formula.size] at hsz ⊢; omega,
            fun env => exists_congr (fun v => hev (extendEnv v env))⟩
      | eq _ _ | not _ | ex _ =>
        obtain ⟨f', hsz, hev⟩ := ih h
        exact ⟨.ex f', by simp [Formula.size] at hsz ⊢; omega,
          fun env => exists_congr (fun v => hev (extendEnv v env))⟩

/-- Returns `true` if `f` contains a prunable subformula (Rules 1-4). -/
def Formula.hasPrunable : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasPrunable
  | _, .and a b => a.hasPrunable || b.hasPrunable
  | _, .ex f =>
    if f.isTrivialExEq then true
    else match f with
    | .and a b =>
      if !a.usesVarAt 0 || !b.usesVarAt 0 then true
      else if a.isSize1Var0Eq || b.isSize1Var0Eq then true
      else f.hasPrunable
    | .ex g =>
      if (g.swapAt 0 (by omega)).cmp g == .lt then true
      else f.hasPrunable
    | _ => f.hasPrunable

/-- Strictly-size-reducing pruned enumeration (Rules 1 & 2), proven sound below. -/
def enumPruned12Exact (n : Nat) : List (Formula 0) :=
  (enumPrunedExact n).filter (fun f => !f.hasStrictPrunable)

theorem enumPruned12Exact_step (n : Nat) (φ : Formula 0) (h_size : φ.size = n)
    (m : Nat) (h_uniq : UniqueSol φ m) :
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ UniqueSol ψ m) ∨
    (∃ ψ ∈ enumPruned12Exact n, UniqueSol ψ m) := by
  obtain ⟨s', hs', φ', hmem, hsz, hev⟩ := exists_prunedFormula_aux n φ (by omega)
  have huniq' : UniqueSol φ' m := by
    refine ⟨(hev (fun _ => m)).mpr h_uniq.1, fun m' hm' => h_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
  rcases Nat.lt_or_eq_of_le (by omega : s' ≤ n) with hlt | rfl
  · exact Or.inl ⟨s', hlt, φ', hsz, huniq'⟩
  · have huses : φ'.usesFreeVar = true := by
      cases hu : φ'.usesFreeVar with
      | true => rfl
      | false =>
        exfalso
        exact decideNoFreeVar_sound φ' (by simp [decideNoFreeVar, hu]) m huniq'
    cases hp : φ'.hasStrictPrunable with
    | false =>
      exact Or.inr ⟨φ', by simp [enumPruned12Exact, enumPrunedExact, hmem, huses, hp], huniq'⟩
    | true =>
      obtain ⟨ψ', hsz', hev'⟩ := Formula.exists_smaller_of_hasStrictPrunable φ' hp
      have huniq'' : UniqueSol ψ' m := by
        refine ⟨(hev' (fun _ => m)).mpr huniq'.1, fun m' hm' => huniq'.2 m' ((hev' (fun _ => m')).mp hm')⟩
      exact Or.inl ⟨ψ'.size, by omega, ψ', rfl, huniq''⟩

/-- Pruned enumeration v2 (Rules 1-4): filters `enumPrunedExact n` by `!hasPrunable`. -/
def enumPruned2Exact (n : Nat) : List (Formula 0) :=
  (enumPrunedExact n).filter (fun f => !f.hasPrunable)


/-!
# Full Soundness Proof for Rules 1–4 (`PrunedEnum2Sound`)

Note: Rule 3 (`∃y. (A ∧ B)` where `y ∉ A` or `y ∉ B`) is already built into
`PrunedEnum.lean` (`!f.isSplittableAnd`).
Rules 1 & 2 (`hasStrictPrunable`) are already proved sound in `PrunedEnum2.lean`.
This file proves **Rule 4** (canonical `∃y1. ∃y2` variable ordering when `swap01 g`
is `isOrdered` and `cmp`-smaller) sound, yielding `enumPrunedSafeExact_step` for
all 4 rules combined.
-/


/-! ## 1. `isOrdered` predicate & `hasSwapPrunable` -/

def Term.isOrdered {d : Nat} : Term d → Bool
  | .zero | .var _ => true
  | .succ t => t.isOrdered
  | .add a b | .mul a b =>
    (a.size < b.size || (a.size == b.size && a.cmp b != .gt)) && a.isOrdered && b.isOrdered

def Formula.isOrdered : {d : Nat} → Formula d → Bool
  | _, .eq a b =>
    (a.size < b.size || (a.size == b.size && a.cmp b == .lt)) && a.isOrdered && b.isOrdered
  | _, .not f => f.isOrdered
  | _, .and a b =>
    (a.size < b.size || (a.size == b.size && a.cmp b == .lt)) && a.isOrdered && b.isOrdered
  | _, .ex f => f.isOrdered

/-- Rule 4 predicate: `∃y1. ∃y2. g` where `swap01 g` is ordered, not splittable-and, and `< g` in `Formula.cmp`. -/
def Formula.hasSwapPrunable : {d : Nat} → Formula d → Bool
  | _, .eq _ _ => false
  | _, .not f => f.hasSwapPrunable
  | _, .and a b => a.hasSwapPrunable || b.hasSwapPrunable
  | _, .ex f =>
    match f with
    | .ex g =>
      let gs := g.swapAt 0 (by omega)
      if gs.isOrdered && !gs.isSplittableAnd && gs.cmp g == .lt then true
      else f.hasSwapPrunable
    | _ => f.hasSwapPrunable

/-- Combined Rules 1–4 safe pruning predicate on `enumPrunedExact`. -/
def Formula.hasPrunableSafe {d : Nat} (f : Formula d) : Bool :=
  f.hasStrictPrunable || f.hasSwapPrunable

/-- Pruned enumeration with all 4 rules (proven sound below). -/
def enumPrunedSafeExact (n : Nat) : List (Formula 0) :=
  (enumPrunedExact n).filter (fun f => !f.hasPrunableSafe)

/-! ## 2. Strict Order Properties of `Term.cmp` and `Formula.cmp` -/

theorem Term.cmp_refl {d : Nat} (a : Term d) : a.cmp a = .eq := by
  induction a with
  | zero => rfl
  | var i => simp [Term.cmp, compare, compareOfLessAndEq]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.cmp, iha, ihb]
  | mul a b iha ihb => simp [Term.cmp, iha, ihb]

theorem Term.cmp_irrefl {d : Nat} (a : Term d) : a.cmp a ≠ .lt := by
  rw [Term.cmp_refl]; decide

theorem Term.cmp_trans {d : Nat} (a b c : Term d)
    (hab : a.cmp b = .lt) (hbc : b.cmp c = .lt) : a.cmp c = .lt := by
  induction a generalizing b c with
  | zero =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
  | var i =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    rename_i j k
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    split at hab
    · split at hbc
      · split
        · rfl
        · omega
      · split at hbc <;> contradiction
    · split at hab <;> contradiction
  | succ a ih =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    exact ih _ _ hab hbc
  | add a1 a2 ih1 ih2 =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · exact ih1 b1 c1 h1 h2 |> fun h => by simp [h]
    · have := Term.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this
      have := Term.cmp_eq_iff a1 c1 h2; subst this
      simp [Term.cmp_refl, ih2 b2 c2 hab hbc]
  | mul a1 a2 ih1 ih2 =>
    cases b <;> cases c <;> simp [Term.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · exact ih1 b1 c1 h1 h2 |> fun h => by simp [h]
    · have := Term.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this
      have := Term.cmp_eq_iff a1 c1 h2; subst this
      simp [Term.cmp_refl, ih2 b2 c2 hab hbc]

theorem Formula.cmp_refl {d : Nat} (a : Formula d) : a.cmp a = .eq := by
  induction a with
  | eq a b => simp [Formula.cmp, Term.cmp_refl]
  | not f ih => exact ih
  | and a b iha ihb => simp [Formula.cmp, iha, ihb]
  | ex f ih => exact ih

theorem Formula.cmp_irrefl {d : Nat} (a : Formula d) : a.cmp a ≠ .lt := by
  rw [Formula.cmp_refl]; decide

theorem Formula.cmp_trans {d : Nat} (a b c : Formula d)
    (hab : a.cmp b = .lt) (hbc : b.cmp c = .lt) : a.cmp c = .lt := by
  induction a with
  | eq a1 a2 =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · simp [Term.cmp_trans a1 b1 c1 h1 h2]
    · have := Term.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Term.cmp_eq_iff a1 b1 h1; subst this
      have := Term.cmp_eq_iff a1 c1 h2; subst this
      simp [Term.cmp_refl, Term.cmp_trans a2 b2 c2 hab hbc]
  | not f ih =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    exact ih _ _ hab hbc
  | and a1 a2 ih1 ih2 =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    rename_i b1 b2 c1 c2
    cases h1 : a1.cmp b1 <;> cases h2 : b1.cmp c1 <;> simp [h1, h2] at hab hbc
    · simp [ih1 b1 c1 h1 h2]
    · have := Formula.cmp_eq_iff b1 c1 h2; subst this; simp [h1]
    · have := Formula.cmp_eq_iff a1 b1 h1; subst this; simp [h2]
    · have := Formula.cmp_eq_iff a1 b1 h1; subst this
      have := Formula.cmp_eq_iff a1 c1 h2; subst this
      simp [Formula.cmp_refl, ih2 b2 c2 hab hbc]
  | ex f ih =>
    cases b <;> cases c <;> simp [Formula.cmp] at hab hbc ⊢
    exact ih _ _ hab hbc

/-- Any nonempty list of formulas satisfying `P` has a `Formula.cmp`-minimal element. -/
theorem exists_min_cmp {d : Nat} (P : Formula d → Prop) (l : List (Formula d))
    (hne : ∃ x ∈ l, P x) :
    ∃ m ∈ l, P m ∧ ∀ y ∈ l, P y → y.cmp m ≠ .lt := by
  induction l with
  | nil => rcases hne with ⟨_, h, _⟩; cases h
  | cons a rest ih =>
    by_cases hrest : ∃ x ∈ rest, P x
    · obtain ⟨m, hm_mem, hmP, hm_min⟩ := ih hrest
      by_cases haP : P a
      · cases hcmp : a.cmp m with
        | lt =>
          refine ⟨a, List.mem_cons_self, haP, fun y hy hyP => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact Formula.cmp_irrefl y
          · intro hya
            exact hm_min y hyr hyP (Formula.cmp_trans y a m hya hcmp)
        | eq =>
          have := Formula.cmp_eq_iff a m hcmp; subst this
          refine ⟨a, List.mem_cons_self, haP, fun y hy hyP => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact Formula.cmp_irrefl y
          · exact hm_min y hyr hyP
        | gt =>
          refine ⟨m, List.mem_cons_of_mem a hm_mem, hmP, fun y hy hyP => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyr
          · rw [hcmp]; decide
          · exact hm_min y hyr hyP
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, hmP, fun y hy hyP => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact absurd hyP haP
        · exact hm_min y hyr hyP
    · rcases hne with ⟨x, hx, hxP⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · refine ⟨x, List.mem_cons_self, hxP, fun y hy hyP => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact Formula.cmp_irrefl y
        · exact absurd ⟨y, hyr, hyP⟩ hrest
      · exact absurd ⟨x, hxr, hxP⟩ hrest

/-! ## 3. `enumPrunedTerms` & `enumPrunedFormulas` Closure Under `swapAt` -/

private theorem Term.isZero_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).isZero = t.isZero := by
  cases t with
  | zero => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ _ | add _ _ | mul _ _ => rfl

private theorem Term.isSucc_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).isSucc = t.isSucc := by
  cases t with
  | zero | succ _ | add _ _ | mul _ _ => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl

private theorem Term.isOne_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).isOne = t.isOne := by
  cases t with
  | zero | add _ _ | mul _ _ => rfl
  | var i =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ a =>
    cases a with
    | zero | succ _ | add _ _ | mul _ _ => rfl
    | var i =>
      simp only [Term.swapAt]
      split
      · rfl
      · split <;> rfl

private theorem Term.usesVarAt_swapAt_lt {d : Nat} (j k : Nat) (hjk : j < k)
    (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt j = t.usesVarAt j := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp only [h1, ite_true, Term.usesVarAt]
      have ha : (k + 1 == j) = false := beq_false_of_ne (by omega)
      have hb : (v == j) = false := beq_false_of_ne (by omega)
      rw [ha, hb]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        have ha : (k == j) = false := beq_false_of_ne (by omega)
        have hb : (v == j) = false := beq_false_of_ne (by omega)
        rw [ha, hb]
      · simp [h1, h2]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_lt {d : Nat} (j k : Nat) (hjk : j < k)
    (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt j = f.usesVarAt j := by
  induction f generalizing j k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_lt j k hjk hk]
  | not f ih => exact ih j k hjk hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha j k hjk hk, ihb j k hjk hk]
  | ex f ih => exact ih (j + 1) (k + 1) (by omega) (by omega)

private theorem Formula.isNot_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).isNot = f.isNot := by
  cases f <;> rfl

private theorem Formula.isTautZero_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).isTautZero = f.isTautZero := by
  cases f with
  | eq a b =>
    have h0 : ∀ t : Term d, (t.swapAt k hk = .zero) ↔ (t = .zero) := by
      intro t; cases t with
      | zero => simp [Term.swapAt]
      | var i =>
        simp only [Term.swapAt]
        split
        · simp
        · split <;> simp
      | succ _ | add _ _ | mul _ _ => simp [Term.swapAt]
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | var i =>
        simp only [Formula.swapAt, Term.swapAt]
        split
        · rfl
        · split <;> rfl
      | succ _ | add _ _ | mul _ _ => rfl
    | var i =>
      simp only [Formula.swapAt, Term.swapAt]
      split
      · rfl
      · split <;> rfl
    | succ _ | add _ _ | mul _ _ => rfl
  | not _ | and _ _ | ex _ => rfl

private theorem Formula.isSplittableAnd_swapAt_gt {d : Nat} (k : Nat) (hk : k + 1 < d + 1)
    (f : Formula (d + 1)) :
    (f.swapAt (k + 1) (by omega)).isSplittableAnd = f.isSplittableAnd := by
  cases f with
  | and a b =>
    simp only [Formula.swapAt, Formula.isSplittableAnd]
    rw [Formula.usesVarAt_swapAt_lt 0 (k + 1) (by omega) (by omega) a,
        Formula.usesVarAt_swapAt_lt 0 (k + 1) (by omega) (by omega) b]
  | eq _ _ | not _ | ex _ => rfl

/-- Helper: `enumPrunedTerms` step lemma (mirrors `PrunedEnum.lean`). -/
private theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem enumPrunedTermsTable_len (d : Nat) :
    ∀ s : Nat, (enumPrunedTermsTable d s).length = s + 1
  | 0 => rfl
  | 1 => rfl
  | s' + 2 => by simp [enumPrunedTermsTable, enumPrunedTermsTable_len d (s' + 1)]

private theorem enumPrunedTermsTable_pref (d : Nat) :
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
    · have hlen : i < (enumPrunedTermsTable d (s' + 1)).length := by
        rw [enumPrunedTermsTable_len]; omega
      simp only [enumPrunedTermsTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact enumPrunedTermsTable_pref d (s' + 1) i (by omega)

private theorem enumPrunedTerms_step_eq (d s' : Nat) :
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
    enumPrunedTermsTable_len d (s' + 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply flatMap_congr'
  intro sa hsa
  rw [List.mem_range] at hsa
  rw [enumPrunedTermsTable_pref d (s' + 1) sa (by omega)]
  apply flatMap_congr'
  intro a _
  split
  · rfl
  · rw [enumPrunedTermsTable_pref d (s' + 1) (s' + 1 - sa) (by omega)]

private theorem enumPrunedTerms_size {d s : Nat} {t : Term d} (h : t ∈ enumPrunedTerms d s) :
    t.size = s := by
  induction s using Nat.strongRecOn generalizing t with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedTerms, enumPrunedTermsTable] at h
    | 1 =>
      simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨i, _, rfl⟩ <;> rfl
    | s' + 2 =>
      rw [enumPrunedTerms_step_eq] at h
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h
      rcases h with ⟨a, ha, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
      · simp [Term.size, ih (s' + 1) (by omega) ha]; omega
      · split at hrest
        · simp at hrest
        · simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · split at hrest2
            · simp only [List.mem_append] at hrest2
              have hsa_eq := ih sa (by omega) ha
              have hsb_eq := ih (s' + 1 - sa) (by omega) hb
              rcases hrest2 with hadd | hmul
              · split at hadd
                · simp at hadd
                · simp at hadd; subst hadd; simp [Term.size, hsa_eq, hsb_eq]; omega
              · split at hmul
                · simp at hmul
                · simp at hmul; subst hmul; simp [Term.size, hsa_eq, hsb_eq]; omega
            · simp at hrest2

theorem enumPrunedTerms_mem_swapAt {d s : Nat} (k : Nat) (hk : k + 1 < d + 1)
    {t : Term d} (hmem : t ∈ enumPrunedTerms d s) (hord : (t.swapAt k hk).isOrdered = true) :
    t.swapAt k hk ∈ enumPrunedTerms d s := by
  induction s using Nat.strongRecOn generalizing t with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedTerms, enumPrunedTermsTable] at hmem
    | 1 =>
      simp only [enumPrunedTerms, enumPrunedTermsTable, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.mem_map] at hmem ⊢
      rcases hmem with rfl | ⟨i, _, rfl⟩
      · left; rfl
      · right
        simp only [Term.swapAt]
        split
        · exact ⟨⟨k + 1, hk⟩, List.mem_finRange _, rfl⟩
        · split
          · exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨i, List.mem_finRange _, rfl⟩
    | s' + 2 =>
      rw [enumPrunedTerms_step_eq] at hmem ⊢
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hmem ⊢
      rcases hmem with ⟨a, ha, rfl⟩ | ⟨sa, hsa, a, ha, hrest⟩
      · left; exact ⟨a.swapAt k hk, ih (s' + 1) (by omega) ha hord, rfl⟩
      · right
        split at hrest
        · simp at hrest
        · rename_i hna0
          simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · rename_i hnb0
            split at hrest2
            · simp only [List.mem_append] at hrest2
              have hsa_eq := enumPrunedTerms_size ha
              have hsb_eq := enumPrunedTerms_size hb
              have hna0' : (a.swapAt k hk).isZero = false := by rw [Term.isZero_swapAt]; exact Bool.eq_false_iff.mpr hna0
              have hnb0' : (b.swapAt k hk).isZero = false := by rw [Term.isZero_swapAt]; exact Bool.eq_false_iff.mpr hnb0
              rcases hrest2 with hadd | hmul
              · split at hadd
                · simp at hadd
                · rename_i hnsucc
                  simp only [List.mem_singleton] at hadd; subst hadd
                  simp only [Term.swapAt, Term.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, beq_iff_eq] at hord
                  rw [Term.size_swapAt, Term.size_swapAt, hsa_eq, hsb_eq] at hord
                  have ha' := ih sa (by omega) ha hord.1.2
                  have hb' := ih (s' + 1 - sa) (by omega) hb hord.2
                  refine ⟨sa, hsa, a.swapAt k hk, ha', ?_⟩
                  simp only [hna0', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b.swapAt k hk, hb', ?_⟩
                  simp only [hnb0', Bool.false_eq_true, ↓reduceIte]
                  have hcond : (sa < s' + 1 - sa || (a.swapAt k hk).cmp (b.swapAt k hk) != .gt) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]
                    rcases hord.1.1 with hlt | ⟨_, hng⟩
                    · exact Or.inl hlt
                    · exact Or.inr hng
                  simp only [hcond, ↓reduceIte, List.mem_append]
                  left
                  have hns : ((a.swapAt k hk).isSucc || (b.swapAt k hk).isSucc) = false := by
                    rw [Term.isSucc_swapAt, Term.isSucc_swapAt]; exact Bool.eq_false_iff.mpr hnsucc
                  simp [hns, Term.swapAt]
              · split at hmul
                · simp at hmul
                · rename_i hnone
                  simp only [List.mem_singleton] at hmul; subst hmul
                  simp only [Term.swapAt, Term.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, beq_iff_eq] at hord
                  rw [Term.size_swapAt, Term.size_swapAt, hsa_eq, hsb_eq] at hord
                  have ha' := ih sa (by omega) ha hord.1.2
                  have hb' := ih (s' + 1 - sa) (by omega) hb hord.2
                  refine ⟨sa, hsa, a.swapAt k hk, ha', ?_⟩
                  simp only [hna0', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b.swapAt k hk, hb', ?_⟩
                  simp only [hnb0', Bool.false_eq_true, ↓reduceIte]
                  have hcond : (sa < s' + 1 - sa || (a.swapAt k hk).cmp (b.swapAt k hk) != .gt) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq]
                    rcases hord.1.1 with hlt | ⟨_, hng⟩
                    · exact Or.inl hlt
                    · exact Or.inr hng
                  simp only [hcond, ↓reduceIte, List.mem_append]
                  right
                  have hno : ((a.swapAt k hk).isOne || (b.swapAt k hk).isOne) = false := by
                    rw [Term.isOne_swapAt, Term.isOne_swapAt]; exact Bool.eq_false_iff.mpr hnone
                  simp [hno, Term.swapAt]
            · simp at hrest2

private theorem enumPrunedFormulas_size_eq {d s : Nat} {f : Formula d}
    (h : f ∈ enumPrunedFormulas d s) : f.size = s := by
  induction s using Nat.strongRecOn generalizing d f with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedFormulas, enumPrunedFormulasTable] at h
    | s' + 1 =>
      rw [enumPrunedFormulas_step] at h
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at h
      rcases h with (((h0 | heq) | hnot) | hex) | hand
      · split at h0
        · rename_i hs2; simp only [beq_iff_eq] at hs2
          simp only [List.mem_singleton] at h0; subst h0; simp [Formula.size, Term.size, hs2]
        · simp at h0
      · rcases heq with ⟨sa, hsa, a, ha, b, hb, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp [Formula.size, enumPrunedTerms_size ha, enumPrunedTerms_size hb]; omega
        · simp at hcond
      · rcases hnot with ⟨g, hg, hcond⟩
        split at hcond
        · simp at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp [Formula.size, ih s' (by omega) hg]; omega
      · rcases hex with ⟨g, hg, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp [Formula.size, ih s' (by omega) hg]; omega
        · simp at hcond
      · rcases hand with ⟨sa, hsa, a, ha, hrest⟩
        split at hrest
        · simp at hrest
        · simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · split at hrest2
            · simp only [List.mem_singleton] at hrest2; subst hrest2
              simp [Formula.size, ih sa (by omega) ha, ih (s' - sa) (by omega) hb]; omega
            · simp at hrest2

theorem enumPrunedFormulas_mem_swapAt {d s : Nat} (k : Nat) (hk : k + 1 < d + 1)
    {f : Formula d} (hmem : f ∈ enumPrunedFormulas d s) (hord : (f.swapAt k hk).isOrdered = true) :
    f.swapAt k hk ∈ enumPrunedFormulas d s := by
  induction s using Nat.strongRecOn generalizing d k f with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedFormulas, enumPrunedFormulasTable] at hmem
    | s' + 1 =>
      rw [enumPrunedFormulas_step] at hmem ⊢
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hmem ⊢
      rcases hmem with (((h0 | heq) | hnot) | hex) | hand
      · left; left; left; left
        split at h0
        · rename_i hs2; simp only [List.mem_singleton] at h0; subst h0
          simp [hs2, Formula.swapAt, Term.swapAt]
        · simp at h0
      · left; left; left; right
        rcases heq with ⟨sa, hsa, a, ha, b, hb, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond
          simp only [Formula.swapAt, Formula.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hord
          have hsa_eq := enumPrunedTerms_size ha
          have hsb_eq := enumPrunedTerms_size hb
          rw [Term.size_swapAt, Term.size_swapAt, hsa_eq, hsb_eq] at hord
          refine ⟨sa, hsa, a.swapAt k hk, enumPrunedTerms_mem_swapAt k hk ha hord.1.2,
                  b.swapAt k hk, enumPrunedTerms_mem_swapAt k hk hb hord.2, ?_⟩
          have hc : (sa < s' - sa || (a.swapAt k hk).cmp (b.swapAt k hk) == .lt) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
            rcases hord.1.1 with hlt | ⟨_, hcmp⟩
            · exact Or.inl hlt
            · exact Or.inr hcmp
          simp [hc, Formula.swapAt]
        · simp at hcond
      · left; left; right
        rcases hnot with ⟨g, hg, hcond⟩
        split at hcond
        · simp at hcond
        · rename_i hnnot
          simp only [List.mem_singleton] at hcond; subst hcond
          refine ⟨g.swapAt k hk, ih s' (by omega) k hk hg hord, ?_⟩
          have hnn : (g.swapAt k hk).isNot = false := by rw [Formula.isNot_swapAt]; exact Bool.eq_false_iff.mpr hnnot
          simp [hnn, Formula.swapAt]
      · left; right
        rcases hex with ⟨g, hg, hcond⟩
        split at hcond
        · rename_i hgood
          simp only [List.mem_singleton] at hcond; subst hcond
          refine ⟨g.swapAt (k + 1) (by omega), ih s' (by omega) (k + 1) (by omega) hg hord, ?_⟩
          have hgood' : ((g.swapAt (k + 1) (by omega)).usesVarAt 0 &&
                         !(g.swapAt (k + 1) (by omega)).isSplittableAnd) = true := by
            rw [Formula.usesVarAt_swapAt_lt 0 (k + 1) (by omega) (by omega),
                Formula.isSplittableAnd_swapAt_gt k hk]
            exact hgood
          simp [hgood', Formula.swapAt]
        · simp at hcond
      · right
        rcases hand with ⟨sa, hsa, a, ha, hrest⟩
        split at hrest
        · simp at hrest
        · rename_i hna
          simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · rename_i hnb
            split at hrest2
            · simp only [List.mem_singleton] at hrest2; subst hrest2
              simp only [Formula.swapAt, Formula.isOrdered, Bool.and_eq_true, Bool.or_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hord
              have hsa_eq := enumPrunedFormulas_size_eq ha
              have hsb_eq := enumPrunedFormulas_size_eq hb
              rw [Formula.size_swapAt, Formula.size_swapAt, hsa_eq, hsb_eq] at hord
              have hna' : (a.swapAt k hk).isTautZero = false := by rw [Formula.isTautZero_swapAt]; exact Bool.eq_false_iff.mpr hna
              have hnb' : (b.swapAt k hk).isTautZero = false := by rw [Formula.isTautZero_swapAt]; exact Bool.eq_false_iff.mpr hnb
              refine ⟨sa, hsa, a.swapAt k hk, ih sa (by omega) k hk ha hord.1.2, ?_⟩
              simp only [hna', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
              refine ⟨b.swapAt k hk, ih (s' - sa) (by omega) k hk hb hord.2, ?_⟩
              simp only [hnb', Bool.false_eq_true, ↓reduceIte]
              have hc : (sa < s' - sa || (a.swapAt k hk).cmp (b.swapAt k hk) == .lt) = true := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                rcases hord.1.1 with hlt | ⟨_, hcmp⟩
                · exact Or.inl hlt
                · exact Or.inr hcmp
              simp [hc, Formula.swapAt]
            · simp at hrest2

/-! ## 4. Rule 4 Reduction Preserves `enumPrunedFormulas` and Strictly Decreases `Formula.cmp` -/

private theorem Term.usesVarAt_swapAt_ge {d : Nat} (j k : Nat) (hjk : k + 2 ≤ j)
    (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt j = t.usesVarAt j := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp only [h1, ↓reduceIte, Term.usesVarAt]
      have ha : (k + 1 == j) = false := beq_false_of_ne (by omega)
      have hb : (v == j) = false := beq_false_of_ne (by omega)
      rw [ha, hb]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        have ha : (k == j) = false := beq_false_of_ne (by omega)
        have hb : (v == j) = false := beq_false_of_ne (by omega)
        rw [ha, hb]
      · simp [h1, h2]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_ge {d : Nat} (j k : Nat) (hjk : k + 2 ≤ j)
    (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt j = f.usesVarAt j := by
  induction f generalizing j k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_ge j k hjk hk]
  | not f ih => exact ih j k hjk hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha j k hjk hk, ihb j k hjk hk]
  | ex f ih => exact ih (j + 1) (k + 1) (by omega) (by omega)

private theorem Term.usesVarAt_swapAt_0 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt k = t.usesVarAt (k + 1) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp only [h1, ↓reduceIte, Term.usesVarAt]
      have ha : (k + 1 == k) = false := beq_false_of_ne (by omega)
      have hb : (v == k + 1) = false := beq_false_of_ne (by omega)
      rw [ha, hb]
    · by_cases h2 : (v == k + 1) = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        simp
      · simp [h1, h2, Term.usesVarAt]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_0 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt k = f.usesVarAt (k + 1) := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_0 k hk]
  | not f ih => exact ih k hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha k hk, ihb k hk]
  | ex f ih => exact ih (k + 1) (by omega)

private theorem Term.usesVarAt_swapAt_1 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).usesVarAt (k + 1) = t.usesVarAt k := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨v, hv⟩
    simp only [Term.swapAt]
    by_cases h1 : (v == k) = true
    · have hv1 : v = k := beq_iff_eq.mp h1
      simp [Term.usesVarAt, hv1]
    · by_cases h2 : (v == k + 1) = true
      · have hv2 : v = k + 1 := beq_iff_eq.mp h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Term.usesVarAt]
        have ha : (k == k + 1) = false := beq_false_of_ne (by omega)
        rw [ha]
      · simp [h1, h2, Term.usesVarAt]
  | succ a ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.usesVarAt, iha, ihb]

private theorem Formula.usesVarAt_swapAt_1 {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).usesVarAt (k + 1) = f.usesVarAt k := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.usesVarAt, Term.usesVarAt_swapAt_1 k hk]
  | not f ih => exact ih k hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.usesVarAt, iha k hk, ihb k hk]
  | ex f ih => exact ih (k + 1) (by omega)

/-- Left-nesting associativity weight: strictly decreases under `((a+b)+c) ↦ (a+(b+c))` and `((a*b)*c) ↦ (a*(b*c))`,
    and is invariant under variable swapping (`swapAt`). -/
def Term.assocWeight {d : Nat} : Term d → Nat
  | .zero | .var _ => 0
  | .succ t => t.assocWeight
  | .add a b => a.size + a.assocWeight + b.assocWeight
  | .mul a b => a.size + a.assocWeight + b.assocWeight

def Formula.assocWeight : {d : Nat} → Formula d → Nat
  | _, .eq a b => a.assocWeight + b.assocWeight
  | _, .not f => f.assocWeight
  | _, .and a b => a.assocWeight + b.assocWeight
  | _, .ex f => f.assocWeight

private theorem Term.assocWeight_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (t : Term d) :
    (t.swapAt k hk).assocWeight = t.assocWeight := by
  induction t with
  | zero => rfl
  | var _ =>
    simp only [Term.swapAt]
    split
    · rfl
    · split <;> rfl
  | succ t ih => exact ih
  | add a b iha ihb => simp [Term.swapAt, Term.assocWeight, Term.size_swapAt, iha, ihb]
  | mul a b iha ihb => simp [Term.swapAt, Term.assocWeight, Term.size_swapAt, iha, ihb]

private theorem Formula.assocWeight_swapAt {d : Nat} (k : Nat) (hk : k + 1 < d + 1) (f : Formula d) :
    (f.swapAt k hk).assocWeight = f.assocWeight := by
  induction f generalizing k with
  | eq a b => simp [Formula.swapAt, Formula.assocWeight, Term.assocWeight_swapAt]
  | not f ih => exact ih k hk
  | and a b iha ihb => simp [Formula.swapAt, Formula.assocWeight, iha k hk, ihb k hk]
  | ex f ih => exact ih (k + 1) (by omega)

theorem Formula.exists_lt_of_hasSwapPrunable {d s : Nat} (f : Formula d)
    (hmem : f ∈ enumPrunedFormulas d s) (hswap : f.hasSwapPrunable = true) :
    (∃ f' : Formula d, f'.size < s ∧ ∀ env, f'.eval env ↔ f.eval env) ∨
    (∃ f' ∈ enumPrunedFormulas d s,
      f'.cmp f = .lt ∧
      f'.assocWeight = f.assocWeight ∧
      (∀ env, f'.eval env ↔ f.eval env) ∧
      (∀ j, f'.usesVarAt j = f.usesVarAt j) ∧
      f'.isNot = f.isNot ∧
      f'.isTautZero = f.isTautZero ∧
      (match d, f, f' with
       | _ + 1, _, _ => f'.isSplittableAnd = f.isSplittableAnd
       | 0, _, _ => True)) := by
  induction s using Nat.strongRecOn generalizing d f with
  | _ s ih =>
    match s with
    | 0 => simp [enumPrunedFormulas, enumPrunedFormulasTable] at hmem
    | s' + 1 =>
      rw [enumPrunedFormulas_step] at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with (((h0 | heq) | hnot) | hex) | hand
      · split at h0
        · simp only [List.mem_singleton] at h0; subst h0; simp [Formula.hasSwapPrunable] at hswap
        · simp at h0
      · rcases heq with ⟨_, _, _, _, _, _, hcond⟩
        split at hcond
        · simp only [List.mem_singleton] at hcond; subst hcond; simp [Formula.hasSwapPrunable] at hswap
        · simp at hcond
      · rcases hnot with ⟨g, hg, hcond⟩
        split at hcond
        · simp at hcond
        · rename_i hnnot
          simp only [List.mem_singleton] at hcond; subst hcond
          rcases ih s' (by omega) g hg hswap with ⟨g', hsz', hev⟩ | ⟨g', hg', hcmp, haw, hev, huse, hisNot, _, _⟩
          · exact Or.inl ⟨.not g', by simp [Formula.size]; omega, fun env => by simp [Formula.eval, hev env]⟩
          · have hnn' : g'.isNot = false := by rw [hisNot]; exact Bool.eq_false_iff.mpr hnnot
            refine Or.inr ⟨.not g', ?_, hcmp, haw, fun env => by simp [Formula.eval, hev env],
                    fun j => huse j, rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
            rw [enumPrunedFormulas_step]
            simp only [List.mem_append, List.mem_flatMap]
            left; left; right
            exact ⟨g', hg', by simp [hnn']⟩
      · rcases hex with ⟨g, hg, hcond⟩
        split at hcond
        · rename_i hgood
          simp only [List.mem_singleton] at hcond; subst hcond
          have hgood_and := (Bool.and_eq_true _ _).mp hgood
          unfold Formula.hasSwapPrunable at hswap
          cases g with
          | ex body =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hswap
            split at hswap
            · rename_i hpair
              -- `body` is in `enumPrunedFormulas (d + 2) (s' - 1)`
              have hbody_mem : body ∈ enumPrunedFormulas (d + 2) (s' - 1) ∧
                  (body.usesVarAt 0 && !body.isSplittableAnd) = true ∧ s' ≥ 1 := by
                cases s' with
                | zero => simp [enumPrunedFormulas, enumPrunedFormulasTable] at hg
                | succ s'' =>
                  rw [enumPrunedFormulas_step] at hg
                  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
                  rcases hg with (((h0 | heq) | hnot) | hex2) | hand
                  · split at h0 <;> simp at h0
                  · rcases heq with ⟨_, _, _, _, _, _, hc⟩; split at hc <;> simp at hc
                  · rcases hnot with ⟨_, _, hc⟩; split at hc <;> simp at hc
                  · rcases hex2 with ⟨b, hb, hc⟩
                    split at hc
                    · rename_i hb_good
                      simp only [List.mem_singleton, Formula.ex.injEq] at hc
                      subst hc; exact ⟨hb, hb_good, by omega⟩
                    · simp at hc
                  · rcases hand with ⟨_, _, _, _, hr⟩
                    split at hr
                    · simp at hr
                    · simp only [List.mem_flatMap] at hr
                      rcases hr with ⟨_, _, hr2⟩
                      split at hr2
                      · simp at hr2
                      · split at hr2 <;> simp at hr2
              let body' := body.swapAt 0 (by omega)
              have hbody'_mem : body' ∈ enumPrunedFormulas (d + 2) (s' - 1) :=
                enumPrunedFormulas_mem_swapAt 0 (by omega) hbody_mem.1 hpair.1.1
              have hbody'_use0 : body'.usesVarAt 0 = true := by
                rw [Formula.usesVarAt_swapAt_0 0 (by omega) body]; exact hgood_and.1
              have hbody'_use1 : body'.usesVarAt 1 = true := by
                rw [Formula.usesVarAt_swapAt_1 0 (by omega) body]
                exact ((Bool.and_eq_true _ _).mp hbody_mem.2.1).1
              have hex_body'_mem : Formula.ex body' ∈ enumPrunedFormulas (d + 1) s' := by
                obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s' ≠ 0)
                rw [enumPrunedFormulas_step]
                simp only [List.mem_append, List.mem_flatMap]
                left; right
                exact ⟨body', hbody'_mem, by simp [hbody'_use0]; exact hpair.1.2⟩
              refine Or.inr ⟨.ex (.ex body'), ?_, hpair.2, Formula.assocWeight_swapAt 0 (by omega) body,
                      fun env => Formula.eval_ex_ex_swap01 body env,
                      fun j => Formula.usesVarAt_swapAt_ge (j + 2) 0 (by omega) (by omega) body,
                      rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
              rw [enumPrunedFormulas_step]
              simp only [List.mem_append, List.mem_flatMap]
              left; right
              exact ⟨.ex body', hex_body'_mem, by simp [Formula.usesVarAt, hbody'_use1, Formula.isSplittableAnd]⟩
            · rcases ih s' (by omega) (.ex body) hg hswap with ⟨g', hsz', hev⟩ | ⟨g', hg', hcmp, haw, hev, huse, _, _, hsp⟩
              · exact Or.inl ⟨.ex g', by simp [Formula.size]; omega,
                  fun env => exists_congr (fun v => hev (extendEnv v env))⟩
              · refine Or.inr ⟨.ex g', ?_, hcmp, haw, fun env => exists_congr (fun v => hev (extendEnv v env)),
                        fun j => huse (j + 1), rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                rw [enumPrunedFormulas_step]
                simp only [List.mem_append, List.mem_flatMap]
                left; right
                exact ⟨g', hg', by dsimp at hsp; rw [huse 0, hsp]; simp [hgood]⟩
          | eq _ _ | not _ =>
            rcases ih s' (by omega) _ hg hswap with ⟨g', hsz', hev⟩ | ⟨g', hg', hcmp, haw, hev, huse, _, _, hsp⟩
            · exact Or.inl ⟨.ex g', by simp [Formula.size]; omega,
                fun env => exists_congr (fun v => hev (extendEnv v env))⟩
            · refine Or.inr ⟨.ex g', ?_, hcmp, haw, fun env => exists_congr (fun v => hev (extendEnv v env)),
                      fun j => huse (j + 1), rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
              rw [enumPrunedFormulas_step]
              simp only [List.mem_append, List.mem_flatMap]
              left; right
              exact ⟨g', hg', by dsimp at hsp; rw [huse 0, hsp]; simp [hgood]⟩
          | and a b =>
            have hab_mem : ∃ sa sb, sa + sb = s' - 1 ∧ a ∈ enumPrunedFormulas (d + 1) sa ∧
                b ∈ enumPrunedFormulas (d + 1) sb ∧ a.isTautZero = false ∧ b.isTautZero = false ∧
                (sa < sb ∨ (sa = sb ∧ a.cmp b = .lt)) := by
              cases s' with
              | zero => simp [enumPrunedFormulas, enumPrunedFormulasTable] at hg
              | succ s'' =>
                rw [enumPrunedFormulas_step] at hg
                simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
                rcases hg with (((h0 | heq) | hnot) | hex2) | hand2
                · split at h0 <;> simp at h0
                · rcases heq with ⟨_, _, _, _, _, _, hc⟩; split at hc <;> simp at hc
                · rcases hnot with ⟨_, _, hc⟩; split at hc <;> simp at hc
                · rcases hex2 with ⟨_, _, hc⟩; split at hc <;> simp at hc
                · rcases hand2 with ⟨sa, hsa, a0, ha0, hr⟩
                  split at hr
                  · simp at hr
                  · rename_i hna0
                    simp only [List.mem_flatMap] at hr
                    rcases hr with ⟨b0, hb0, hr2⟩
                    split at hr2
                    · simp at hr2
                    · rename_i hnb0
                      split at hr2
                      · rename_i hord2
                        simp only [List.mem_singleton, Formula.and.injEq] at hr2
                        rcases hr2 with ⟨rfl, rfl⟩
                        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord2
                        refine ⟨sa, s'' - sa, by omega, ha0, hb0,
                                Bool.eq_false_iff.mpr hna0, Bool.eq_false_iff.mpr hnb0, ?_⟩
                        by_cases hlt : sa < s'' - sa
                        · exact Or.inl hlt
                        · rcases hord2 with hlt' | hcmp2
                          · exact absurd hlt' hlt
                          · exact Or.inr ⟨by omega, hcmp2⟩
                      · simp at hr2
            obtain ⟨sa, sb, hsab, ha, hb, hna, hnb, hord2⟩ := hab_mem
            have hns_ab : a.usesVarAt 0 = true ∧ b.usesVarAt 0 = true := by
              have hns := hgood_and.2
              simp only [Formula.isSplittableAnd, Bool.not_eq_true', Bool.or_eq_false_iff,
                Bool.not_eq_false'] at hns
              exact hns
            simp only [Formula.hasSwapPrunable, Bool.or_eq_true] at hswap
            rcases hswap with hswa | hswb
            · rcases ih sa (by omega) a ha hswa with ⟨a1, hsza, heva⟩ | ⟨a1, ha1, hcmpa, hawa, heva, husea, _, htza, _⟩
              · exact Or.inl ⟨.ex (.and a1 b),
                  by simp [Formula.size, enumPrunedFormulas_size_eq hb]; omega,
                  fun env => exists_congr (fun v => and_congr (heva (extendEnv v env)) Iff.rfl)⟩
              · have hord1 : (sa < sb || a1.cmp b == .lt) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                  rcases hord2 with hlt | ⟨_, hcab⟩
                  · exact Or.inl hlt
                  · exact Or.inr (Formula.cmp_trans a1 a b hcmpa hcab)
                have hand1 : Formula.and a1 b ∈ enumPrunedFormulas (d + 1) s' := by
                  obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                    have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                  rw [enumPrunedFormulas_step]
                  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  right
                  refine ⟨sa, by omega, a1, ha1, ?_⟩
                  have hna1 : a1.isTautZero = false := by rw [htza]; exact hna
                  simp only [hna1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b, ?_, ?_⟩
                  · have : s'' - sa = sb := by omega
                    rw [this]; exact hb
                  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
                  have hord1' : (sa < s'' - sa || a1.cmp b == .lt) = true := by
                    have : s'' - sa = sb := by omega
                    rw [this]; exact hord1
                  simp [hord1']
                refine Or.inr ⟨.ex (.and a1 b), ?_, by simp [Formula.cmp, hcmpa],
                        by simp [Formula.assocWeight, hawa],
                        fun env => exists_congr (fun v => and_congr (heva (extendEnv v env)) Iff.rfl),
                        fun j => by simp [Formula.usesVarAt, husea (j + 1)], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                rw [enumPrunedFormulas_step]
                simp only [List.mem_append, List.mem_flatMap]
                left; right
                exact ⟨.and a1 b, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, husea 0, hns_ab.1, hns_ab.2]⟩
            · rcases ih sb (by omega) b hb hswb with ⟨b1, hszb, hevb⟩ | ⟨b1, hb1, hcmpb, hawb, hevb, huseb, _, htzb, _⟩
              · exact Or.inl ⟨.ex (.and a b1),
                  by simp [Formula.size, enumPrunedFormulas_size_eq ha]; omega,
                  fun env => exists_congr (fun v => and_congr Iff.rfl (hevb (extendEnv v env)))⟩
              · rcases hord2 with hlt | ⟨heqs, hcab⟩
                · have hand1 : Formula.and a b1 ∈ enumPrunedFormulas (d + 1) s' := by
                    obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                      have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                    right
                    refine ⟨sa, by omega, a, ha, ?_⟩
                    simp only [hna, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                    refine ⟨b1, ?_, ?_⟩
                    · have : s'' - sa = sb := by omega
                      rw [this]; exact hb1
                    have hnb1 : b1.isTautZero = false := by rw [htzb]; exact hnb
                    simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                    have : sa < s'' - sa := by omega
                    simp [this]
                  refine Or.inr ⟨.ex (.and a b1), ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                          by simp [Formula.assocWeight, hawb],
                          fun env => exists_congr (fun v => and_congr Iff.rfl (hevb (extendEnv v env))),
                          fun j => by simp [Formula.usesVarAt, huseb (j + 1)], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                  rw [enumPrunedFormulas_step]
                  simp only [List.mem_append, List.mem_flatMap]
                  left; right
                  exact ⟨.and a b1, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, huseb 0, hns_ab.1, hns_ab.2]⟩
                · rcases Formula.cmp_trichotomy a b1 with rfl | hlt_ab1 | hlt_b1a
                  · exact Or.inl ⟨.ex a,
                      by have := b.size_ge_three; have := enumPrunedFormulas_size_eq ha; have := enumPrunedFormulas_size_eq hb; simp [Formula.size]; omega,
                      fun env => exists_congr (fun v => by simp only [Formula.eval]; rw [← hevb (extendEnv v env)]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩)⟩
                  · have hand1 : Formula.and a b1 ∈ enumPrunedFormulas (d + 1) s' := by
                      obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                        have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨sa, by omega, a, ha, ?_⟩
                      simp only [hna, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨b1, ?_, ?_⟩
                      · have : s'' - sa = sb := by omega
                        rw [this]; exact hb1
                      · have hnb1 : b1.isTautZero = false := by rw [htzb]; exact hnb
                        simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                        simp [hlt_ab1]
                    refine Or.inr ⟨.ex (.and a b1), ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                            by simp [Formula.assocWeight, hawb],
                            fun env => exists_congr (fun v => and_congr Iff.rfl (hevb (extendEnv v env))),
                            fun j => by simp [Formula.usesVarAt, huseb (j + 1)], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap]
                    left; right
                    exact ⟨.and a b1, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, huseb 0, hns_ab.1, hns_ab.2]⟩
                  · have hand1 : Formula.and b1 a ∈ enumPrunedFormulas (d + 1) s' := by
                      obtain ⟨s'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
                        have := a.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega : s' ≠ 0)
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨sb, by omega, b1, hb1, ?_⟩
                      have hnb1 : b1.isTautZero = false := by rw [htzb]; exact hnb
                      simp only [hnb1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨a, ?_, ?_⟩
                      · have : s'' - sb = sa := by omega
                        rw [this]; exact ha
                      simp only [hna, Bool.false_eq_true, ↓reduceIte]
                      simp [hlt_b1a]
                    refine Or.inr ⟨.ex (.and b1 a), ?_, by simp [Formula.cmp, hlt_b1a],
                            by simp [Formula.assocWeight, hawb, Nat.add_comm],
                            fun env => exists_congr (fun v => by
                              simp only [Formula.eval]; rw [hevb (extendEnv v env)]; exact and_comm),
                            fun j => by simp [Formula.usesVarAt, huseb (j + 1), Bool.or_comm], rfl, rfl, by cases d <;> simp [Formula.isSplittableAnd]⟩
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap]
                    left; right
                    exact ⟨.and b1 a, hand1, by simp [Formula.usesVarAt, Formula.isSplittableAnd, huseb 0, hns_ab.1, hns_ab.2]⟩
        · simp at hcond
      · rcases hand with ⟨sa, hsa, a, ha, hrest⟩
        split at hrest
        · simp at hrest
        · rename_i hna
          simp only [List.mem_flatMap] at hrest
          rcases hrest with ⟨b, hb, hrest2⟩
          split at hrest2
          · simp at hrest2
          · rename_i hnb
            split at hrest2
            · rename_i hord2
              simp only [List.mem_singleton] at hrest2; subst hrest2
              simp only [Formula.hasSwapPrunable, Bool.or_eq_true] at hswap
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord2
              rcases hswap with hswa | hswb
              · rcases ih sa (by omega) a ha hswa with ⟨a1, hsza, heva⟩ | ⟨a1, ha1, hcmpa, hawa, heva, husea, _, htza, _⟩
                · exact Or.inl ⟨.and a1 b, by simp [Formula.size, enumPrunedFormulas_size_eq hb]; omega,
                    fun env => by simp [Formula.eval, heva env]⟩
                · refine Or.inr ⟨.and a1 b, ?_, by simp [Formula.cmp, hcmpa],
                          by simp [Formula.assocWeight, hawa],
                          fun env => by simp [Formula.eval, heva env],
                          fun j => by simp [Formula.usesVarAt, husea j], rfl, rfl,
                          by cases d <;> simp [Formula.isSplittableAnd, husea 0]⟩
                  rw [enumPrunedFormulas_step]
                  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  right
                  refine ⟨sa, hsa, a1, ha1, ?_⟩
                  have hna1 : a1.isTautZero = false := by rw [htza]; exact Bool.eq_false_iff.mpr hna
                  simp only [hna1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                  refine ⟨b, hb, ?_⟩
                  have hnb' : b.isTautZero = false := Bool.eq_false_iff.mpr hnb
                  simp only [hnb', Bool.false_eq_true, ↓reduceIte]
                  have hord1 : (sa < s' - sa || a1.cmp b == .lt) = true := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
                    rcases hord2 with hlt | hcab
                    · exact Or.inl hlt
                    · exact Or.inr (Formula.cmp_trans a1 a b hcmpa hcab)
                  simp [hord1]
              · rcases ih (s' - sa) (by omega) b hb hswb with ⟨b1, hszb, hevb⟩ | ⟨b1, hb1, hcmpb, hawb, hevb, huseb, _, htzb, _⟩
                · exact Or.inl ⟨.and a b1, by simp [Formula.size, enumPrunedFormulas_size_eq ha]; omega,
                    fun env => by simp [Formula.eval, hevb env]⟩
                · by_cases hlt : sa < s' - sa
                  · refine Or.inr ⟨.and a b1, ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                            by simp [Formula.assocWeight, hawb],
                            fun env => by simp [Formula.eval, hevb env],
                            fun j => by simp [Formula.usesVarAt, huseb j], rfl, rfl,
                            by cases d <;> simp [Formula.isSplittableAnd, huseb 0]⟩
                    rw [enumPrunedFormulas_step]
                    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                    right
                    refine ⟨sa, hsa, a, ha, ?_⟩
                    have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
                    simp only [hna', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                    refine ⟨b1, hb1, ?_⟩
                    have hnb1 : b1.isTautZero = false := by rw [htzb]; exact Bool.eq_false_iff.mpr hnb
                    simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                    simp [hlt]
                  · have heq_sa : sa = s' - sa := by omega
                    rcases Formula.cmp_trichotomy a b1 with rfl | hlt_ab1 | hlt_b1a
                    · exact Or.inl ⟨a,
                        by have := b.size_ge_three; have := enumPrunedFormulas_size_eq ha; omega,
                        fun env => by simp only [Formula.eval]; rw [← hevb env]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
                    · refine Or.inr ⟨.and a b1, ?_, by simp [Formula.cmp, Formula.cmp_refl, hcmpb],
                              by simp [Formula.assocWeight, hawb],
                              fun env => by simp [Formula.eval, hevb env],
                              fun j => by simp [Formula.usesVarAt, huseb j], rfl, rfl,
                              by cases d <;> simp [Formula.isSplittableAnd, huseb 0]⟩
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨sa, hsa, a, ha, ?_⟩
                      have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
                      simp only [hna', Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨b1, hb1, ?_⟩
                      have hnb1 : b1.isTautZero = false := by rw [htzb]; exact Bool.eq_false_iff.mpr hnb
                      simp only [hnb1, Bool.false_eq_true, ↓reduceIte]
                      simp [hlt_ab1]
                    · refine Or.inr ⟨.and b1 a, ?_, by simp [Formula.cmp, hlt_b1a],
                              by simp [Formula.assocWeight, hawb, Nat.add_comm],
                              fun env => by simp only [Formula.eval]; rw [hevb env]; exact and_comm,
                              fun j => by simp [Formula.usesVarAt, huseb j, Bool.or_comm], rfl, rfl,
                              by cases d <;> simp [Formula.isSplittableAnd, huseb 0, Bool.or_comm]⟩
                      rw [enumPrunedFormulas_step]
                      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                      right
                      refine ⟨s' - sa, by omega, b1, hb1, ?_⟩
                      have hnb1 : b1.isTautZero = false := by rw [htzb]; exact Bool.eq_false_iff.mpr hnb
                      simp only [hnb1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
                      refine ⟨a, ?_, ?_⟩
                      · have : s' - (s' - sa) = sa := by omega
                        rw [this]; exact ha
                      · have hna' : a.isTautZero = false := Bool.eq_false_iff.mpr hna
                        simp only [hna', Bool.false_eq_true, ↓reduceIte]
                        simp [hlt_b1a]
            · simp at hrest2

/-! ## 5. Main Soundness Theorem (`enumPrunedSafeExact_step`) -/

theorem enumPrunedSafeExact_step (n : Nat) (φ : Formula 0) (h_size : φ.size = n)
    (m : Nat) (h_uniq : UniqueSol φ m) :
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ UniqueSol ψ m) ∨
    (∃ ψ ∈ enumPrunedSafeExact n, UniqueSol ψ m) := by
  rcases enumPrunedExact_step n φ h_size m h_uniq with hlt | hmem
  · exact Or.inl hlt
  · obtain ⟨ψ₀, hψ₀_mem, hψ₀_uniq, hψ₀_min⟩ :=
      exists_min_cmp (fun ψ => UniqueSol ψ m) (enumPrunedExact n) hmem
    cases hst : ψ₀.hasStrictPrunable with
    | true =>
      obtain ⟨ψ', hsz', hev⟩ := Formula.exists_smaller_of_hasStrictPrunable ψ₀ hst
      have hψ₀_sz : ψ₀.size = n := by
        simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem
        exact enumPrunedFormulas_size_eq hψ₀_mem.1
      have huniq' : UniqueSol ψ' m :=
        ⟨(hev (fun _ => m)).mpr hψ₀_uniq.1, fun m' hm' => hψ₀_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
      exact Or.inl ⟨ψ'.size, by omega, ψ', rfl, huniq'⟩
    | false =>
      cases hsw : ψ₀.hasSwapPrunable with
      | false =>
        exact Or.inr ⟨ψ₀, by simp [enumPrunedSafeExact, Formula.hasPrunableSafe, hψ₀_mem, hst, hsw], hψ₀_uniq⟩
      | true =>
        have hψ₀_fmem : ψ₀ ∈ enumPrunedFormulas 0 n := by
          simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem; exact hψ₀_mem.1
        rcases Formula.exists_lt_of_hasSwapPrunable ψ₀ hψ₀_fmem hsw with
          ⟨ψ', hsz', hev⟩ | ⟨ψ', hψ'_fmem, hcmp, _, hev, _, _, _, _⟩
        · have huniq' : UniqueSol ψ' m :=
            ⟨(hev (fun _ => m)).mpr hψ₀_uniq.1, fun m' hm' => hψ₀_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
          exact Or.inl ⟨ψ'.size, hsz', ψ', rfl, huniq'⟩
        · have huniq' : UniqueSol ψ' m :=
            ⟨(hev (fun _ => m)).mpr hψ₀_uniq.1, fun m' hm' => hψ₀_uniq.2 m' ((hev (fun _ => m')).mp hm')⟩
          have huses' : ψ'.usesFreeVar = true := by
            cases hu : ψ'.usesFreeVar with
            | true => rfl
            | false => exfalso; exact decideNoFreeVar_sound ψ' (by simp [decideNoFreeVar, hu]) m huniq'
          have hψ'_mem : ψ' ∈ enumPrunedExact n := by
            simp [enumPrunedExact, hψ'_fmem, huses']
          exact absurd hcmp (hψ₀_min ψ' hψ'_mem huniq')

/-- Equivalence-level soundness for `enumPrunedSafeExact`: every size-`n` formula `φ`
    is either independent of `x`, equivalent to a strictly smaller formula, or
    equivalent to some `ψ ∈ enumPrunedSafeExact n`. Works for both `UniqueSol` and `MinSol`. -/
theorem enumPrunedSafeExact_step_equiv (n : Nat) (φ : Formula 0) (h_size : φ.size = n) :
    (∀ m : Nat, Sat φ m ↔ Sat φ 0) ∨
    (∃ s' < n, ∃ ψ : Formula 0, ψ.size = s' ∧ ∀ m, Sat ψ m ↔ Sat φ m) ∨
    (∃ ψ ∈ enumPrunedSafeExact n, ∀ m, Sat ψ m ↔ Sat φ m) := by
  obtain ⟨s', hs', φ', hmem', hsz', hev'⟩ := exists_prunedFormula_aux n φ (by omega)
  by_cases hlt : s' < n
  · exact Or.inr (Or.inl ⟨s', hlt, φ', hsz', fun m => hev' (fun _ => m)⟩)
  · have hseq : s' = n := by omega
    rw [hseq] at hmem' hsz'
    cases hfree : φ'.usesFreeVar with
    | false =>
      left; intro m
      simp only [Sat]
      rw [← hev' (fun _ => m), ← hev' (fun _ => 0)]
      have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
        intro i hi; exfalso; omega
      exact Formula.eval_iff_of_not_usesFreeVar φ' hagree hfree
    | true =>
      have hmem_ex : φ' ∈ enumPrunedExact n := by simp [enumPrunedExact, hmem', hfree]
      obtain ⟨ψ₀, hψ₀_mem, hψ₀_eq, hψ₀_min⟩ :=
        exists_min_cmp (fun ψ => ∀ m, Sat ψ m ↔ Sat φ m) (enumPrunedExact n)
          ⟨φ', hmem_ex, fun m => hev' (fun _ => m)⟩
      cases hst : ψ₀.hasStrictPrunable with
      | true =>
        obtain ⟨ψ', hsz'', hev''⟩ := Formula.exists_smaller_of_hasStrictPrunable ψ₀ hst
        have hψ₀_sz : ψ₀.size = n := by
          simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem
          exact enumPrunedFormulas_size_eq hψ₀_mem.1
        exact Or.inr (Or.inl ⟨ψ'.size, by omega, ψ', rfl,
          fun m => (hev'' (fun _ => m)).trans (hψ₀_eq m)⟩)
      | false =>
        cases hsw : ψ₀.hasSwapPrunable with
        | false =>
          exact Or.inr (Or.inr ⟨ψ₀, by simp [enumPrunedSafeExact, Formula.hasPrunableSafe, hψ₀_mem, hst, hsw], hψ₀_eq⟩)
        | true =>
          have hψ₀_fmem : ψ₀ ∈ enumPrunedFormulas 0 n := by
            simp only [enumPrunedExact, List.mem_filter] at hψ₀_mem; exact hψ₀_mem.1
          rcases Formula.exists_lt_of_hasSwapPrunable ψ₀ hψ₀_fmem hsw with
            ⟨ψ', hsz'', hev''⟩ | ⟨ψ', hψ'_fmem, hcmp, _, hev'', _, _, _, _⟩
          · exact Or.inr (Or.inl ⟨ψ'.size, hsz'', ψ', rfl,
              fun m => (hev'' (fun _ => m)).trans (hψ₀_eq m)⟩)
          · have hψ'_eq : ∀ m, Sat ψ' m ↔ Sat φ m := fun m => (hev'' (fun _ => m)).trans (hψ₀_eq m)
            cases hfree' : ψ'.usesFreeVar with
            | false =>
              left; intro m
              rw [← hψ'_eq m, ← hψ'_eq 0]
              have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
                intro i hi; exfalso; omega
              exact Formula.eval_iff_of_not_usesFreeVar ψ' hagree hfree'
            | true =>
              have hψ'_mem : ψ' ∈ enumPrunedExact n := by
                simp [enumPrunedExact, hψ'_fmem, hfree']
              exact absurd hcmp (hψ₀_min ψ' hψ'_mem hψ'_eq)


end RayoFOA
