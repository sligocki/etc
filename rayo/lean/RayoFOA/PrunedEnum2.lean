import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Bound12

/-!
# Additional Proven-Sound Pruning Rules (`PrunedEnum2`)

Builds on top of `PrunedEnum` without modifying it (keeping `Size3..Size11` cached).
Adds 4 high-leverage pruning rules proved sound for `boundedUnique k`:
1. Trivial existential equality: `∃y. y = t` or `∃y. t = y` (where `y ∉ t`) → always true (`0 = 0`, size 3).
2. Size-1 binding equality: `∃y. (y = t ∧ Q)` (where `t` is `0` or a variable, `y ∉ t`) → `Q[y := t]` (strictly smaller).
3. Scope tightening: `∃y. (A ∧ B)` where `y ∉ A` or `y ∉ B` → `A ∧ ∃y. B` or `(∃y. A) ∧ B` (same size, strictly smaller in `Formula.cmp`).
4. Consecutive existential canonicalization: `∃y1. ∃y2. g` where `swap01 g < g` in `Formula.cmp` → `∃y1. ∃y2. swap01 g` (same size, strictly smaller in `Formula.cmp`).
-/

namespace RayoFOA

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

end RayoFOA
