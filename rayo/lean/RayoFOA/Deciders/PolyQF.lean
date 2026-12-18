import RayoFOA.Defs
import RayoFOA.Deciders.Eval
import RayoFOA.Deciders.Verdict

/-!
# Decider 3: Exact Quantifier-Free Univariate Polynomial Solver (`PolyQF`)

Converts any quantifier-free formula `φ : Formula 0` into a proven asymptotic
truth value `(val, B)` such that for all `m > B`, `Sat φ m ↔ val = true`:
- If `val = true`, `φ` has infinitely many solutions (`B + 1` and `B + 2` both satisfy),
  so `φ` has no unique solution.
- If `val = false`, we check `m ∈ {k + 1, ..., B}` directly; if none satisfies,
  then every solution satisfies `m ≤ k`.

Decides 100% of quantifier-free formulas in pure Lean 4.
-/

namespace RayoFOA

abbrev Poly := List Int

namespace Poly

def eval : Poly → Int → Int
  | [], _      => 0
  | c :: cs, x => c + x * eval cs x

def add : Poly → Poly → Poly
  | [], q            => q
  | p, []            => p
  | a :: as, b :: bs => (a + b) :: add as bs

def neg : Poly → Poly
  | []      => []
  | a :: as => (-a) :: neg as

def sub (p q : Poly) : Poly :=
  add p (neg q)

def scale (k : Int) : Poly → Poly
  | []      => []
  | a :: as => (k * a) :: scale k as

def mul : Poly → Poly → Poly
  | [], _      => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

/-- Remove trailing zero coefficients. -/
def trim : Poly → Poly
  | []      => []
  | c :: cs =>
    match trim cs with
    | []  => if c == 0 then [] else [c]
    | cs' => c :: cs'

theorem eval_add (p q : Poly) (x : Int) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b bs =>
      simp only [add, eval, ih bs, Int.mul_add]
      omega

theorem eval_neg (p : Poly) (x : Int) : eval (neg p) x = -eval p x := by
  induction p with
  | nil => simp [neg, eval]
  | cons a as ih =>
    simp only [neg, eval, ih, Int.mul_neg]
    omega

theorem eval_sub (p q : Poly) (x : Int) : eval (sub p q) x = eval p x - eval q x := by
  simp only [sub, eval_add, eval_neg]
  omega

theorem eval_scale (k : Int) (p : Poly) (x : Int) : eval (scale k p) x = k * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons a as ih =>
    simp only [scale, eval, ih, Int.mul_add, Int.mul_left_comm]

theorem eval_mul (p q : Poly) (x : Int) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a as ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, Int.add_mul, Int.mul_assoc]
    omega

theorem eval_trim (p : Poly) (x : Int) : eval (trim p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim]
    cases h : trim cs with
    | nil =>
      have hcs : eval cs x = 0 := by rw [← ih, h]; rfl
      by_cases hc : c = 0
      · simp [hc, eval, hcs]
      · simp [hc, eval, hcs]
    | cons d ds =>
      have hcs : eval cs x = eval (d :: ds) x := by rw [← ih, h]
      simp [eval, hcs]

/-- Predicate: `p` is non-empty and its last (leading) coefficient is non-zero. -/
def IsTrimmedNonEmpty : Poly → Prop
  | []      => False
  | [c]     => c ≠ 0
  | _ :: cs => IsTrimmedNonEmpty cs

theorem trim_isTrimmedNonEmpty (p : Poly) (h : trim p ≠ []) : IsTrimmedNonEmpty (trim p) := by
  induction p with
  | nil => simp [trim] at h
  | cons c cs ih =>
    simp only [trim] at h ⊢
    cases hcs : trim cs with
    | nil =>
      simp only [hcs] at h ⊢
      split at h
      · contradiction
      · rename_i hc
        simp at hc
        simp [IsTrimmedNonEmpty, hc]
    | cons d ds =>
      simp only [hcs] at h ⊢
      have hne : trim cs ≠ [] := by simp [hcs]
      have h_ih := ih hne
      rw [hcs] at h_ih
      exact h_ih

/-- Explicit Horner root bound: for every `x : Nat` with `bound p < x`,
    `eval p x ≠ 0`. -/
def bound : Poly → Nat
  | []      => 0
  | [_]     => 0
  | c :: cs => max (bound cs) c.natAbs

theorem eval_ne_zero_above_bound (p : Poly) (hp : IsTrimmedNonEmpty p)
    (x : Nat) (hx : bound p < x) : eval p (x : Int) ≠ 0 := by
  induction p with
  | nil => cases hp
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [eval]
      exact hp
    | cons d ds =>
      simp only [bound] at hx
      have h_cs : eval (d :: ds) (x : Int) ≠ 0 :=
        ih hp (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
      have h_gt : c.natAbs < x := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hx
      have h_pos : 1 ≤ (eval (d :: ds) (x : Int)).natAbs := by
        cases h_nat : (eval (d :: ds) (x : Int)).natAbs with
        | zero =>
          have : eval (d :: ds) (x : Int) = 0 := Int.natAbs_eq_zero.mp h_nat
          contradiction
        | succ k => omega
      have h_mul : c.natAbs < ((x : Int) * eval (d :: ds) (x : Int)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h1 : x * 1 ≤ x * (eval (d :: ds) (x : Int)).natAbs := Nat.mul_le_mul_left x h_pos
        omega
      intro hzero
      change c + (x : Int) * eval (d :: ds) (x : Int) = 0 at hzero
      have heq : ((x : Int) * eval (d :: ds) (x : Int)) = -c := by omega
      have habs : ((x : Int) * eval (d :: ds) (x : Int)).natAbs = c.natAbs := by
        rw [heq, Int.natAbs_neg]
      omega

end Poly

/-- Convert a term `t : Term d` into a univariate polynomial in the top-level
    free variable `Fin.last d` (returning `none` if any bound variable occurs).
    Indexed by free `d` so Lean compiles this via pure structural recursion. -/
def polyOfTerm {d : Nat} : Term d → Option Poly
  | .zero    => some []
  | .var i   => if i.val == d then some [0, 1] else none
  | .succ t  => (polyOfTerm t).map (fun p => Poly.add p [1])
  | .add a b =>
    match polyOfTerm a, polyOfTerm b with
    | some pa, some pb => some (Poly.add pa pb)
    | _, _             => none
  | .mul a b =>
    match polyOfTerm a, polyOfTerm b with
    | some pa, some pb => some (Poly.mul pa pb)
    | _, _             => none

theorem polyOfTerm_eval {d : Nat} (t : Term d) (p : Poly) (m : Nat)
    (env : Fin (d + 1) → Nat) (hfree : env ⟨d, Nat.lt_succ_self d⟩ = m)
    (hp : polyOfTerm t = some p) :
    Poly.eval p (m : Int) = (t.eval env : Int) := by
  induction t generalizing p with
  | zero =>
    simp [polyOfTerm] at hp; subst hp; rfl
  | var i =>
    simp only [polyOfTerm] at hp
    split at hp
    · rename_i hi
      simp at hi hp
      subst hp
      have hfin : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hi
      rw [hfin]
      simp [Poly.eval, Term.eval, hfree]
    · simp at hp
  | succ t ih =>
    simp only [polyOfTerm, Option.map_eq_some_iff] at hp
    obtain ⟨pt, hpt, rfl⟩ := hp
    simp only [Poly.eval_add, ih pt hpt, Term.eval, Poly.eval, Int.mul_zero, Int.add_zero]
    omega
  | add a b iha ihb =>
    simp only [polyOfTerm] at hp
    cases ha : polyOfTerm a with
    | none => simp [ha] at hp
    | some pa =>
      cases hb : polyOfTerm b with
      | none => simp [ha, hb] at hp
      | some pb =>
        simp [ha, hb] at hp; subst hp
        simp only [Poly.eval_add, iha pa ha, ihb pb hb, Term.eval]
        omega
  | mul a b iha ihb =>
    simp only [polyOfTerm] at hp
    cases ha : polyOfTerm a with
    | none => simp [ha] at hp
    | some pa =>
      cases hb : polyOfTerm b with
      | none => simp [ha, hb] at hp
      | some pb =>
        simp [ha, hb] at hp; subst hp
        simp only [Poly.eval_mul, iha pa ha, ihb pb hb, Term.eval, Int.natCast_mul]

/-- For a quantifier-free formula `φ : Formula d` mentioning only the free
    variable `Fin.last d`, return `some (val, B)` such that for all `m > B`,
    `φ.eval env ↔ val = true` whenever `env (Fin.last d) = m`.
    Purely structural on `φ` (no well-founded recursion!). -/
def qfAsymptotic {d : Nat} : Formula d → Option (Bool × Nat)
  | .eq a b =>
    match polyOfTerm a, polyOfTerm b with
    | some pa, some pb =>
      let diff := Poly.trim (Poly.sub pa pb)
      match diff with
      | [] => some (true, 0)
      | _  => some (false, Poly.bound diff)
    | _, _ => none
  | .not f =>
    match qfAsymptotic f with
    | some (v, b) => some (!v, b)
    | none        => none
  | .and a b =>
    match qfAsymptotic a, qfAsymptotic b with
    | some (va, ba), some (vb, bb) => some (va && vb, max ba bb)
    | _, _ => none
  | .ex _ => none

theorem qfAsymptotic_sound_gen {d : Nat} (φ : Formula d) :
    ∀ (v : Bool) (B : Nat),
      qfAsymptotic φ = some (v, B) →
      ∀ (m : Nat) (env : Fin (d + 1) → Nat),
        env ⟨d, Nat.lt_succ_self d⟩ = m → B < m → (φ.eval env ↔ v = true) := by
  induction φ with
  | eq a b =>
    intro v B h m env hfree hm
    simp only [qfAsymptotic] at h
    cases ha : polyOfTerm a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : polyOfTerm b with
      | none => simp [ha, hb] at h
      | some pb =>
        simp only [ha, hb] at h
        generalize hdiff : Poly.trim (Poly.sub pa pb) = diff at h
        cases diff with
        | nil =>
          simp at h
          rcases h with ⟨rfl, rfl⟩
          have hev : Poly.eval (Poly.sub pa pb) (m : Int) = 0 := by
            rw [← Poly.eval_trim, hdiff]; rfl
          rw [Poly.eval_sub, polyOfTerm_eval a pa m env hfree ha,
              polyOfTerm_eval b pb m env hfree hb] at hev
          simp only [Formula.eval]
          constructor
          · intro _; trivial
          · intro _; omega
        | cons c cs =>
          simp at h
          rcases h with ⟨rfl, rfl⟩
          have hne_nil : Poly.trim (Poly.sub pa pb) ≠ [] := by rw [hdiff]; simp
          have htrim : Poly.IsTrimmedNonEmpty (c :: cs) := by
            rw [← hdiff]; exact Poly.trim_isTrimmedNonEmpty _ hne_nil
          have hne : Poly.eval (c :: cs) (m : Int) ≠ 0 :=
            Poly.eval_ne_zero_above_bound (c :: cs) htrim m hm
          rw [← hdiff, Poly.eval_trim, Poly.eval_sub,
              polyOfTerm_eval a pa m env hfree ha,
              polyOfTerm_eval b pb m env hfree hb] at hne
          simp only [Formula.eval]
          constructor
          · intro heq; exfalso; apply hne; omega
          · intro hc; cases hc
  | not f ih =>
    intro v B h m env hfree hm
    simp only [qfAsymptotic] at h
    cases hf : qfAsymptotic f with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨vf, Bf⟩
      simp [hf] at h
      rcases h with ⟨hv, rfl⟩
      have hiff := ih vf Bf hf m env hfree hm
      simp only [Formula.eval]
      cases vf <;> simp at hv hiff ⊢ <;> subst hv <;> simp [hiff]
  | and a b iha ihb =>
    intro v B h m env hfree hm
    simp only [qfAsymptotic] at h
    cases ha : qfAsymptotic a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : qfAsymptotic b with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pa with ⟨va, Ba⟩
        rcases pb with ⟨vb, Bb⟩
        simp [ha, hb] at h
        rcases h with ⟨rfl, rfl⟩
        have hia := iha va Ba ha m env hfree (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm)
        have hib := ihb vb Bb hb m env hfree (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm)
        simp only [Formula.eval]
        rw [hia, hib]
        simp
  | ex _ _ =>
    intro _ _ h; simp [qfAsymptotic] at h

theorem qfAsymptotic_sound (φ : Formula 0) (v : Bool) (B : Nat)
    (h : qfAsymptotic φ = some (v, B)) :
    ∀ m : Nat, B < m → (Sat φ m ↔ v = true) :=
  fun m hm => qfAsymptotic_sound_gen φ v B h m (fun _ => m) rfl hm

/-- Check that `evalFormula 0 (fun _ => m) φ = .tfalse` for all `m` with `lo ≤ m ≤ hi`. -/
def allFalseRange (φ : Formula 0) (lo : Nat) : Nat → Bool
  | 0 => if lo == 0 then evalFormula 0 (fun _ => 0) φ == .tfalse else true
  | hi + 1 =>
    if lo ≤ hi + 1 then
      (evalFormula 0 (fun _ => hi + 1) φ == .tfalse) && allFalseRange φ lo hi
    else true

theorem allFalseRange_sound (φ : Formula 0) (lo hi : Nat)
    (h : allFalseRange φ lo hi = true) :
    ∀ m : Nat, lo ≤ m → m ≤ hi → ¬ Sat φ m := by
  induction hi with
  | zero =>
    intro m hlo hhi
    have hm : m = 0 := by omega
    have hlo0 : lo = 0 := by omega
    subst hm hlo0
    simp [allFalseRange] at h
    exact evalFormula_tfalse h
  | succ k ih =>
    intro m hlo hhi
    simp only [allFalseRange] at h
    have hle : lo ≤ k + 1 := by omega
    simp only [hle, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
    · exact evalFormula_tfalse h.1
    · exact ih h.2 m hlo (Nat.le_of_lt_succ hlt)

/-- Decider 3a: proves `∀ m, ¬ Sat φ m` for unsatisfiable quantifier-free formulas. -/
def decideQFUnsat (φ : Formula 0) : Bool :=
  match qfAsymptotic φ with
  | some (false, B) => allFalseRange φ 0 B
  | _ => false

theorem decideQFUnsat_sound (φ : Formula 0) (h : decideQFUnsat φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  simp only [decideQFUnsat] at h
  cases hq : qfAsymptotic φ with
  | none => simp [hq] at h
  | some p =>
    rcases p with ⟨v, B⟩
    cases v with
    | true => simp [hq] at h
    | false =>
      simp [hq] at h
      intro m
      by_cases hm : m ≤ B
      · exact allFalseRange_sound φ 0 B h m (Nat.zero_le m) hm
      · have hgt : B < m := Nat.lt_of_not_le hm
        have hiff := qfAsymptotic_sound φ false B hq m hgt
        intro hsat
        exact Bool.false_ne_true (hiff.mp hsat)

/-- Decider 3b: decides `∀ m, UniqueSol φ m → m ≤ k` for ALL quantifier-free formulas! -/
def decidePolyQF (k : Nat) (φ : Formula 0) : Bool :=
  match qfAsymptotic φ with
  | none            => false
  | some (true, _)  => true
  | some (false, B) => allFalseRange φ (k + 1) B

theorem decidePolyQF_sound (k : Nat) (φ : Formula 0) (h : decidePolyQF k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  simp only [decidePolyQF] at h
  cases hq : qfAsymptotic φ with
  | none => simp [hq] at h
  | some p =>
    rcases p with ⟨v, B⟩
    cases v with
    | true =>
      have h1 : Sat φ (B + 1) := (qfAsymptotic_sound φ true B hq (B + 1) (by omega)).mpr rfl
      have h2 : Sat φ (B + 2) := (qfAsymptotic_sound φ true B hq (B + 2) (by omega)).mpr rfl
      intro m ⟨_, huniq⟩
      have e1 := huniq (B + 1) h1
      have e2 := huniq (B + 2) h2
      omega
    | false =>
      simp [hq] at h
      intro m ⟨hm, _⟩
      by_cases hle : m ≤ k
      · exact hle
      · exfalso
        by_cases hB : m ≤ B
        · exact allFalseRange_sound φ (k + 1) B h m (by omega) hB hm
        · have hiff := qfAsymptotic_sound φ false B hq m (by omega)
          exact Bool.false_ne_true (hiff.mp hm)

/-- Verdict decider for quantifier-free formulas via univariate polynomial asymptotics. -/
def verdictPolyQF (φ : Formula 0) : Verdict :=
  match qfAsymptotic φ with
  | none            => .unknown
  | some (true, B)  => .notUnique (some (B + 1))
  | some (false, B) =>
    if allFalseRange φ 0 B then .unsat else .allLe B

theorem verdictPolyQF_sound (φ : Formula 0) : (verdictPolyQF φ).Holds φ := by
  unfold verdictPolyQF
  cases hq : qfAsymptotic φ with
  | none => trivial
  | some p =>
    rcases p with ⟨v, B⟩
    cases v with
    | true =>
      exact Verdict.holdsP_notUnique_of_satAbove (fun m hgt =>
        (qfAsymptotic_sound φ true B hq m hgt).mpr rfl)
    | false =>
      simp only []
      split
      · rename_i hall
        intro m hm
        by_cases hle : m ≤ B
        · exact allFalseRange_sound φ 0 B hall m (Nat.zero_le m) hle hm
        · exact Bool.false_ne_true ((qfAsymptotic_sound φ false B hq m (by omega)).mp hm)
      · intro m hm
        by_cases hle : m ≤ B
        · exact hle
        · exact False.elim (Bool.false_ne_true ((qfAsymptotic_sound φ false B hq m (by omega)).mp hm))

def polyQFDecider : Decider := ⟨verdictPolyQF, verdictPolyQF_sound⟩

end RayoFOA
