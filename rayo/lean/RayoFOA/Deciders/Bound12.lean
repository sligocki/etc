import RayoFOA.Deciders.Combined

/-!
# Extended Deciders for `n = 12+` (`Bound12`)

Adds 5 targeted, proven-sound deciders on top of `decideBound` without modifying
existing `Size3`..`Size11` proofs:
1. `decideGt2`: `Term.geTerm2` / `Term.gtTerm2` adds `u * v ≥ b` when `u ≥ b ∧ v ≥ b`.
2. `decideForallExBound k`: instantiates `y1 ∈ {0, 1, 2}` in `¬∃y1. ¬∃y2. a = b` with
   `eqBivUnsatAbove k`, and `y1 ∈ {0, 1, 2, 3}` in `¬∃y1. ¬(a = b)` with `polyUnsatAbove k`.
3. `decideExNotEx2`: extends `exAlwaysSat` with `peelBothSucc`, `y + t1 = t2` (`t2 ≥ t1`),
   `y + y = t` (`t` even), and `y + y = y + t` / `t1 + (y + t2)`.
4. `decideNotExExDom2 k`: checks `¬∃y1. ∃y2. a = b` at `x ∈ {0, 1, 2, 3}` with `y = 0, 1, ≥ 2`
   split in `eqBivUnsat2`.
5. `decideExLinMult k`: proves `∃y1. a = b` has multiple solutions when linear in `y1`
   (`bivLinY1SatAbove k`) or linear in `x` (`a - b = p0(y) - x` with 2 distinct values).
-/

namespace RayoFOA

/-! ## 1. Upgraded `geTerm2` / `gtTerm2` (adds `u ≥ b ∧ v ≥ b → u * v ≥ b`) -/

def Term.geTerm2 {d : Nat} (a b : Term d) : Bool :=
  if a == b || b == .zero then true
  else match a, b with
  | .succ a', .succ b' => a'.geTerm2 b'
  | .succ a', _ => a'.geTerm2 b
  | .add u v, _ => u.geTerm2 b || v.geTerm2 b
  | .mul u v, _ =>
    (u.geTerm2 b && v.isAlwaysPos) ||
    (v.geTerm2 b && u.isAlwaysPos) ||
    (u.geTerm2 b && v.geTerm2 b)
  | _, _ => false

theorem Term.eval_geTerm2 {d : Nat} (a b : Term d) (h : a.geTerm2 b = true)
    (env : Fin (d + 1) → Nat) : b.eval env ≤ a.eval env := by
  induction a generalizing b with
  | zero | var _ =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp at h
  | succ a' ih =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · cases b with
      | succ b' => have := ih b' h; simp only [Term.eval]; omega
      | zero | var _ | add _ _ | mul _ _ => have := ih _ h; simp only [Term.eval] at this ⊢; omega
  | add u v ihu ihv =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp only [Bool.or_eq_true] at h
      simp only [Term.eval]
      rcases h with hu | hv
      · have := ihu b hu; omega
      · have := ihv b hv; omega
  | mul u v ihu ihv =>
    unfold Term.geTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact Nat.le_refl _
      · simp [Term.eval]
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with (⟨hu, hv⟩ | ⟨hv, hu⟩) | ⟨hu, hv⟩
      · have h1 := ihu b hu
        have h2 := Term.eval_pos_of_isAlwaysPos v hv env
        have := Nat.mul_le_mul_left (u.eval env) h2
        omega
      · have h1 := ihv b hv
        have h2 := Term.eval_pos_of_isAlwaysPos u hu env
        have := Nat.mul_le_mul_right (v.eval env) h2
        omega
      · have h1 := ihu b hu
        have h2 := ihv b hv
        have h3 := Nat.mul_le_mul h1 h2
        have h4 := Nat.le_mul_self (b.eval env)
        omega

def Term.gtTerm2 {d : Nat} (a b : Term d) : Bool :=
  if b == .zero && a.isAlwaysPos then true
  else match a with
  | .succ a' => a'.geTerm2 b
  | .add u v => (u.geTerm2 b && v.isAlwaysPos) || (v.geTerm2 b && u.isAlwaysPos) ||
                u.gtTerm2 b || v.gtTerm2 b
  | .mul u v => (u.gtTerm2 b && v.isAlwaysPos) || (v.gtTerm2 b && u.isAlwaysPos)
  | _ => false

theorem Term.eval_gtTerm2 {d : Nat} (a b : Term d) (h : a.gtTerm2 b = true)
    (env : Fin (d + 1) → Nat) : b.eval env < a.eval env := by
  induction a with
  | zero | var _ =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hc.2 env
    · simp at h
  | succ a' =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp [Term.eval]
    · have := Term.eval_geTerm2 a' b h env; simp [Term.eval]; omega
  | add u v ihu ihv =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hc.2 env
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ((⟨hu, hv⟩ | ⟨hv, hu⟩) | hu) | hv
      · have := Term.eval_geTerm2 u b hu env; have := Term.eval_pos_of_isAlwaysPos v hv env; omega
      · have := Term.eval_geTerm2 v b hv env; have := Term.eval_pos_of_isAlwaysPos u hu env; omega
      · have := ihu hu; omega
      · have := ihv hv; omega
  | mul u v ihu ihv =>
    unfold Term.gtTerm2 at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1]; simp only [Term.eval]
      exact Term.eval_pos_of_isAlwaysPos _ hc.2 env
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [Term.eval]
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have h1 := ihu hu; have h2 := Term.eval_pos_of_isAlwaysPos v hv env
        have := Nat.mul_le_mul_left (u.eval env) h2; omega
      · have h1 := ihv hv; have h2 := Term.eval_pos_of_isAlwaysPos u hu env
        have := Nat.mul_le_mul_right (v.eval env) h2; omega

def decideGt2 : Formula 0 → Bool
  | .ex (.ex (.eq a b)) => a.gtTerm2 b || b.gtTerm2 a
  | .ex (.ex (.ex (.eq a b))) => a.gtTerm2 b || b.gtTerm2 a
  | .ex (.eq a b) => a.gtTerm2 b || b.gtTerm2 a
  | _ => false

theorem decideGt2_sound (φ : Formula 0) (h : decideGt2 φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.ex (.eq a b)) =>
    simp only [decideGt2, Bool.or_eq_true] at h
    intro m ⟨v1, v2, heq⟩
    simp only [Formula.eval] at heq
    rcases h with h1 | h2
    · have := Term.eval_gtTerm2 a b h1 (extendEnv v2 (extendEnv v1 (fun _ => m))); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv v2 (extendEnv v1 (fun _ => m))); omega
  | .ex (.ex (.ex (.eq a b))) =>
    simp only [decideGt2, Bool.or_eq_true] at h
    intro m ⟨v1, v2, v3, heq⟩
    simp only [Formula.eval] at heq
    rcases h with h1 | h2
    · have := Term.eval_gtTerm2 a b h1 (extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv v3 (extendEnv v2 (extendEnv v1 (fun _ => m)))); omega
  | .ex (.eq a b) =>
    simp only [decideGt2, Bool.or_eq_true] at h
    intro m ⟨v1, heq⟩
    simp only [Formula.eval] at heq
    rcases h with h1 | h2
    · have := Term.eval_gtTerm2 a b h1 (extendEnv v1 (fun _ => m)); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv v1 (fun _ => m)); omega
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _))
  | .ex (.ex (.ex (.not _))) | .ex (.ex (.ex (.and _ _))) | .ex (.ex (.ex (.ex _))) =>
    simp [decideGt2] at h

/-! ## 2. `decideForallExBound k`: bounded instantiation for `¬∃¬` and `¬∃¬∃` -/

/-- True if `a(x) ≠ b(x)` for all `x ≥ k + 1` (via shifted univariate positivity). -/
def polyUnsatAbove (k : Nat) (a b : Term 0) : Bool :=
  match polyOfTerm a, polyOfTerm b with
  | some pa, some pb =>
    let c : Int := ((k + 1 : Nat) : Int)
    ((Poly.sub pa pb).shiftBy c).isStrictlyPosNat ||
    ((Poly.sub pb pa).shiftBy c).isStrictlyPosNat
  | _, _ => false

theorem polyUnsatAbove_sound (k : Nat) (a b : Term 0) (h : polyUnsatAbove k a b = true)
    (m : Nat) (hm : k < m) : a.eval (fun _ => m) ≠ b.eval (fun _ => m) := by
  simp only [polyUnsatAbove] at h
  cases ha : polyOfTerm a with
  | none => simp [ha] at h
  | some pa =>
    cases hb : polyOfTerm b with
    | none => simp [ha, hb] at h
    | some pb =>
      simp only [ha, hb, Bool.or_eq_true] at h
      let x' : Nat := m - (k + 1)
      have hmx : (x' : Int) + ((k + 1 : Nat) : Int) = (m : Int) := by omega
      have hea := polyOfTerm_eval a pa m (fun _ => m) rfl ha
      have heb := polyOfTerm_eval b pb m (fun _ => m) rfl hb
      intro heq
      rcases h with h1 | h2
      · have hpos := Poly.eval_pos_of_isStrictlyPosNat _ h1 x'
        rw [Poly.eval_shiftBy, hmx, Poly.eval_sub, hea, heb, heq] at hpos; omega
      · have hpos := Poly.eval_pos_of_isStrictlyPosNat _ h2 x'
        rw [Poly.eval_shiftBy, hmx, Poly.eval_sub, hea, heb, heq] at hpos; omega

def decideForallExBound (k : Nat) : Formula 0 → Bool
  | .not (.ex (.not (.eq a b))) =>
    polyUnsatAbove k (a.substY1To0 0) (b.substY1To0 0) ||
    polyUnsatAbove k (a.substY1To0 1) (b.substY1To0 1) ||
    polyUnsatAbove k (a.substY1To0 2) (b.substY1To0 2) ||
    polyUnsatAbove k (a.substY1To0 3) (b.substY1To0 3)
  | .not (.ex (.not (.ex (.eq a b)))) =>
    eqBivUnsatAbove k (a.substY1 0) (b.substY1 0) ||
    eqBivUnsatAbove k (a.substY1 1) (b.substY1 1) ||
    eqBivUnsatAbove k (a.substY1 2) (b.substY1 2)
  | _ => false

theorem decideForallExBound_sound (k : Nat) (φ : Formula 0) (h : decideForallExBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hsat, _⟩
  by_cases hle : m ≤ k
  · exact hle
  · exfalso
    have hgt : k < m := by omega
    match φ with
    | .not (.ex (.not (.eq a b))) =>
      simp only [decideForallExBound, Bool.or_eq_true] at h
      have go : ∀ c : Nat, polyUnsatAbove k (a.substY1To0 c) (b.substY1To0 c) = true → False := by
        intro c hc
        apply hsat; refine ⟨c, ?_⟩
        have hne := polyUnsatAbove_sound k (a.substY1To0 c) (b.substY1To0 c) hc m hgt
        rw [Term.eval_substY1To0, Term.eval_substY1To0] at hne
        exact hne
      rcases h with ((h0 | h1) | h2) | h3
      · exact go 0 h0
      · exact go 1 h1
      · exact go 2 h2
      · exact go 3 h3
    | .not (.ex (.not (.ex (.eq a b)))) =>
      simp only [decideForallExBound, Bool.or_eq_true] at h
      have go : ∀ c : Nat, eqBivUnsatAbove k (a.substY1 c) (b.substY1 c) = true → False := by
        intro c hc
        apply hsat; refine ⟨c, ?_⟩
        rintro ⟨y2, hy2⟩
        have hne := eqBivUnsatAbove_sound k (a.substY1 c) (b.substY1 c) hc m y2 hgt
        rw [Term.eval_substY1, Term.eval_substY1] at hne
        exact hne hy2
      rcases h with (h0 | h1) | h2
      · exact go 0 h0
      · exact go 1 h1
      · exact go 2 h2
    | .eq _ _ | .and _ _ | .ex _
    | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
    | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
    | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
    | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
    | .not (.ex (.not (.ex (.ex _)))) =>
      simp [decideForallExBound] at h

/-! ## 3. `decideExNotEx2`: extended `exAlwaysSat` for `∃y1. ¬(∃y2. a = b)` -/

private def termNoVar0' {d : Nat} : Term (d + 1) → Bool
  | .zero => true
  | .var i => i.val != 0
  | .succ t => termNoVar0' t
  | .add a b => termNoVar0' a && termNoVar0' b
  | .mul a b => termNoVar0' a && termNoVar0' b

private theorem term_eval_indep_var0' {d : Nat} (t : Term (d + 1)) (h : termNoVar0' t = true)
    (v1 v2 : Nat) (env : Fin (d + 1) → Nat) :
    t.eval (extendEnv v1 env) = t.eval (extendEnv v2 env) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => simp [termNoVar0'] at h
    | succ n => rfl
  | succ s ih => simp [Term.eval, ih h]
  | add a b iha ihb =>
    simp only [termNoVar0', Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [termNoVar0', Bool.and_eq_true] at h
    simp [Term.eval, iha h.1, ihb h.2]

/-- True if `∃y. lhs = rhs` has a guaranteed witness via additive / double / peel-succ patterns. -/
private def exAddSatHalf {d : Nat} (lhs rhs : Term (d + 1)) : Bool :=
  let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
  match lhs with
  | .add u v =>
    -- y + y = t (even, no y) or y + y = y + t or y + y = t1 + (y + t2)
    (u == v0 && v == v0 &&
      ((termNoVar0' rhs && rhs.isAlwaysEven) ||
       (match rhs with
        | .add a b =>
          (a == v0 && termNoVar0' b) || (b == v0 && termNoVar0' a) ||
          (termNoVar0' a && match b with
            | .add c e => (c == v0 && termNoVar0' e) || (e == v0 && termNoVar0' c)
            | _ => false) ||
          (termNoVar0' b && match a with
            | .add c e => (c == v0 && termNoVar0' e) || (e == v0 && termNoVar0' c)
            | _ => false)
        | _ => false))) ||
    -- y + t1 = rhs with t1, rhs indep of y and rhs ≥ t1
    (u == v0 && termNoVar0' v && termNoVar0' rhs && rhs.geTerm2 v) ||
    (v == v0 && termNoVar0' u && termNoVar0' rhs && rhs.geTerm2 u)
  | _ => false

private theorem exAddSatHalf_sound {d : Nat} (lhs rhs : Term (d + 1))
    (h : exAddSatHalf lhs rhs = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, lhs.eval (extendEnv v env) = rhs.eval (extendEnv v env) := by
  let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
  cases lhs with
  | add u v =>
    simp only [exAddSatHalf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨⟨rfl, rfl⟩, hd⟩ | ⟨⟨⟨rfl, hv⟩, hr⟩, hge⟩) | ⟨⟨⟨rfl, hu⟩, hr⟩, hge⟩
    · rcases hd with ⟨hr, hev⟩ | hadd
      · let y := rhs.eval (extendEnv 0 env) / 2
        have h2 := Term.eval_even rhs hev (extendEnv 0 env)
        have hrhs := term_eval_indep_var0' rhs hr y 0 env
        refine ⟨y, ?_⟩
        simp only [Term.eval, extendEnv, hrhs]; omega
      · cases rhs with
        | add a b =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadd
          rcases hadd with ((⟨rfl, hb⟩ | ⟨rfl, ha⟩) | ⟨ha, hb⟩) | ⟨hb, ha⟩
          · let y := b.eval (extendEnv 0 env)
            refine ⟨y, ?_⟩
            simp only [Term.eval, extendEnv, term_eval_indep_var0' b hb y 0 env]; omega
          · let y := a.eval (extendEnv 0 env)
            refine ⟨y, ?_⟩
            simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env]; omega
          · cases b with
            | add c e =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
              rcases hb with ⟨rfl, he⟩ | ⟨rfl, hc⟩
              · let y := a.eval (extendEnv 0 env) + e.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env,
                  term_eval_indep_var0' e he y 0 env]; omega
              · let y := a.eval (extendEnv 0 env) + c.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env,
                  term_eval_indep_var0' c hc y 0 env]; omega
            | zero | var _ | succ _ | mul _ _ => simp at hb
          · cases a with
            | add c e =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
              rcases ha with ⟨rfl, he⟩ | ⟨rfl, hc⟩
              · let y := e.eval (extendEnv 0 env) + b.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' e he y 0 env,
                  term_eval_indep_var0' b hb y 0 env]; omega
              · let y := c.eval (extendEnv 0 env) + b.eval (extendEnv 0 env)
                refine ⟨y, ?_⟩
                simp only [Term.eval, extendEnv, term_eval_indep_var0' c hc y 0 env,
                  term_eval_indep_var0' b hb y 0 env]; omega
            | zero | var _ | succ _ | mul _ _ => simp at ha
        | zero | var _ | succ _ | mul _ _ => simp at hadd
    · let y := rhs.eval (extendEnv 0 env) - v.eval (extendEnv 0 env)
      have hle := Term.eval_geTerm2 rhs v hge (extendEnv 0 env)
      refine ⟨y, ?_⟩
      simp only [Term.eval, extendEnv, term_eval_indep_var0' v hv y 0 env,
        term_eval_indep_var0' rhs hr y 0 env]; omega
    · let y := rhs.eval (extendEnv 0 env) - u.eval (extendEnv 0 env)
      have hle := Term.eval_geTerm2 rhs u hge (extendEnv 0 env)
      refine ⟨y, ?_⟩
      simp only [Term.eval, extendEnv, term_eval_indep_var0' u hu y 0 env,
        term_eval_indep_var0' rhs hr y 0 env]; omega
  | zero | var _ | succ _ | mul _ _ => simp [exAddSatHalf] at h

/-- Structural on `a`: peel matching `.succ` on both sides, then check `exAlwaysSat` or `exAddSatHalf`. -/
private def exEqSatPeel {d : Nat} : Term (d + 1) → Term (d + 1) → Bool
  | .succ a, .succ b => exEqSatPeel a b
  | a, b => exAlwaysSat (.eq a b) || exAddSatHalf a b || exAddSatHalf b a

private theorem exEqSatPeel_sound {d : Nat} (a b : Term (d + 1))
    (h : exEqSatPeel a b = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, a.eval (extendEnv v env) = b.eval (extendEnv v env) := by
  induction a generalizing b with
  | succ a' ih =>
    cases b with
    | succ b' =>
      obtain ⟨v, hv⟩ := ih b' h
      exact ⟨v, by simp [Term.eval, hv]⟩
    | zero | var _ | add _ _ | mul _ _ =>
      simp only [exEqSatPeel, Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · exact exAlwaysSat_sound (.eq _ _) h1 env
      · exact exAddSatHalf_sound _ _ h2 env
      · obtain ⟨v, hv⟩ := exAddSatHalf_sound _ _ h3 env; exact ⟨v, hv.symm⟩
  | zero | var _ | add _ _ | mul _ _ =>
    simp only [exEqSatPeel, Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · exact exAlwaysSat_sound (.eq _ _) h1 env
    · exact exAddSatHalf_sound _ _ h2 env
    · obtain ⟨v, hv⟩ := exAddSatHalf_sound _ _ h3 env; exact ⟨v, hv.symm⟩

def decideExNotEx2 : Formula 0 → Bool
  | .ex (.not (.ex (.eq a b))) => exEqSatPeel a b
  | .ex (.not (.ex (.not (.eq a b)))) =>
    a.gtTerm2 b || b.gtTerm2 a ||
    (a == .var 0 && b.isAlwaysPos) || (b == .var 0 && a.isAlwaysPos)
  | .ex (.ex (.not (.ex (.eq a b)))) => exEqSatPeel a b
  | .not (.ex (.eq a b)) => exEqSatPeel a b
  | _ => false

theorem decideExNotEx2_sound (φ : Formula 0) (h : decideExNotEx2 φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    intro m ⟨v1, hv1⟩
    exact hv1 (exEqSatPeel_sound a b h (extendEnv v1 (fun _ => m)))
  | .ex (.not (.ex (.not (.eq a b)))) =>
    simp only [decideExNotEx2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    intro m ⟨v1, hv1⟩
    refine hv1 ⟨0, ?_⟩
    simp only [Formula.eval]
    rcases h with ((h1 | h2) | ⟨rfl, hb⟩) | ⟨rfl, ha⟩
    · have := Term.eval_gtTerm2 a b h1 (extendEnv 0 (extendEnv v1 (fun _ => m))); omega
    · have := Term.eval_gtTerm2 b a h2 (extendEnv 0 (extendEnv v1 (fun _ => m))); omega
    · have := Term.eval_pos_of_isAlwaysPos b hb (extendEnv 0 (extendEnv v1 (fun _ => m)))
      simp only [Term.eval, extendEnv]; omega
    · have := Term.eval_pos_of_isAlwaysPos a ha (extendEnv 0 (extendEnv v1 (fun _ => m)))
      simp only [Term.eval, extendEnv]; omega
  | .ex (.ex (.not (.ex (.eq a b)))) =>
    intro m ⟨v1, v2, hv2⟩
    exact hv2 (exEqSatPeel_sound a b h (extendEnv v2 (extendEnv v1 (fun _ => m))))
  | .not (.ex (.eq a b)) =>
    intro m hm
    exact hm (exEqSatPeel_sound a b h (fun _ => m))
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .ex (.eq _ _) | .ex (.and _ _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _)))) | .ex (.not (.ex (.not (.ex _))))
  | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.ex (.eq _ _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .ex (.ex (.not (.eq _ _))) | .ex (.ex (.not (.not _))) | .ex (.ex (.not (.and _ _)))
  | .ex (.ex (.not (.ex (.not _)))) | .ex (.ex (.not (.ex (.and _ _)))) | .ex (.ex (.not (.ex (.ex _)))) =>
    simp [decideExNotEx2] at h

/-! ## 4. `decideNotExExDom2 k`: `¬∃y1. ∃y2. a = b` with `y = 0, 1, ≥ 2` split at `x ∈ {0, 1, 2, 3}` -/

private def bivDiffUnsat' (d1 d2 : BivPoly) : Bool :=
  d1.isStrictlyPosNat || d2.isStrictlyPosNat || d1.isAlwaysOdd

private theorem bivDiffUnsat'_sound (d1 d2 : BivPoly) (h : bivDiffUnsat' d1 d2 = true)
    (x y : Nat) (hneg : BivPoly.eval d2 (x : Int) (y : Int) = -BivPoly.eval d1 (x : Int) (y : Int)) :
    BivPoly.eval d1 (x : Int) (y : Int) ≠ 0 := by
  simp only [bivDiffUnsat', Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · have := BivPoly.eval_pos_of_isStrictlyPosNat d1 h1 x y; omega
  · have := BivPoly.eval_pos_of_isStrictlyPosNat d2 h2 x y; omega
  · have hodd := BivPoly.eval_odd_of_isAlwaysOdd d1 h3 (x : Int) (y : Int)
    intro hz; rw [hz] at hodd; exact hodd rfl

private def bivAtZeroUnsat' (d1 d2 : BivPoly) : Bool :=
  match d1, d2 with
  | p1 :: _, p2 :: _ => p1.isStrictlyPosNat || p2.isStrictlyPosNat || p1.isAlwaysOdd
  | _, _ => false

private theorem bivAtZeroUnsat'_sound (d1 d2 : BivPoly) (h : bivAtZeroUnsat' d1 d2 = true)
    (x : Nat) (hneg : BivPoly.eval d2 (x : Int) 0 = -BivPoly.eval d1 (x : Int) 0) :
    BivPoly.eval d1 (x : Int) 0 ≠ 0 := by
  match d1, d2 with
  | p1 :: _, p2 :: _ =>
    simp only [bivAtZeroUnsat', Bool.or_eq_true] at h
    simp only [BivPoly.eval, Int.zero_mul, Int.add_zero] at hneg ⊢
    rcases h with (h1 | h2) | h3
    · have := Poly.eval_pos_of_isStrictlyPosNat p1 h1 x; omega
    · have := Poly.eval_pos_of_isStrictlyPosNat p2 h2 x; omega
    · have hodd := Poly.eval_odd_of_isAlwaysOdd p1 h3 (x : Int)
      intro hz; rw [hz] at hodd; exact hodd rfl
  | [], _ | _ :: _, [] => simp [bivAtZeroUnsat'] at h

private def bivAtXZeroUnsat' (d1 d2 : BivPoly) : Bool :=
  d1.atXZero.isStrictlyPosNat || d2.atXZero.isStrictlyPosNat || d1.atXZero.isAlwaysOdd

private theorem bivAtXZeroUnsat'_sound (d1 d2 : BivPoly) (h : bivAtXZeroUnsat' d1 d2 = true)
    (y : Nat) (hneg : BivPoly.eval d2 0 (y : Int) = -BivPoly.eval d1 0 (y : Int)) :
    BivPoly.eval d1 0 (y : Int) ≠ 0 := by
  simp only [bivAtXZeroUnsat', Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · have := Poly.eval_pos_of_isStrictlyPosNat d1.atXZero h1 y; rw [BivPoly.eval_atXZero] at this; omega
  · have := Poly.eval_pos_of_isStrictlyPosNat d2.atXZero h2 y; rw [BivPoly.eval_atXZero] at this; omega
  · have hodd := Poly.eval_odd_of_isAlwaysOdd d1.atXZero h3 (y : Int)
    rw [BivPoly.eval_atXZero] at hodd; intro hz; rw [hz] at hodd; exact hodd rfl

/-- Stronger bivariate unsat check: splits `y = 0, 1, ≥ 2` and `x = 0, 1, ≥ 2`. -/
def eqBivUnsat2 (a b : Term 1) : Bool :=
  let pa := a.toBivPoly
  let pb := b.toBivPoly
  let d1 := BivPoly.sub pa pb
  let d2 := BivPoly.sub pb pa
  bivDiffUnsat' d1 d2 ||
  (bivAtZeroUnsat' d1 d2 && bivDiffUnsat' d1.shiftY d2.shiftY) ||
  (bivAtZeroUnsat' d1 d2 && bivAtZeroUnsat' d1.shiftY d2.shiftY &&
    bivDiffUnsat' d1.shiftY.shiftY d2.shiftY.shiftY) ||
  (bivAtXZeroUnsat' d1 d2 && bivAtXZeroUnsat' d1.shiftX d2.shiftX &&
    bivDiffUnsat' d1.shiftX.shiftX d2.shiftX.shiftX)

theorem eqBivUnsat2_sound (a b : Term 1) (h : eqBivUnsat2 a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [eqBivUnsat2, Bool.or_eq_true, Bool.and_eq_true] at h
  intro heq
  have heval : BivPoly.eval a.toBivPoly (x : Int) (y : Int) = BivPoly.eval b.toBivPoly (x : Int) (y : Int) := by
    rw [Term.eval_toBivPoly, Term.eval_toBivPoly, heq]
  have hneg : ∀ (u v : Int), BivPoly.eval (BivPoly.sub b.toBivPoly a.toBivPoly) u v =
      -BivPoly.eval (BivPoly.sub a.toBivPoly b.toBivPoly) u v := by
    intro u v; simp only [BivPoly.eval_sub]; omega
  rcases h with ((h0 | ⟨hz0, hs1⟩) | ⟨⟨hz0, hz1⟩, hs2⟩) | ⟨⟨hx0, hx1⟩, hxs2⟩
  · have hne := bivDiffUnsat'_sound _ _ h0 x y (hneg _ _)
    simp only [BivPoly.eval_sub] at hne; omega
  · cases y with
    | zero =>
      simp only [Int.ofNat_zero] at heval
      have hne := bivAtZeroUnsat'_sound _ _ hz0 x (hneg _ _)
      simp only [BivPoly.eval_sub] at hne; omega
    | succ y' =>
      have hcy : (y' : Int) + 1 = ((y' + 1 : Nat) : Int) := by omega
      have hne := bivDiffUnsat'_sound _ _ hs1 x y' (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _)
      rw [BivPoly.eval_shiftY, hcy, BivPoly.eval_sub] at hne; omega
  · cases y with
    | zero =>
      simp only [Int.ofNat_zero] at heval
      have hne := bivAtZeroUnsat'_sound _ _ hz0 x (hneg _ _)
      simp only [BivPoly.eval_sub] at hne; omega
    | succ y' =>
      cases y' with
      | zero =>
        have hcy : (0 : Int) + 1 = ((0 + 1 : Nat) : Int) := rfl
        have hne := bivAtZeroUnsat'_sound _ _ hz1 x (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _)
        rw [BivPoly.eval_shiftY, hcy, BivPoly.eval_sub] at hne; omega
      | succ y'' =>
        have hcy : (y'' : Int) + 1 + 1 = ((y'' + 1 + 1 : Nat) : Int) := by omega
        have hne := bivDiffUnsat'_sound _ _ hs2 x y''
          (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY, BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _)
        rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY, hcy, BivPoly.eval_sub] at hne; omega
  · cases x with
    | zero =>
      simp only [Int.ofNat_zero] at heval
      have hne := bivAtXZeroUnsat'_sound _ _ hx0 y (hneg _ _)
      simp only [BivPoly.eval_sub] at hne; omega
    | succ x' =>
      cases x' with
      | zero =>
        have hcx : (0 : Int) + 1 = ((0 + 1 : Nat) : Int) := rfl
        have hne := bivAtXZeroUnsat'_sound _ _ hx1 y (by rw [BivPoly.eval_shiftX, BivPoly.eval_shiftX]; exact hneg _ _)
        rw [BivPoly.eval_shiftX, hcx, BivPoly.eval_sub] at hne; omega
      | succ x'' =>
        have hcx : (x'' : Int) + 1 + 1 = ((x'' + 1 + 1 : Nat) : Int) := by omega
        have hne := bivDiffUnsat'_sound _ _ hxs2 x'' y
          (by rw [BivPoly.eval_shiftX, BivPoly.eval_shiftX, BivPoly.eval_shiftX, BivPoly.eval_shiftX]; exact hneg _ _)
        rw [BivPoly.eval_shiftX, BivPoly.eval_shiftX, hcx, BivPoly.eval_sub] at hne; omega

def decideNotExExDom2 (k : Nat) : Formula 0 → Bool
  | .not (.ex (.ex (.eq a b))) =>
    eqBivUnsat2 (a.substX2 0) (b.substX2 0) ||
    (decide (1 ≤ k) && eqBivUnsat2 (a.substX2 1) (b.substX2 1)) ||
    (decide (2 ≤ k) && eqBivUnsat2 (a.substX2 2) (b.substX2 2)) ||
    (decide (3 ≤ k) && eqBivUnsat2 (a.substX2 3) (b.substX2 3))
  | _ => false

theorem decideNotExExDom2_sound (k : Nat) (φ : Formula 0) (h : decideNotExExDom2 k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [decideNotExExDom2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m ⟨_, huniq⟩
    have satAt : ∀ c : Nat, eqBivUnsat2 (a.substX2 c) (b.substX2 c) = true →
        Sat (.not (.ex (.ex (.eq a b)))) c := by
      intro c hc
      rintro ⟨y1, y2, hy⟩
      have hne := eqBivUnsat2_sound (a.substX2 c) (b.substX2 c) hc y1 y2
      rw [Term.eval_substX2, Term.eval_substX2] at hne
      exact hne hy
    rcases h with ((h0 | ⟨hk1, h1⟩) | ⟨hk2, h2⟩) | ⟨hk3, h3⟩
    · have := huniq 0 (satAt 0 h0); omega
    · have := huniq 1 (satAt 1 h1); omega
    · have := huniq 2 (satAt 2 h2); omega
    · have := huniq 3 (satAt 3 h3); omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    simp [decideNotExExDom2] at h

/-! ## 5. `decideExLinMult k`: linear-in-`y1` or linear-in-`x` multiple solutions for `∃y1. a = b` -/

/-- Swap `x` (`var 1`) and `y1` (`var 0`) in a `Term 1`. -/
def Term.swapXY : Term 1 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 1
  | .var ⟨1, _⟩ => .var 0
  | .succ t => .succ t.swapXY
  | .add a b => .add a.swapXY b.swapXY
  | .mul a b => .mul a.swapXY b.swapXY

theorem Term.eval_swapXY (t : Term 1) (x y : Nat) :
    t.swapXY.eval (extendEnv y (fun _ => x)) = t.eval (extendEnv x (fun _ => y)) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ s ih => simp [Term.swapXY, Term.eval, ih]
  | add a b iha ihb => simp [Term.swapXY, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.swapXY, Term.eval, iha, ihb]

/-- True if `d(y, x) = p0(y) - x` and `p0` takes two distinct non-negative values at `y = 2` and `y = 3` (or `y = 1, 2`). -/
private def bivLinXMultAux : BivPoly → Bool
  | p0 :: p1 :: rest =>
    (Poly.trim p1 == [-1]) && BivPoly.allZero rest &&
    (let v1 := Poly.eval p0 1; let v2 := Poly.eval p0 2; let v3 := Poly.eval p0 3
     (decide (0 ≤ v1) && decide (0 ≤ v2) && v1 != v2) ||
     (decide (0 ≤ v2) && decide (0 ≤ v3) && v2 != v3))
  | _ => false

private theorem bivLinXMultAux_sound (d : BivPoly) (h : bivLinXMultAux d = true) :
    ∃ x1 x2 y1 y2 : Nat, x1 ≠ x2 ∧
      BivPoly.eval d (y1 : Int) (x1 : Int) = 0 ∧ BivPoly.eval d (y2 : Int) (x2 : Int) = 0 := by
  match d with
  | p0 :: p1 :: rest =>
    simp only [bivLinXMultAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
    have mkSol : ∀ (yv : Nat), 0 ≤ Poly.eval p0 (yv : Int) →
        BivPoly.eval (p0 :: p1 :: rest) (yv : Int) ((Poly.eval p0 (yv : Int)).toNat : Int) = 0 := by
      intro yv hnn
      have hto := Int.toNat_of_nonneg hnn
      have hp1 : Poly.eval p1 (yv : Int) = -1 := by rw [← Poly.eval_trim, h.1.1]; simp [Poly.eval]
      have hrest := BivPoly.eval_allZero rest h.1.2 (yv : Int) ((Poly.eval p0 (yv : Int)).toNat : Int)
      simp only [BivPoly.eval, hp1, hrest]; rw [hto]; omega
    rcases h.2 with ⟨⟨h1, h2⟩, hne⟩ | ⟨⟨h2, h3⟩, hne⟩
    · refine ⟨(Poly.eval p0 1).toNat, (Poly.eval p0 2).toNat, 1, 2, ?_, mkSol 1 h1, mkSol 2 h2⟩
      intro heq
      have e1 := Int.toNat_of_nonneg h1
      have e2 := Int.toNat_of_nonneg h2
      omega
    · refine ⟨(Poly.eval p0 2).toNat, (Poly.eval p0 3).toNat, 2, 3, ?_, mkSol 2 h2, mkSol 3 h3⟩
      intro heq
      have e2 := Int.toNat_of_nonneg h2
      have e3 := Int.toNat_of_nonneg h3
      omega
  | [] | [_] => simp [bivLinXMultAux] at h

def decideExLinMult (k : Nat) : Formula 0 → Bool
  | .ex (.eq a b) =>
    bivLinY1SatAbove k a b ||
    bivLinXMultAux (BivPoly.sub a.swapXY.toBivPoly b.swapXY.toBivPoly) ||
    bivLinXMultAux (BivPoly.sub b.swapXY.toBivPoly a.swapXY.toBivPoly)
  | _ => false

theorem decideExLinMult_sound (k : Nat) (φ : Formula 0) (h : decideExLinMult k φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  match φ with
  | .ex (.eq a b) =>
    simp only [decideExLinMult, Bool.or_eq_true] at h
    intro m ⟨_, huniq⟩
    rcases h with (h1 | h2) | h3
    · have s1 := bivLinY1SatAbove_sound k a b h1 (k + 1) (by omega)
      have s2 := bivLinY1SatAbove_sound k a b h1 (k + 2) (by omega)
      have e1 := huniq (k + 1) s1
      have e2 := huniq (k + 2) s2
      omega
    · obtain ⟨x1, x2, y1, y2, hne, hz1, hz2⟩ := bivLinXMultAux_sound _ h2
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
          Term.eval_swapXY, Term.eval_swapXY] at hz1 hz2
      have e1 := huniq x1 ⟨y1, by simp only [Formula.eval]; omega⟩
      have e2 := huniq x2 ⟨y2, by simp only [Formula.eval]; omega⟩
      omega
    · obtain ⟨x1, x2, y1, y2, hne, hz1, hz2⟩ := bivLinXMultAux_sound _ h3
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
          Term.eval_swapXY, Term.eval_swapXY] at hz1 hz2
      have e1 := huniq x1 ⟨y1, by simp only [Formula.eval]; omega⟩
      have e2 := huniq x2 ⟨y2, by simp only [Formula.eval]; omega⟩
      omega
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) =>
    simp [decideExLinMult] at h

/-! ## 6. `decideExExTaut`: `∃y1. ∃y2. ...` always satisfiable (multiple solutions) -/

def decideExExTaut : Formula 0 → Bool
  | .ex (.not (.ex (.not (.ex c)))) => exAlwaysSat c
  | .ex body => exAlwaysSat body
  | _ => false

theorem decideExExTaut_sound (φ : Formula 0) (h : decideExExTaut φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  match φ with
  | .ex (.not (.ex (.not (.ex c)))) =>
    intro m ⟨_, huniq⟩
    have hsat : ∀ k, Sat (.ex (.not (.ex (.not (.ex c))))) k := fun k =>
      ⟨0, fun ⟨y2, hy2⟩ => hy2 (exAlwaysSat_sound c h (extendEnv y2 (extendEnv 0 (fun _ => k))))⟩
    have e0 := huniq 0 (hsat 0); have e1 := huniq 1 (hsat 1); omega
  | .ex (.eq a b) =>
    intro m ⟨_, huniq⟩
    have e0 := huniq 0 (exAlwaysSat_sound (.eq a b) h (fun _ => 0))
    have e1 := huniq 1 (exAlwaysSat_sound (.eq a b) h (fun _ => 1)); omega
  | .ex (.not (.eq a b)) =>
    intro m ⟨_, huniq⟩
    have e0 := huniq 0 (exAlwaysSat_sound (.not (.eq a b)) h (fun _ => 0))
    have e1 := huniq 1 (exAlwaysSat_sound (.not (.eq a b)) h (fun _ => 1)); omega
  | .ex (.not (.and a b)) =>
    intro m ⟨_, huniq⟩
    have e0 := huniq 0 (exAlwaysSat_sound (.not (.and a b)) h (fun _ => 0))
    have e1 := huniq 1 (exAlwaysSat_sound (.not (.and a b)) h (fun _ => 1)); omega
  | .ex (.ex inner) =>
    intro m ⟨_, huniq⟩
    have e0 := huniq 0 (exAlwaysSat_sound (.ex inner) h (fun _ => 0))
    have e1 := huniq 1 (exAlwaysSat_sound (.ex inner) h (fun _ => 1)); omega
  | .ex (.and _ _) | .ex (.not (.not _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .eq _ _ | .not _ | .and _ _ => simp [decideExExTaut, exAlwaysSat] at h

/-! ## 7. `decideExNotExDiv`: `∃y1. ¬(∃y2. y2 * u = v)` when `u ∣ v` syntactically -/

private def termDivBy {d : Nat} (u : Term d) : Term d → Option (Term d)
  | .zero => some .zero
  | .var i => if u == .var i then some (.succ .zero) else none
  | .succ s => if u == .succ s then some (.succ .zero) else none
  | .add a b =>
    if u == .add a b then some (.succ .zero)
    else match termDivBy u a, termDivBy u b with
    | some qa, some qb => some (.add qa qb)
    | _, _ => none
  | .mul a b =>
    if u == .mul a b then some (.succ .zero)
    else if a == u then some b
    else if b == u then some a
    else match termDivBy u a with
    | some qa => some (.mul qa b)
    | none =>
      match termDivBy u b with
      | some qb => some (.mul a qb)
      | none => none

private theorem termDivBy_sound {d : Nat} (u v q : Term d)
    (h : termDivBy u v = some q) (env : Fin (d + 1) → Nat) :
    v.eval env = q.eval env * u.eval env := by
  induction v generalizing q with
  | zero => simp [termDivBy] at h; subst h; simp [Term.eval]
  | var i =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · simp at h
  | succ s _ =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · simp at h
  | add a b iha ihb =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · cases ha : termDivBy u a with
      | none => simp [ha] at h
      | some qa =>
        cases hb : termDivBy u b with
        | none => simp [ha, hb] at h
        | some qb =>
          simp [ha, hb] at h; subst h
          simp only [Term.eval, iha qa ha, ihb qb hb, Nat.add_mul]
  | mul a b iha ihb =>
    simp only [termDivBy] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h; simp [Term.eval]
    · split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h
        simp [Term.eval, Nat.mul_comm]
      · split at h
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp at h; subst h
          simp [Term.eval]
        · cases ha : termDivBy u a with
          | some qa =>
            simp [ha] at h; subst h
            simp only [Term.eval, iha qa ha]
            rw [Nat.mul_assoc, Nat.mul_comm (u.eval env) (b.eval env), ← Nat.mul_assoc]
          | none =>
            cases hb : termDivBy u b with
            | none => simp [ha, hb] at h
            | some qb =>
              simp [ha, hb] at h; subst h
              simp only [Term.eval, ihb qb hb, Nat.mul_assoc]

private def exMulDivSatHalf {d : Nat} (lhs rhs : Term (d + 1)) : Bool :=
  let v0 : Term (d + 1) := .var ⟨0, Nat.zero_lt_succ _⟩
  match lhs with
  | .mul a b =>
    (a == v0 && termNoVar0' b && termNoVar0' rhs && (termDivBy b rhs).isSome) ||
    (b == v0 && termNoVar0' a && termNoVar0' rhs && (termDivBy a rhs).isSome)
  | _ => false

private theorem exMulDivSatHalf_sound {d : Nat} (lhs rhs : Term (d + 1))
    (h : exMulDivSatHalf lhs rhs = true) (env : Fin (d + 1) → Nat) :
    ∃ v : Nat, lhs.eval (extendEnv v env) = rhs.eval (extendEnv v env) := by
  cases lhs with
  | mul a b =>
    simp only [exMulDivSatHalf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, hb⟩, hr⟩, hdiv⟩ | ⟨⟨⟨rfl, ha⟩, hr⟩, hdiv⟩
    · cases hq : termDivBy b rhs with
      | none => simp [hq] at hdiv
      | some q =>
        let y := q.eval (extendEnv 0 env)
        have hmul := termDivBy_sound b rhs q hq (extendEnv 0 env)
        refine ⟨y, ?_⟩
        simp only [Term.eval, extendEnv, term_eval_indep_var0' b hb y 0 env,
          term_eval_indep_var0' rhs hr y 0 env]
        exact hmul.symm
    · cases hq : termDivBy a rhs with
      | none => simp [hq] at hdiv
      | some q =>
        let y := q.eval (extendEnv 0 env)
        have hmul := termDivBy_sound a rhs q hq (extendEnv 0 env)
        refine ⟨y, ?_⟩
        simp only [Term.eval, extendEnv, term_eval_indep_var0' a ha y 0 env,
          term_eval_indep_var0' rhs hr y 0 env]
        rw [Nat.mul_comm]; exact hmul.symm
  | zero | var _ | succ _ | add _ _ => simp [exMulDivSatHalf] at h

def decideExNotExDiv : Formula 0 → Bool
  | .ex (.not (.ex (.eq a b))) => exMulDivSatHalf a b || exMulDivSatHalf b a
  | .not (.ex (.eq a b)) => exMulDivSatHalf a b || exMulDivSatHalf b a
  | _ => false

theorem decideExNotExDiv_sound (φ : Formula 0) (h : decideExNotExDiv φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.not (.ex (.eq a b))) =>
    simp only [decideExNotExDiv, Bool.or_eq_true] at h
    intro m ⟨v1, hv1⟩
    rcases h with h1 | h2
    · exact hv1 (exMulDivSatHalf_sound a b h1 (extendEnv v1 (fun _ => m)))
    · obtain ⟨v2, hv2⟩ := exMulDivSatHalf_sound b a h2 (extendEnv v1 (fun _ => m))
      exact hv1 ⟨v2, hv2.symm⟩
  | .not (.ex (.eq a b)) =>
    simp only [decideExNotExDiv, Bool.or_eq_true] at h
    intro m hm
    rcases h with h1 | h2
    · exact hm (exMulDivSatHalf_sound a b h1 (fun _ => m))
    · obtain ⟨v1, hv1⟩ := exMulDivSatHalf_sound b a h2 (fun _ => m)
      exact hm ⟨v1, hv1.symm⟩
  | .eq _ _ | .and _ _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _))) =>
    simp [decideExNotExDiv] at h

/-! ## 8. `decideNotExAnd2`: `¬∃y1. (y1 = t ∧ (∃y2. C))` or `¬∃y1. (y1 = t ∧ ¬(∃y2. C))` -/

private def isY1Eq (a b : Term 1) : Bool :=
  (a == .var 0 && termNoVar0' b) || (b == .var 0 && termNoVar0' a)

private theorem isY1Eq_witness (a b : Term 1) (h : isY1Eq a b = true) (m : Nat) :
    ∃ y1 : Nat, a.eval (extendEnv y1 (fun _ => m)) = b.eval (extendEnv y1 (fun _ => m)) := by
  simp only [isY1Eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · refine ⟨b.eval (extendEnv 0 (fun _ => m)), ?_⟩
    simp only [Term.eval, extendEnv]; exact term_eval_indep_var0' b hb 0 _ _
  · refine ⟨a.eval (extendEnv 0 (fun _ => m)), ?_⟩
    simp only [Term.eval, extendEnv]; exact (term_eval_indep_var0' a ha 0 _ _).symm

def decideNotExAnd2 : Formula 0 → Bool
  | .not (.ex (.and (.eq a b) (.ex c))) => isY1Eq a b && exAlwaysSat c
  | .not (.ex (.and (.ex c) (.eq a b))) => isY1Eq a b && exAlwaysSat c
  | .not (.ex (.and _ (.not (.ex c)))) => exAlwaysSat c
  | .not (.ex (.and (.not (.ex c)) _)) => exAlwaysSat c
  | _ => false

theorem decideNotExAnd2_sound (φ : Formula 0) (h : decideNotExAnd2 φ = true) :
    ∀ m : Nat, ¬ UniqueSol φ m := by
  match φ with
  | .not (.ex (.and (.eq a b) (.ex c))) =>
    simp only [decideNotExAnd2, Bool.and_eq_true] at h
    intro m ⟨hm, _⟩
    obtain ⟨y1, hy1⟩ := isY1Eq_witness a b h.1 m
    exact hm ⟨y1, hy1, exAlwaysSat_sound c h.2 (extendEnv y1 (fun _ => m))⟩
  | .not (.ex (.and (.ex c) (.eq a b))) =>
    simp only [decideNotExAnd2, Bool.and_eq_true] at h
    intro m ⟨hm, _⟩
    obtain ⟨y1, hy1⟩ := isY1Eq_witness a b h.1 m
    exact hm ⟨y1, exAlwaysSat_sound c h.2 (extendEnv y1 (fun _ => m)), hy1⟩
  | .not (.ex (.and (.eq _ _) (.not (.ex c))))
  | .not (.ex (.and (.not _) (.not (.ex c))))
  | .not (.ex (.and (.and _ _) (.not (.ex c))))
  | .not (.ex (.and (.ex _) (.not (.ex c)))) =>
    intro m ⟨_, huniq⟩
    have e0 := huniq 0 (fun ⟨y1, _, hy1⟩ => hy1 (exAlwaysSat_sound c h (extendEnv y1 (fun _ => 0))))
    have e1 := huniq 1 (fun ⟨y1, _, hy1⟩ => hy1 (exAlwaysSat_sound c h (extendEnv y1 (fun _ => 1))))
    omega
  | .not (.ex (.and (.not (.ex c)) (.eq _ _)))
  | .not (.ex (.and (.not (.ex c)) (.not (.eq _ _))))
  | .not (.ex (.and (.not (.ex c)) (.not (.not _))))
  | .not (.ex (.and (.not (.ex c)) (.not (.and _ _))))
  | .not (.ex (.and (.not (.ex c)) (.and _ _)))
  | .not (.ex (.and (.not (.ex c)) (.ex _))) =>
    intro m ⟨_, huniq⟩
    have e0 := huniq 0 (fun ⟨y1, hy1, _⟩ => hy1 (exAlwaysSat_sound c h (extendEnv y1 (fun _ => 0))))
    have e1 := huniq 1 (fun ⟨y1, hy1, _⟩ => hy1 (exAlwaysSat_sound c h (extendEnv y1 (fun _ => 1))))
    omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.ex _))
  | .not (.ex (.and (.eq _ _) (.eq _ _)))
  | .not (.ex (.and (.eq _ _) (.not (.eq _ _))))
  | .not (.ex (.and (.eq _ _) (.not (.not _))))
  | .not (.ex (.and (.eq _ _) (.not (.and _ _))))
  | .not (.ex (.and (.eq _ _) (.and _ _)))
  | .not (.ex (.and (.not (.eq _ _)) (.eq _ _)))
  | .not (.ex (.and (.not (.eq _ _)) (.not (.eq _ _))))
  | .not (.ex (.and (.not (.eq _ _)) (.not (.not _))))
  | .not (.ex (.and (.not (.eq _ _)) (.not (.and _ _))))
  | .not (.ex (.and (.not (.eq _ _)) (.and _ _)))
  | .not (.ex (.and (.not (.eq _ _)) (.ex _)))
  | .not (.ex (.and (.not (.not _)) (.eq _ _)))
  | .not (.ex (.and (.not (.not _)) (.not (.eq _ _))))
  | .not (.ex (.and (.not (.not _)) (.not (.not _))))
  | .not (.ex (.and (.not (.not _)) (.not (.and _ _))))
  | .not (.ex (.and (.not (.not _)) (.and _ _)))
  | .not (.ex (.and (.not (.not _)) (.ex _)))
  | .not (.ex (.and (.not (.and _ _)) (.eq _ _)))
  | .not (.ex (.and (.not (.and _ _)) (.not (.eq _ _))))
  | .not (.ex (.and (.not (.and _ _)) (.not (.not _))))
  | .not (.ex (.and (.not (.and _ _)) (.not (.and _ _))))
  | .not (.ex (.and (.not (.and _ _)) (.and _ _)))
  | .not (.ex (.and (.not (.and _ _)) (.ex _)))
  | .not (.ex (.and (.and _ _) (.eq _ _)))
  | .not (.ex (.and (.and _ _) (.not (.eq _ _))))
  | .not (.ex (.and (.and _ _) (.not (.not _))))
  | .not (.ex (.and (.and _ _) (.not (.and _ _))))
  | .not (.ex (.and (.and _ _) (.and _ _)))
  | .not (.ex (.and (.and _ _) (.ex _)))
  | .not (.ex (.and (.ex _) (.not (.eq _ _))))
  | .not (.ex (.and (.ex _) (.not (.not _))))
  | .not (.ex (.and (.ex _) (.not (.and _ _))))
  | .not (.ex (.and (.ex _) (.and _ _)))
  | .not (.ex (.and (.ex _) (.ex _))) =>
    simp [decideNotExAnd2] at h

/-! ## 9. `Poly.unsatNat` + 2D Grid Unsat for `¬∃∃` + `decideForallExDom2` + `decideBivMod` -/

private def polyUnsatNat (p : Poly) : Bool :=
  p.isStrictlyPosNat || (Poly.neg p).isStrictlyPosNat || p.isAlwaysOdd ||
  (Poly.eval p 0 != 0 && Poly.eval p 1 != 0 && Poly.eval p 2 != 0 &&
    ((p.shiftBy 3).isStrictlyPosNat || ((Poly.neg p).shiftBy 3).isStrictlyPosNat))

private theorem polyUnsatNat_sound (p : Poly) (h : polyUnsatNat p = true) (n : Nat) :
    Poly.eval p (n : Int) ≠ 0 := by
  simp only [polyUnsatNat, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ((h1 | h2) | h3) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  · have := Poly.eval_pos_of_isStrictlyPosNat p h1 n; omega
  · have := Poly.eval_pos_of_isStrictlyPosNat (Poly.neg p) h2 n; rw [Poly.eval_neg] at this; omega
  · have := Poly.eval_odd_of_isAlwaysOdd p h3 (n : Int); intro hz; rw [hz] at this; exact this rfl
  · match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | n' + 3 =>
      have hcn : (n' : Int) + 3 = ((n' + 3 : Nat) : Int) := by omega
      rcases h3 with hp | hn
      · have := Poly.eval_pos_of_isStrictlyPosNat _ hp n'
        rw [Poly.eval_shiftBy, hcn] at this; omega
      · have := Poly.eval_pos_of_isStrictlyPosNat _ hn n'
        rw [Poly.eval_shiftBy, hcn, Poly.eval_neg] at this; omega

private def bivGridUnsat (d1 d2 : BivPoly) : Bool :=
  let row0 (bp : BivPoly) : Poly := match bp with | p :: _ => p | [] => []
  polyUnsatNat (row0 d1) && polyUnsatNat (row0 d1.shiftY) &&
  polyUnsatNat d1.atXZero && polyUnsatNat d1.shiftX.atXZero &&
  bivDiffUnsat' d1.shiftX.shiftX.shiftY.shiftY d2.shiftX.shiftX.shiftY.shiftY

private theorem bivGridUnsat_sound (d1 d2 : BivPoly) (h : bivGridUnsat d1 d2 = true)
    (x y : Nat) (hneg : ∀ u v : Int, BivPoly.eval d2 u v = -BivPoly.eval d1 u v) :
    BivPoly.eval d1 (x : Int) (y : Int) ≠ 0 := by
  simp only [bivGridUnsat, Bool.and_eq_true] at h
  have hrow0 : ∀ (bp : BivPoly) (u : Int),
      BivPoly.eval bp u 0 = Poly.eval (match bp with | p :: _ => p | [] => []) u := by
    intro bp u; cases bp <;> simp [BivPoly.eval, Poly.eval]
  cases y with
  | zero =>
    rw [Int.ofNat_zero, hrow0]; exact polyUnsatNat_sound _ h.1.1.1.1 x
  | succ y' =>
    cases y' with
    | zero =>
      have h1 : ((0 + 1 : Nat) : Int) = (0 : Int) + 1 := rfl
      rw [h1, ← BivPoly.eval_shiftY, hrow0]; exact polyUnsatNat_sound _ h.1.1.1.2 x
    | succ y'' =>
      cases x with
      | zero =>
        rw [Int.ofNat_zero, ← BivPoly.eval_atXZero]; exact polyUnsatNat_sound _ h.1.1.2 (y'' + 2)
      | succ x' =>
        cases x' with
        | zero =>
          have h1 : ((0 + 1 : Nat) : Int) = (0 : Int) + 1 := rfl
          rw [h1, ← BivPoly.eval_shiftX, ← BivPoly.eval_atXZero]
          exact polyUnsatNat_sound _ h.1.2 (y'' + 2)
        | succ x'' =>
          have hcx : (x'' : Int) + 1 + 1 = ((x'' + 1 + 1 : Nat) : Int) := by omega
          have hcy : (y'' : Int) + 1 + 1 = ((y'' + 1 + 1 : Nat) : Int) := by omega
          have hne := bivDiffUnsat'_sound _ _ h.2 x'' y'' (by
            simp only [BivPoly.eval_shiftY, BivPoly.eval_shiftX]; exact hneg _ _)
          simp only [BivPoly.eval_shiftY, BivPoly.eval_shiftX, hcx, hcy] at hne
          exact hne

def decideNotExExGrid (k : Nat) : Formula 0 → Bool
  | .not (.ex (.ex (.eq a b))) =>
    let check (c : Nat) : Bool :=
      let pa := (a.substX2 c).toBivPoly
      let pb := (b.substX2 c).toBivPoly
      bivGridUnsat (BivPoly.sub pa pb) (BivPoly.sub pb pa)
    check 0 || (decide (1 ≤ k) && check 1) || (decide (2 ≤ k) && check 2) ||
    (decide (3 ≤ k) && check 3) || (decide (5 ≤ k) && check 5)
  | _ => false

theorem decideNotExExGrid_sound (k : Nat) (φ : Formula 0) (h : decideNotExExGrid k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    simp only [decideNotExExGrid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m ⟨_, huniq⟩
    have satAt : ∀ c : Nat,
        bivGridUnsat (BivPoly.sub (a.substX2 c).toBivPoly (b.substX2 c).toBivPoly)
                     (BivPoly.sub (b.substX2 c).toBivPoly (a.substX2 c).toBivPoly) = true →
        Sat (.not (.ex (.ex (.eq a b)))) c := by
      intro c hc
      rintro ⟨y1, y2, hy⟩
      have hne := bivGridUnsat_sound _ _ hc y1 y2 (fun u v => by simp [BivPoly.eval_sub]; omega)
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
          Term.eval_substX2, Term.eval_substX2] at hne
      simp only [Formula.eval] at hy; omega
    rcases h with (((h0 | ⟨hk1, h1⟩) | ⟨hk2, h2⟩) | ⟨hk3, h3⟩) | ⟨hk5, h5⟩
    · have := huniq 0 (satAt 0 h0); omega
    · have := huniq 1 (satAt 1 h1); omega
    · have := huniq 2 (satAt 2 h2); omega
    · have := huniq 3 (satAt 3 h3); omega
    · have := huniq 5 (satAt 5 h5); omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    simp [decideNotExExGrid] at h

/-- `bivLinY1SatAll a b`: true if `∃y2, a(y1, y2) = b(y1, y2)` for ALL `y1 : Nat`. -/
private def bivLinY1SatAllAux : BivPoly → Bool
  | p0 :: p1 :: rest => (Poly.trim p1 == [-1]) && BivPoly.allZero rest && p0.allNonNegNat
  | _ => false

private theorem bivLinY1SatAllAux_sound (d : BivPoly) (h : bivLinY1SatAllAux d = true) (y1 : Nat) :
    ∃ y2 : Nat, BivPoly.eval d (y1 : Int) (y2 : Int) = 0 := by
  match d with
  | p0 :: p1 :: rest =>
    simp only [bivLinY1SatAllAux, Bool.and_eq_true, beq_iff_eq] at h
    have hnn := Poly.eval_nonneg_of_allNonNegNat p0 h.2 y1
    let y2 := (Poly.eval p0 (y1 : Int)).toNat
    have hy2 : (y2 : Int) = Poly.eval p0 (y1 : Int) := Int.toNat_of_nonneg hnn
    refine ⟨y2, ?_⟩
    have hp1 : Poly.eval p1 (y1 : Int) = -1 := by rw [← Poly.eval_trim, h.1.1]; simp [Poly.eval]
    have hrest := BivPoly.eval_allZero rest h.1.2 (y1 : Int) (y2 : Int)
    simp only [BivPoly.eval, hp1, hrest]; rw [hy2]; omega
  | [] | [_] => simp [bivLinY1SatAllAux] at h

def decideForallExDom2 (k : Nat) : Formula 0 → Bool
  | .not (.ex (.not (.ex (.eq a b)))) =>
    let check (c : Nat) : Bool :=
      let pa := (a.substX2 c).toBivPoly
      let pb := (b.substX2 c).toBivPoly
      bivLinY1SatAllAux (BivPoly.sub pa pb) || bivLinY1SatAllAux (BivPoly.sub pb pa)
    check 0 || (decide (1 ≤ k) && check 1) || (decide (2 ≤ k) && check 2)
  | _ => false

theorem decideForallExDom2_sound (k : Nat) (φ : Formula 0) (h : decideForallExDom2 k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    simp only [decideForallExDom2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m ⟨_, huniq⟩
    have satAt : ∀ c : Nat,
        (bivLinY1SatAllAux (BivPoly.sub (a.substX2 c).toBivPoly (b.substX2 c).toBivPoly) = true ∨
         bivLinY1SatAllAux (BivPoly.sub (b.substX2 c).toBivPoly (a.substX2 c).toBivPoly) = true) →
        Sat (.not (.ex (.not (.ex (.eq a b))))) c := by
      intro c hc
      rintro ⟨y1, hy1⟩
      rcases hc with h1 | h2
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAllAux_sound _ h1 y1
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
            Term.eval_substX2, Term.eval_substX2] at hy2
        exact hy1 ⟨y2, by simp only [Formula.eval]; omega⟩
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAllAux_sound _ h2 y1
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
            Term.eval_substX2, Term.eval_substX2] at hy2
        exact hy1 ⟨y2, by simp only [Formula.eval]; omega⟩
    rcases h with (h0 | ⟨hk1, h1⟩) | ⟨hk2, h2⟩
    · have := huniq 0 (satAt 0 h0); omega
    · have := huniq 1 (satAt 1 h1); omega
    · have := huniq 2 (satAt 2 h2); omega
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    simp [decideForallExDom2] at h

/-- Modular arithmetic unsat check for `∃y1. a = b` modulo 3 or 4. -/
private theorem Poly.eval_mod_eq (p : Poly) (m : Int) (x : Int) :
    Poly.eval p x % m = Poly.eval p (x % m) % m := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly.eval]
    rw [Int.add_emod, Int.mul_emod, ih, ← Int.mul_emod, ← Int.add_emod]
    simp [Int.add_emod, Int.mul_emod]

private theorem BivPoly.eval_mod_eq (bp : BivPoly) (m : Int) (x y : Int) :
    BivPoly.eval bp x y % m = BivPoly.eval bp (x % m) (y % m) % m := by
  induction bp with
  | nil => rfl
  | cons p ps ih =>
    simp only [BivPoly.eval]
    rw [Int.add_emod, Poly.eval_mod_eq, Int.mul_emod, ih, ← Int.mul_emod, ← Int.add_emod]
    simp [Int.add_emod, Int.mul_emod]

private def bivMod3Unsat (bp : BivPoly) : Bool :=
  (List.range 3).all fun rx =>
    (List.range 3).all fun ry =>
      BivPoly.eval bp (rx : Int) (ry : Int) % 3 != 0

private def bivMod4Unsat (bp : BivPoly) : Bool :=
  (List.range 4).all fun rx =>
    (List.range 4).all fun ry =>
      BivPoly.eval bp (rx : Int) (ry : Int) % 4 != 0

private theorem bivMod3Unsat_sound (bp : BivPoly) (h : bivMod3Unsat bp = true) (x y : Nat) :
    BivPoly.eval bp (x : Int) (y : Int) ≠ 0 := by
  simp only [bivMod3Unsat, List.all_eq_true, List.mem_range, bne_iff_ne] at h
  have hmod := BivPoly.eval_mod_eq bp 3 (x : Int) (y : Int)
  have hx : ((x : Int) % 3) = ((x % 3 : Nat) : Int) := by omega
  have hy : ((y : Int) % 3) = ((y % 3 : Nat) : Int) := by omega
  have hne := h (x % 3) (Nat.mod_lt x (by omega)) (y % 3) (Nat.mod_lt y (by omega))
  rw [hx, hy] at hmod
  intro hz; rw [hz] at hmod; exact hne hmod.symm

private theorem bivMod4Unsat_sound (bp : BivPoly) (h : bivMod4Unsat bp = true) (x y : Nat) :
    BivPoly.eval bp (x : Int) (y : Int) ≠ 0 := by
  simp only [bivMod4Unsat, List.all_eq_true, List.mem_range, bne_iff_ne] at h
  have hmod := BivPoly.eval_mod_eq bp 4 (x : Int) (y : Int)
  have hx : ((x : Int) % 4) = ((x % 4 : Nat) : Int) := by omega
  have hy : ((y : Int) % 4) = ((y % 4 : Nat) : Int) := by omega
  have hne := h (x % 4) (Nat.mod_lt x (by omega)) (y % 4) (Nat.mod_lt y (by omega))
  rw [hx, hy] at hmod
  intro hz; rw [hz] at hmod; exact hne hmod.symm

def decideBivMod : Formula 0 → Bool
  | .ex (.eq a b) =>
    let d := BivPoly.sub a.toBivPoly b.toBivPoly
    bivMod3Unsat d || bivMod4Unsat d
  | _ => false

theorem decideBivMod_sound (φ : Formula 0) (h : decideBivMod φ = true) :
    ∀ m : Nat, ¬ Sat φ m := by
  match φ with
  | .ex (.eq a b) =>
    simp only [decideBivMod, Bool.or_eq_true] at h
    intro m ⟨y, hy⟩
    simp only [Formula.eval] at hy
    rcases h with h3 | h4
    · have hne := bivMod3Unsat_sound _ h3 m y
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, hy] at hne; omega
    · have hne := bivMod4Unsat_sound _ h4 m y
      rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly, hy] at hne; omega
  | .eq _ _ | .not _ | .and _ _ | .ex (.not _) | .ex (.and _ _) | .ex (.ex _) =>
    simp [decideBivMod] at h

/-! ## 10. Parametric `y1`/`y2` substitution (`substY1Term`) for `¬∃∃` and `¬∃¬∃` -/

private def paramTerms : List (Term 1) :=
  [ .var 1,
    .succ (.var 1),
    .succ (.succ (.var 1)),
    .succ (.succ (.succ (.var 1))),
    .mul (.var 1) (.var 1),
    .succ (.mul (.var 1) (.var 1)),
    .succ (.mul (.var 1) (.succ (.var 1))) ]

private theorem paramTerms_indep (r : Term 1) (hr : r ∈ paramTerms) (m u : Nat) :
    r.eval (extendEnv u (fun _ => m)) = r.eval (extendEnv 0 (fun _ => m)) := by
  simp only [paramTerms, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def decideNotExExLin2 (k : Nat) : Formula 0 → Bool
  | .not (.ex (.ex (.eq a b))) =>
    paramTerms.any fun r =>
      bivLinY1SatAbove k (a.substY1Term r) (b.substY1Term r) ||
      bivLinY1SatAbove k (a.substY2 r) (b.substY2 r)
  | .not (.ex (.not (.ex (.eq a b)))) =>
    paramTerms.any fun r =>
      eqBivUnsatAbove k (a.substY1Term r) (b.substY1Term r)
  | _ => false

theorem decideNotExExLin2_sound (k : Nat) (φ : Formula 0) (h : decideNotExExLin2 k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hsat, _⟩
  by_cases hle : m ≤ k
  · exact hle
  · exfalso
    have hgt : k < m := by omega
    match φ with
    | .not (.ex (.ex (.eq a b))) =>
      simp only [decideNotExExLin2, List.any_eq_true, Bool.or_eq_true] at h
      obtain ⟨r, hrmem, hr⟩ := h
      rcases hr with h1 | h2
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAbove_sound k _ _ h1 m hgt
        rw [Term.eval_substY1Term r a m y2 (paramTerms_indep r hrmem m),
            Term.eval_substY1Term r b m y2 (paramTerms_indep r hrmem m)] at hy2
        exact hsat ⟨r.eval (extendEnv 0 (fun _ => m)), y2, hy2⟩
      · obtain ⟨y1, hy1⟩ := bivLinY1SatAbove_sound k _ _ h2 m hgt
        rw [Term.eval_substY2, Term.eval_substY2] at hy1
        exact hsat ⟨y1, r.eval (extendEnv y1 (fun _ => m)), hy1⟩
    | .not (.ex (.not (.ex (.eq a b)))) =>
      simp only [decideNotExExLin2, List.any_eq_true] at h
      obtain ⟨r, hrmem, hr⟩ := h
      apply hsat
      refine ⟨r.eval (extendEnv 0 (fun _ => m)), ?_⟩
      rintro ⟨y2, hy2⟩
      have hne := eqBivUnsatAbove_sound k _ _ hr m y2 hgt
      rw [Term.eval_substY1Term r a m y2 (paramTerms_indep r hrmem m),
          Term.eval_substY1Term r b m y2 (paramTerms_indep r hrmem m)] at hne
      exact hne hy2
    | .eq _ _ | .and _ _ | .ex _
    | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
    | .not (.ex (.eq _ _)) | .not (.ex (.and _ _))
    | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
    | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
    | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
    | .not (.ex (.not (.ex (.ex _)))) =>
      simp [decideNotExExLin2] at h

/-! ## 11. `decideExForallEqBound k`: `∃y1. ¬(∃y2. ¬(a = b))` via `y2 ∈ {0, 1}` + `y1 = 0 / y1 ≥ 1` split -/

private def bivPairUnsat (d1 d2 : BivPoly) : Bool :=
  bivDiffUnsat' d1 d2

def decideExForallEqBound (k : Nat) : Formula 0 → Bool
  | .ex (.not (.ex (.not (.eq a b)))) =>
    let c : Int := ((k + 1 : Nat) : Int)
    let a0 := (a.substY2 .zero).toBivPoly.shiftXBy c
    let b0 := (b.substY2 .zero).toBivPoly.shiftXBy c
    let d0 := BivPoly.sub a0 b0; let nd0 := BivPoly.sub b0 a0
    let a1 := (a.substY2 (.succ .zero)).toBivPoly.shiftXBy c
    let b1 := (b.substY2 (.succ .zero)).toBivPoly.shiftXBy c
    let d1 := BivPoly.sub a1 b1; let nd1 := BivPoly.sub b1 a1
    let dd := BivPoly.sub d1 d0; let ndd := BivPoly.sub d0 d1
    bivDiffUnsat' d0 nd0 || bivDiffUnsat' d1 nd1 || bivDiffUnsat' dd ndd ||
    ((bivAtZeroUnsat' d0 nd0 || bivAtZeroUnsat' d1 nd1) &&
     (bivDiffUnsat' d0.shiftY nd0.shiftY || bivDiffUnsat' d1.shiftY nd1.shiftY ||
      bivDiffUnsat' dd.shiftY ndd.shiftY))
  | _ => false

theorem decideExForallEqBound_sound (k : Nat) (φ : Formula 0) (h : decideExForallEqBound k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  intro m ⟨hsat, _⟩
  by_cases hle : m ≤ k
  · exact hle
  · exfalso
    have hgt : k < m := by omega
    let x' : Nat := m - (k + 1)
    have hmx : (x' : Int) + ((k + 1 : Nat) : Int) = (m : Int) := by omega
    match φ with
    | .ex (.not (.ex (.not (.eq a b)))) =>
      simp only [decideExForallEqBound, Bool.or_eq_true, Bool.and_eq_true] at h
      obtain ⟨y1, hy1⟩ := hsat
      have h0 : a.eval (extendEnv 0 (extendEnv y1 (fun _ => m))) =
                b.eval (extendEnv 0 (extendEnv y1 (fun _ => m))) := by
        match Classical.em (a.eval (extendEnv 0 (extendEnv y1 (fun _ => m))) =
                            b.eval (extendEnv 0 (extendEnv y1 (fun _ => m)))) with
        | Or.inl heq => exact heq
        | Or.inr hne => exact absurd ⟨0, hne⟩ hy1
      have h1 : a.eval (extendEnv 1 (extendEnv y1 (fun _ => m))) =
                b.eval (extendEnv 1 (extendEnv y1 (fun _ => m))) := by
        match Classical.em (a.eval (extendEnv 1 (extendEnv y1 (fun _ => m))) =
                            b.eval (extendEnv 1 (extendEnv y1 (fun _ => m)))) with
        | Or.inl heq => exact heq
        | Or.inr hne => exact absurd ⟨1, hne⟩ hy1
      let c : Int := ((k + 1 : Nat) : Int)
      let a0 := (a.substY2 .zero).toBivPoly.shiftXBy c
      let b0 := (b.substY2 .zero).toBivPoly.shiftXBy c
      let a1 := (a.substY2 (.succ .zero)).toBivPoly.shiftXBy c
      let b1 := (b.substY2 (.succ .zero)).toBivPoly.shiftXBy c
      have he0 : BivPoly.eval (BivPoly.sub a0 b0) (x' : Int) (y1 : Int) = 0 := by
        simp only [a0, b0, BivPoly.eval_sub, BivPoly.eval_shiftXBy, c, hmx,
          Term.eval_toBivPoly, Term.eval_substY2, Term.eval, h0]; omega
      have he1 : BivPoly.eval (BivPoly.sub a1 b1) (x' : Int) (y1 : Int) = 0 := by
        simp only [a1, b1, BivPoly.eval_sub, BivPoly.eval_shiftXBy, c, hmx,
          Term.eval_toBivPoly, Term.eval_substY2, Term.eval, Nat.zero_add, h1]; omega
      dsimp only [a0, b0, a1, b1, c] at he0 he1
      have hneg : ∀ (p q : BivPoly) (u v : Int),
          BivPoly.eval (BivPoly.sub q p) u v = -BivPoly.eval (BivPoly.sub p q) u v := by
        intro p q u v; simp only [BivPoly.eval_sub]; omega
      rcases h with ((hA | hB) | hC) | ⟨hZ, hS⟩
      · exact bivDiffUnsat'_sound _ _ hA x' y1 (hneg a0 b0 _ _) he0
      · exact bivDiffUnsat'_sound _ _ hB x' y1 (hneg a1 b1 _ _) he1
      · have hne := bivDiffUnsat'_sound _ _ hC x' y1 (hneg _ _ _ _)
        rw [BivPoly.eval_sub, he0, he1] at hne; omega
      · cases y1 with
        | zero =>
          simp only [Int.ofNat_zero] at he0 he1
          rcases hZ with hz0 | hz1
          · exact bivAtZeroUnsat'_sound _ _ hz0 x' (hneg a0 b0 _ _) he0
          · exact bivAtZeroUnsat'_sound _ _ hz1 x' (hneg a1 b1 _ _) he1
        | succ y1' =>
          have hcy : (y1' : Int) + 1 = ((y1' + 1 : Nat) : Int) := by omega
          rcases hS with (hs0 | hs1) | hsd
          · have hne := bivDiffUnsat'_sound _ _ hs0 x' y1'
              (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg a0 b0 _ _)
            rw [BivPoly.eval_shiftY, hcy] at hne; exact hne he0
          · have hne := bivDiffUnsat'_sound _ _ hs1 x' y1'
              (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg a1 b1 _ _)
            rw [BivPoly.eval_shiftY, hcy] at hne; exact hne he1
          · have hne := bivDiffUnsat'_sound _ _ hsd x' y1'
              (by rw [BivPoly.eval_shiftY, BivPoly.eval_shiftY]; exact hneg _ _ _ _)
            rw [BivPoly.eval_shiftY, hcy, BivPoly.eval_sub, he0, he1] at hne; omega
    | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
    | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
    | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
    | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
    | .ex (.not (.ex (.not (.ex _)))) =>
      simp [decideExForallEqBound] at h

/-! ## 12. `decideExNotExExDom k`: `∃y1. ¬(∃y2. ∃y3. a = b)` dominated at small `(x, y1)` -/

/-- Specialize `x` (`var 3`) to `cx` and `y1` (`var 2`) to `cy1` in `Term 3`,
    producing a `Term 1` in `(y3, y2)`. -/
def Term.substXY1 (cx cy1 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => .var 1
  | .var ⟨2, _⟩ => Term.numeralAt 1 cy1
  | .var ⟨3, _⟩ => Term.numeralAt 1 cx
  | .succ t => .succ (t.substXY1 cx cy1)
  | .add a b => .add (a.substXY1 cx cy1) (b.substXY1 cx cy1)
  | .mul a b => .mul (a.substXY1 cx cy1) (b.substXY1 cx cy1)

theorem Term.eval_substXY1 (cx cy1 : Nat) (t : Term 3) (y2 y3 : Nat) :
    (t.substXY1 cx cy1).eval (extendEnv y3 (fun _ => y2)) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv cy1 (fun _ => cx)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => simp [Term.substXY1, Term.eval_numeralAt, Term.eval, extendEnv]
    | 3, _ => simp [Term.substXY1, Term.eval_numeralAt, Term.eval, extendEnv]
  | succ s ih => simp [Term.substXY1, Term.eval, ih]
  | add a b iha ihb => simp [Term.substXY1, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.substXY1, Term.eval, iha, ihb]

private def smallPairs : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]

def decideExNotExExDom (k : Nat) : Formula 0 → Bool
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    smallPairs.any fun (cx, cy1) =>
      decide (cx ≤ k) && eqBivUnsat2 (a.substXY1 cx cy1) (b.substXY1 cx cy1)
  | _ => false

theorem decideExNotExExDom_sound (k : Nat) (φ : Formula 0) (h : decideExNotExExDom k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  match φ with
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    simp only [decideExNotExExDom, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨cx, cy1⟩, _, hle, hunsat⟩ := h
    intro m ⟨_, huniq⟩
    have hsat : Sat (.ex (.not (.ex (.ex (.eq a b))))) cx := by
      refine ⟨cy1, ?_⟩
      rintro ⟨y2, y3, hy⟩
      have hne := eqBivUnsat2_sound (a.substXY1 cx cy1) (b.substXY1 cx cy1) hunsat y2 y3
      rw [Term.eval_substXY1, Term.eval_substXY1] at hne
      exact hne hy
    have := huniq cx hsat; omega
  | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _))))
  | .ex (.not (.ex (.ex (.ex _)))) =>
    simp [decideExNotExExDom] at h

/-! ## Combined `decideBound12` & `isRayoFOA_of_prunedExact12` -/

def decideBound12 (k : Nat) (φ : Formula 0) : Bool :=
  decideBound k φ ||
  decideGt2 φ ||
  decideExExTaut φ ||
  decideNotExAnd2 φ ||
  decideExNotEx2 φ ||
  decideExNotExDiv φ ||
  decideExForallEqBound k φ ||
  decideExNotExExDom k φ ||
  decideForallExBound k φ ||
  decideForallExDom2 k φ ||
  decideNotExExDom2 k φ ||
  decideNotExExGrid k φ ||
  decideNotExExLin2 k φ ||
  decideExLinMult k φ ||
  decideBivMod φ

theorem decideBound12_sound (k : Nat) (φ : Formula 0) (h : decideBound12 k φ = true) :
    ∀ m : Nat, UniqueSol φ m → m ≤ k := by
  simp only [decideBound12, Bool.or_eq_true] at h
  rcases h with (((((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15
  · exact decideBound_sound k φ h1
  · intro m hm; exact absurd hm.1 (decideGt2_sound φ h2 m)
  · intro m hm; exact absurd hm (decideExExTaut_sound φ h3 m)
  · intro m hm; exact absurd hm (decideNotExAnd2_sound φ h4 m)
  · intro m hm; exact absurd hm.1 (decideExNotEx2_sound φ h5 m)
  · intro m hm; exact absurd hm.1 (decideExNotExDiv_sound φ h6 m)
  · exact decideExForallEqBound_sound k φ h7
  · exact decideExNotExExDom_sound k φ h8
  · exact decideForallExBound_sound k φ h9
  · exact decideForallExDom2_sound k φ h10
  · exact decideNotExExDom2_sound k φ h11
  · exact decideNotExExGrid_sound k φ h12
  · exact decideNotExExLin2_sound k φ h13
  · intro m hm; exact absurd hm (decideExLinMult_sound k φ h14 m)
  · intro m hm; exact absurd hm.1 (decideBivMod_sound φ h15 m)

def holdoutsOf12 (k : Nat) (cover : List (Formula 0)) : List (Formula 0) :=
  cover.filter (fun φ => !decideBound12 k φ)

theorem isRayoFOA_of_prunedExact12 (n k : Nat) (champ : Formula 0)
    (h_size : champ.size = n)
    (h_uniq : UniqueSol champ k)
    (h_smaller : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m : Nat, UniqueSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsOf12 k (enumPrunedExact n), ∀ m : Nat, UniqueSol φ m → m ≤ k) :
    IsRayoFOA n k := by
  refine ⟨⟨champ, h_size, h_uniq⟩, ?_⟩
  intro φ hφ m hm
  rcases enumPrunedExact_step n φ hφ m hm with ⟨s', hs', ψ, hsz, hψ⟩ | ⟨ψ, hψ_mem, hψ_uniq⟩
  · exact h_smaller s' hs' ψ hsz m hψ
  · cases hdec : decideBound12 k ψ with
    | true => exact decideBound12_sound k ψ hdec m hψ_uniq
    | false =>
      exact h_holdouts ψ (by simp [holdoutsOf12, hψ_mem, hdec]) m hψ_uniq

end RayoFOA
