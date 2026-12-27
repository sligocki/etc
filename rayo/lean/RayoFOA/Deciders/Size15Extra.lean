import RayoFOA.Deciders.Size14Extra
import RayoFOA.Proofs.Size14.Chunk5Helpers

/-!
# Size 15 Extra Deciders

Lean 4 kernel-verified ports of the 5 newest pure-Rust deciders from `src/decider.rs`:
1. `qrFactorDecider`: Quadratic-residue factor obstructions (`A²+1`, `A²+2`, `A²+3`, `A²+A+1`).
2. `monotoneSandwichDecider`: Separated `F(v) = G(u)` monotone sandwich (cubic/quartic/quadratic).
3. `exForallExLinearDecider`: `∃y1 ∀y2 ∃y3. C3*y3 + C2*y2 + C0 = 0` exact linear solver.
4. `fourQuantOvershootModDecider`: 4-quantifier modular obstruction.
5. `exSubstXConjDecider`: `∃y1. (x = t(y1) ∧ φ(x, y1))` exact substitution.

All deciders are 100% kernel-proven (0 `sorry`).
-/

namespace RayoFOA

/-! ## 1. Quadratic-Residue Factor Obstruction Decider -/

private inductive QRSumType where
  | sqAdd1
  | sqAdd2
  | sqAdd3
  | sqAddSelfAdd1
  deriving DecidableEq

private def QRSumType.modulus : QRSumType → Nat
  | .sqAdd1 => 4
  | .sqAdd2 => 8
  | .sqAdd3 => 6
  | .sqAddSelfAdd1 => 3

private def QRSumType.isAllowedMod : QRSumType → Nat → Bool
  | .sqAdd1, r => r % 4 != 3
  | .sqAdd2, r => r % 8 != 5 && r % 8 != 7
  | .sqAdd3, r => r % 6 != 5
  | .sqAddSelfAdd1, r => r % 3 != 2

/-- Detect `A² + 1`, `A² + 2`, `A² + 3`, or `A² + A + 1` syntactically. -/
private def detectQRSumType {d : Nat} : Term d → Option (QRSumType × Term d)
  | .succ (.mul a b) =>
    if a == b then some (.sqAdd1, a)
    else match a, b with
      | .succ a', b' => if a' == b' then some (.sqAddSelfAdd1, b') else none
      | a', .succ b' => if a' == b' then some (.sqAddSelfAdd1, a') else none
      | _, _ => none
  | .succ (.succ (.mul a b)) =>
    if a == b then some (.sqAdd2, a) else none
  | .succ (.succ (.succ (.mul a b))) =>
    if a == b then some (.sqAdd3, a) else none
  | .succ (.add (.mul a b) c) =>
    if a == b && a == c then some (.sqAddSelfAdd1, a) else none
  | .succ (.add c (.mul a b)) =>
    if a == b && a == c then some (.sqAddSelfAdd1, a) else none
  | .add (.mul a b) (.succ .zero) =>
    if a == b then some (.sqAdd1, a) else none
  | .add (.succ .zero) (.mul a b) =>
    if a == b then some (.sqAdd1, a) else none
  | _ => none

private theorem detectQRSumType_eval {d : Nat} (t a : Term d) (qr : QRSumType)
    (h : detectQRSumType t = some (qr, a)) (env : Fin (d + 1) → Nat) :
    match qr with
    | .sqAdd1 => t.eval env = a.eval env * a.eval env + 1
    | .sqAdd2 => t.eval env = a.eval env * a.eval env + 2
    | .sqAdd3 => t.eval env = a.eval env * a.eval env + 3
    | .sqAddSelfAdd1 => t.eval env = a.eval env * a.eval env + a.eval env + 1 := by
  match t with
  | .succ (.mul x y) =>
    simp only [detectQRSumType] at h
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [beq_iff_eq] at hxy; subst hxy
      simp [Term.eval]
    · cases x with
      | succ x' =>
        simp only [] at h
        split at h
        · rename_i hxy
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [beq_iff_eq] at hxy; subst hxy
          simp only [Term.eval] <;> ring
        · cases h
      | zero | var _ | add _ _ | mul _ _ =>
        cases y with
        | succ y' =>
          simp only [] at h
          split at h
          · rename_i hxy
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [beq_iff_eq] at hxy; subst hxy
            simp only [Term.eval] <;> ring
          · cases h
        | zero | var _ | add _ _ | mul _ _ => cases h
  | .succ (.succ (.mul x y)) =>
    simp only [detectQRSumType] at h
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [beq_iff_eq] at hxy; subst hxy
      simp [Term.eval]
    · cases h
  | .succ (.succ (.succ (.mul x y))) =>
    simp only [detectQRSumType] at h
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [beq_iff_eq] at hxy; subst hxy
      simp [Term.eval]
    · cases h
  | .succ (.add (.mul x y) z) =>
    simp only [detectQRSumType] at h
    split at h
    · rename_i hxyz
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hxyz
      rcases hxyz with ⟨rfl, rfl⟩
      simp [Term.eval]
    · cases h
  | .succ (.add z (.mul x y)) =>
    cases z with
    | mul _ _ =>
      simp only [detectQRSumType] at h
      split at h
      · rename_i hxyz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hxyz
        rcases hxyz with ⟨rfl, rfl⟩
        simp [Term.eval]
      · cases h
    | zero | var _ | succ _ | add _ _ =>
      simp only [detectQRSumType] at h
      split at h
      · rename_i hxyz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hxyz
        rcases hxyz with ⟨rfl, rfl⟩
        simp only [Term.eval] <;> ring
      · cases h
  | .add (.mul x y) (.succ .zero) =>
    simp only [detectQRSumType] at h
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [beq_iff_eq] at hxy; subst hxy
      simp [Term.eval]
    · cases h
  | .add (.succ .zero) (.mul x y) =>
    simp only [detectQRSumType] at h
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [beq_iff_eq] at hxy; subst hxy
      simp only [Term.eval] <;> ring
    · cases h
  | .zero | .var _ | .succ .zero | .succ (.var _)
  | .succ (.succ .zero) | .succ (.succ (.var _)) | .succ (.succ (.add _ _))
  | .succ (.succ (.succ .zero)) | .succ (.succ (.succ (.var _)))
  | .succ (.succ (.succ (.succ _))) | .succ (.succ (.succ (.add _ _)))
  | .succ (.add .zero .zero) | .succ (.add .zero (.var _)) | .succ (.add .zero (.succ _)) | .succ (.add .zero (.add _ _))
  | .succ (.add (.var _) .zero) | .succ (.add (.var _) (.var _)) | .succ (.add (.var _) (.succ _)) | .succ (.add (.var _) (.add _ _))
  | .succ (.add (.succ _) .zero) | .succ (.add (.succ _) (.var _)) | .succ (.add (.succ _) (.succ _)) | .succ (.add (.succ _) (.add _ _))
  | .succ (.add (.add _ _) .zero) | .succ (.add (.add _ _) (.var _)) | .succ (.add (.add _ _) (.succ _)) | .succ (.add (.add _ _) (.add _ _))
  | .add .zero _ | .add (.var _) _ | .add (.add _ _) _
  | .add (.succ .zero) .zero | .add (.succ .zero) (.var _) | .add (.succ .zero) (.succ _) | .add (.succ .zero) (.add _ _)
  | .add (.succ (.var _)) _ | .add (.succ (.succ _)) _ | .add (.succ (.add _ _)) _ | .add (.succ (.mul _ _)) _
  | .add (.mul _ _) .zero | .add (.mul _ _) (.var _) | .add (.mul _ _) (.succ (.var _))
  | .add (.mul _ _) (.succ (.succ _)) | .add (.mul _ _) (.succ (.add _ _)) | .add (.mul _ _) (.succ (.mul _ _))
  | .add (.mul _ _) (.add _ _) | .add (.mul _ _) (.mul _ _)
  | .mul _ _ => cases h

/-- Collect multiplicative factors of `t`. Every returned factor divides `t.eval env`. -/
private def collectQRFactors {d : Nat} : Term d → List (Term d)
  | .mul a b => collectQRFactors a ++ collectQRFactors b
  | t => [t]

private theorem collectQRFactors_dvd {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    ∀ f ∈ collectQRFactors t, f.eval env ∣ t.eval env := by
  induction t with
  | mul a b iha ihb =>
    intro f hf
    simp only [collectQRFactors, List.mem_append] at hf
    rcases hf with ha | hb
    · exact dvd_mul_of_dvd_left (iha f ha) _
    · exact dvd_mul_of_dvd_right (ihb f hb) _
  | zero | var _ | succ _ | add _ _ =>
    intro f hf
    simp only [collectQRFactors, List.mem_singleton] at hf
    subst hf; exact dvd_refl _

private theorem qr_factor_allowed (qr : QRSumType) (a n : Nat)
    (hdvd : n ∣ match qr with
      | .sqAdd1 => a * a + 1
      | .sqAdd2 => a * a + 2
      | .sqAdd3 => a * a + 3
      | .sqAddSelfAdd1 => a * a + a + 1) :
    qr.isAllowedMod (n % qr.modulus) = true := by
  cases qr with
  | sqAdd1 =>
    simp only [QRSumType.isAllowedMod, QRSumType.modulus, Nat.mod_mod, bne_iff_ne, ne_eq]
    intro h3
    have hz : (n : ℤ) ∣ (a : ℤ) * (a : ℤ) + 1 := by exact_mod_cast hdvd
    exact no_sq_add_1_dvd_mod4 (a : ℤ) n h3 hz
  | sqAdd2 =>
    simp only [QRSumType.isAllowedMod, QRSumType.modulus, Nat.mod_mod, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor <;> intro hm
    · have hz : (n : ℤ) ∣ (a : ℤ) * (a : ℤ) + 2 := by exact_mod_cast hdvd
      exact no_sq_add_2_dvd_mod8 (a : ℤ) n (Or.inl hm) hz
    · have hz : (n : ℤ) ∣ (a : ℤ) * (a : ℤ) + 2 := by exact_mod_cast hdvd
      exact no_sq_add_2_dvd_mod8 (a : ℤ) n (Or.inr hm) hz
  | sqAdd3 =>
    simp only [QRSumType.isAllowedMod, QRSumType.modulus, Nat.mod_mod, bne_iff_ne, ne_eq]
    intro h5
    have hz : (n : ℤ) ∣ (a : ℤ) * (a : ℤ) + 3 := by exact_mod_cast hdvd
    exact no_sq_add_3_dvd_mod3 (a : ℤ) n (by omega) (by omega) hz
  | sqAddSelfAdd1 =>
    simp only [QRSumType.isAllowedMod, QRSumType.modulus, Nat.mod_mod, bne_iff_ne, ne_eq]
    intro h2
    have hodd_sum : (a * a + a + 1) % 2 = 1 := by
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hpar : (a * a + a) % 2 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod]
        rcases ha2 with h | h <;> rw [h]
      omega
    have hodd_n : n % 2 = 1 := by
      rcases hdvd with ⟨k, hk⟩
      have hnk : (n * k) % 2 = 1 := by rw [← hk]; exact hodd_sum
      rw [Nat.mul_mod] at hnk
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hn2 with hn | hn <;> rcases hk2 with hk' | hk' <;> rw [hn, hk'] at hnk <;> simp at hnk ⊢
      exact hn
    have hdvd4 : n ∣ (2 * a + 1) * (2 * a + 1) + 3 := by
      have h4 : (2 * a + 1) * (2 * a + 1) + 3 = 4 * (a * a + a + 1) := by ring
      rw [h4]
      exact dvd_mul_of_dvd_right hdvd 4
    have hz : (n : ℤ) ∣ (2 * (a : ℤ) + 1) * (2 * (a : ℤ) + 1) + 3 := by exact_mod_cast hdvd4
    exact no_sq_add_3_dvd_mod3 (2 * (a : ℤ) + 1) n hodd_n h2 hz

private def evalTermMod {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) : Term d → Nat
  | .zero => 0
  | .var i => env i % m
  | .succ t => (evalTermMod m env t + 1) % m
  | .add a b => (evalTermMod m env a + evalTermMod m env b) % m
  | .mul a b => (evalTermMod m env a * evalTermMod m env b) % m

private theorem evalTermMod_eq {d : Nat} (m : Nat) (env : Fin (d + 1) → Nat) (t : Term d) :
    evalTermMod m env t = t.eval env % m := by
  induction t with
  | zero => simp [evalTermMod, Term.eval]
  | var i => rfl
  | succ t ih => simp [evalTermMod, Term.eval, ih, Nat.add_mod]
  | add a b iha ihb => simp [evalTermMod, Term.eval, iha, ihb, Nat.add_mod]
  | mul a b iha ihb => simp [evalTermMod, Term.eval, iha, ihb, Nat.mul_mod]

private theorem evalTermMod_congr {d : Nat} (m : Nat) (e1 e2 : Fin (d + 1) → Nat)
    (heq : ∀ i, e1 i % m = e2 i % m) (t : Term d) :
    evalTermMod m e1 t = evalTermMod m e2 t := by
  induction t with
  | zero => rfl
  | var i => exact heq i
  | succ t ih => simp [evalTermMod, ih]
  | add a b iha ihb => simp [evalTermMod, iha, ihb]
  | mul a b iha ihb => simp [evalTermMod, iha, ihb]

private def checkQROne0 (sumSide prodSide : Term 0) : Bool :=
  match detectQRSumType sumSide with
  | none => false
  | some (qr, _) =>
    let m := qr.modulus
    let factors := collectQRFactors prodSide
    (List.range m).all fun x =>
      let env : Fin 1 → Nat := fun _ => x
      evalTermMod m env sumSide != evalTermMod m env prodSide ||
      factors.any fun f => !qr.isAllowedMod (evalTermMod m env f)

private def checkQROne1 (sumSide prodSide : Term 1) : Bool :=
  match detectQRSumType sumSide with
  | none => false
  | some (qr, _) =>
    let m := qr.modulus
    let factors := collectQRFactors prodSide
    (List.range m).all fun x =>
      (List.range m).all fun y1 =>
        let env := extendEnv y1 (fun _ => x)
        evalTermMod m env sumSide != evalTermMod m env prodSide ||
        factors.any fun f => !qr.isAllowedMod (evalTermMod m env f)

private def checkQROne2 (sumSide prodSide : Term 2) : Bool :=
  match detectQRSumType sumSide with
  | none => false
  | some (qr, _) =>
    let m := qr.modulus
    let factors := collectQRFactors prodSide
    (List.range m).all fun x =>
      (List.range m).all fun y1 =>
        (List.range m).all fun y2 =>
          let env := extendEnv y2 (extendEnv y1 (fun _ => x))
          evalTermMod m env sumSide != evalTermMod m env prodSide ||
          factors.any fun f => !qr.isAllowedMod (evalTermMod m env f)

private theorem qr_contra_at_env {d : Nat} (sumSide prodSide a : Term d) (qr : QRSumType)
    (hdet : detectQRSumType sumSide = some (qr, a))
    (env envM : Fin (d + 1) → Nat) (hmod : ∀ i, env i % qr.modulus = envM i % qr.modulus)
    (heq : sumSide.eval env = prodSide.eval env)
    (hchk : (evalTermMod qr.modulus envM sumSide != evalTermMod qr.modulus envM prodSide ||
      (collectQRFactors prodSide).any fun f => !qr.isAllowedMod (evalTermMod qr.modulus envM f)) = true) :
    False := by
  have hm_eq : evalTermMod qr.modulus envM sumSide = evalTermMod qr.modulus envM prodSide := by
    rw [← evalTermMod_congr qr.modulus env envM hmod sumSide,
        ← evalTermMod_congr qr.modulus env envM hmod prodSide,
        evalTermMod_eq, evalTermMod_eq, heq]
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with hne | ⟨f, hf, hnot⟩
  · exact hne hm_eq
  · have hfdvd : f.eval env ∣ prodSide.eval env := collectQRFactors_dvd prodSide env f hf
    rw [← heq] at hfdvd
    have hsum := detectQRSumType_eval sumSide a qr hdet env
    have hall : qr.isAllowedMod (f.eval env % qr.modulus) = true := by
      cases qr <;> exact qr_factor_allowed _ (a.eval env) (f.eval env) (by rwa [← hsum])
    have hfeq : evalTermMod qr.modulus envM f = f.eval env % qr.modulus := by
      rw [← evalTermMod_congr qr.modulus env envM hmod f, evalTermMod_eq]
    rw [hfeq] at hnot
    rw [hall] at hnot
    exact Bool.noConfusion hnot

private theorem checkQROne0_sound (sumSide prodSide : Term 0) (h : checkQROne0 sumSide prodSide = true)
    (x : Nat) (heq : sumSide.eval (fun _ => x) = prodSide.eval (fun _ => x)) : False := by
  unfold checkQROne0 at h
  cases hdet : detectQRSumType sumSide with
  | none => rw [hdet] at h; cases h
  | some p =>
    rcases p with ⟨qr, a⟩
    rw [hdet] at h
    simp only [List.all_eq_true, List.mem_range] at h
    have hm : 0 < qr.modulus := by cases qr <;> decide
    have hchk := h (x % qr.modulus) (Nat.mod_lt x hm)
    exact qr_contra_at_env sumSide prodSide a qr hdet (fun _ => x) (fun _ => x % qr.modulus)
      (fun _ => by simp) heq hchk

private theorem checkQROne1_sound (sumSide prodSide : Term 1) (h : checkQROne1 sumSide prodSide = true)
    (x y1 : Nat) (heq : sumSide.eval (extendEnv y1 (fun _ => x)) = prodSide.eval (extendEnv y1 (fun _ => x))) : False := by
  unfold checkQROne1 at h
  cases hdet : detectQRSumType sumSide with
  | none => rw [hdet] at h; cases h
  | some p =>
    rcases p with ⟨qr, a⟩
    rw [hdet] at h
    simp only [List.all_eq_true, List.mem_range] at h
    have hm : 0 < qr.modulus := by cases qr <;> decide
    have hchk := h (x % qr.modulus) (Nat.mod_lt x hm) (y1 % qr.modulus) (Nat.mod_lt y1 hm)
    exact qr_contra_at_env sumSide prodSide a qr hdet
      (extendEnv y1 (fun _ => x))
      (extendEnv (y1 % qr.modulus) (fun _ => x % qr.modulus))
      (fun ⟨i, hi⟩ => by match i with | 0 => simp [extendEnv] | 1 => simp [extendEnv])
      heq hchk

private theorem checkQROne2_sound (sumSide prodSide : Term 2) (h : checkQROne2 sumSide prodSide = true)
    (x y1 y2 : Nat)
    (heq : sumSide.eval (extendEnv y2 (extendEnv y1 (fun _ => x))) =
           prodSide.eval (extendEnv y2 (extendEnv y1 (fun _ => x)))) : False := by
  unfold checkQROne2 at h
  cases hdet : detectQRSumType sumSide with
  | none => rw [hdet] at h; cases h
  | some p =>
    rcases p with ⟨qr, a⟩
    rw [hdet] at h
    simp only [List.all_eq_true, List.mem_range] at h
    have hm : 0 < qr.modulus := by cases qr <;> decide
    have hchk := h (x % qr.modulus) (Nat.mod_lt x hm) (y1 % qr.modulus) (Nat.mod_lt y1 hm)
      (y2 % qr.modulus) (Nat.mod_lt y2 hm)
    exact qr_contra_at_env sumSide prodSide a qr hdet
      (extendEnv y2 (extendEnv y1 (fun _ => x)))
      (extendEnv (y2 % qr.modulus) (extendEnv (y1 % qr.modulus) (fun _ => x % qr.modulus)))
      (fun ⟨i, hi⟩ => by
        match i with
        | 0 => simp [extendEnv]
        | 1 => simp [extendEnv]
        | 2 => simp [extendEnv])
      heq hchk

private def verdictQRFactor : Formula 0 → Verdict
  | .eq a b => if checkQROne0 a b || checkQROne0 b a then .unsat else .unknown
  | .not (.eq a b) => if checkQROne0 a b || checkQROne0 b a then .constSat else .unknown
  | .ex (.eq a b) => if checkQROne1 a b || checkQROne1 b a then .unsat else .unknown
  | .not (.ex (.eq a b)) => if checkQROne1 a b || checkQROne1 b a then .constSat else .unknown
  | .ex (.ex (.eq a b)) => if checkQROne2 a b || checkQROne2 b a then .unsat else .unknown
  | .not (.ex (.ex (.eq a b))) => if checkQROne2 a b || checkQROne2 b a then .constSat else .unknown
  | _ => .unknown

private theorem verdictQRFactor_sound (φ : Formula 0) : (verdictQRFactor φ).Holds φ := by
  match φ with
  | .eq a b =>
    simp only [verdictQRFactor]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x heq
      rcases h with hl | hr
      · exact checkQROne0_sound a b hl x heq
      · exact checkQROne0_sound b a hr x heq.symm
    · trivial
  | .not (.eq a b) =>
    simp only [verdictQRFactor]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x; constructor <;> intro _ heq
      · rcases h with hl | hr
        · exact checkQROne0_sound a b hl 0 heq
        · exact checkQROne0_sound b a hr 0 heq.symm
      · rcases h with hl | hr
        · exact checkQROne0_sound a b hl x heq
        · exact checkQROne0_sound b a hr x heq.symm
    · trivial
  | .ex (.eq a b) =>
    simp only [verdictQRFactor]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x ⟨y1, heq⟩
      rcases h with hl | hr
      · exact checkQROne1_sound a b hl x y1 heq
      · exact checkQROne1_sound b a hr x y1 heq.symm
    · trivial
  | .not (.ex (.eq a b)) =>
    simp only [verdictQRFactor]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x; constructor <;> intro _ ⟨y1, heq⟩
      · rcases h with hl | hr
        · exact checkQROne1_sound a b hl 0 y1 heq
        · exact checkQROne1_sound b a hr 0 y1 heq.symm
      · rcases h with hl | hr
        · exact checkQROne1_sound a b hl x y1 heq
        · exact checkQROne1_sound b a hr x y1 heq.symm
    · trivial
  | .ex (.ex (.eq a b)) =>
    simp only [verdictQRFactor]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, heq⟩
      rcases h with hl | hr
      · exact checkQROne2_sound a b hl x y1 y2 heq
      · exact checkQROne2_sound b a hr x y1 y2 heq.symm
    · trivial
  | .not (.ex (.ex (.eq a b))) =>
    simp only [verdictQRFactor]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x; constructor <;> intro _ ⟨y1, y2, heq⟩
      · rcases h with hl | hr
        · exact checkQROne2_sound a b hl 0 y1 y2 heq
        · exact checkQROne2_sound b a hr 0 y1 y2 heq.symm
      · rcases h with hl | hr
        · exact checkQROne2_sound a b hl x y1 y2 heq
        · exact checkQROne2_sound b a hr x y1 y2 heq.symm
    · trivial
  | .and _ _ | .not (.not _) | .not (.and _ _)
  | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.not _)) | .ex (.ex (.and _ _)) | .ex (.ex (.ex _))
  | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def qrFactorDecider : Decider :=
  ⟨verdictQRFactor, verdictQRFactor_sound⟩

/-! ## 2. Monotone Sandwich Decider (`F(v) = G(u)` separated polynomial sandwich) -/

/-- Univariate degree-4 polynomial over `ℤ`: `c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4`. -/
private structure Poly4Z where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

private def Poly4Z.zero : Poly4Z := ⟨0, 0, 0, 0, 0⟩
private def Poly4Z.const (c : Int) : Poly4Z := ⟨c, 0, 0, 0, 0⟩

private def Poly4Z.eval (p : Poly4Z) (t : Int) : Int :=
  p.c0 + t * (p.c1 + t * (p.c2 + t * (p.c3 + t * p.c4)))

private def Poly4Z.add (p q : Poly4Z) : Poly4Z :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3, p.c4 + q.c4⟩

private def Poly4Z.sub (p q : Poly4Z) : Poly4Z :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3, p.c4 - q.c4⟩

private def Poly4Z.neg (p : Poly4Z) : Poly4Z :=
  ⟨-p.c0, -p.c1, -p.c2, -p.c3, -p.c4⟩

private def Poly4Z.mul? (p q : Poly4Z) : Option Poly4Z :=
  let c0 := p.c0 * q.c0
  let c1 := p.c0 * q.c1 + p.c1 * q.c0
  let c2 := p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0
  let c3 := p.c0 * q.c3 + p.c1 * q.c2 + p.c2 * q.c1 + p.c3 * q.c0
  let c4 := p.c0 * q.c4 + p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1 + p.c4 * q.c0
  let c5 := p.c1 * q.c4 + p.c2 * q.c3 + p.c3 * q.c2 + p.c4 * q.c1
  let c6 := p.c2 * q.c4 + p.c3 * q.c3 + p.c4 * q.c2
  let c7 := p.c3 * q.c4 + p.c4 * q.c3
  let c8 := p.c4 * q.c4
  if c5 == 0 && c6 == 0 && c7 == 0 && c8 == 0 then
    some ⟨c0, c1, c2, c3, c4⟩
  else none

private theorem Poly4Z.eval_add (p q : Poly4Z) (t : Int) :
    (p.add q).eval t = p.eval t + q.eval t := by
  simp [Poly4Z.add, Poly4Z.eval]; ring

private theorem Poly4Z.eval_sub (p q : Poly4Z) (t : Int) :
    (p.sub q).eval t = p.eval t - q.eval t := by
  simp [Poly4Z.sub, Poly4Z.eval]; ring

private theorem Poly4Z.eval_neg (p : Poly4Z) (t : Int) :
    p.neg.eval t = -p.eval t := by
  simp [Poly4Z.neg, Poly4Z.eval]; ring

private theorem Poly4Z.eval_mul? (p q r : Poly4Z) (h : p.mul? q = some r) (t : Int) :
    r.eval t = p.eval t * q.eval t := by
  unfold Poly4Z.mul? at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩
    simp only [Poly4Z.eval]
    linear_combination -t ^ 5 * h5 - t ^ 6 * h6 - t ^ 7 * h7 - t ^ 8 * h8
  · cases h

/-- Compose `p(a * t + b)`. -/
private def Poly4Z.compLin (p : Poly4Z) (a b : Int) : Poly4Z :=
  let a2 := a * a; let a3 := a2 * a; let a4 := a3 * a
  let b2 := b * b; let b3 := b2 * b; let b4 := b3 * b
  let c0 := p.c0 + p.c1 * b + p.c2 * b2 + p.c3 * b3 + p.c4 * b4
  let c1 := p.c1 * a + 2 * p.c2 * a * b + 3 * p.c3 * a * b2 + 4 * p.c4 * a * b3
  let c2 := p.c2 * a2 + 3 * p.c3 * a2 * b + 6 * p.c4 * a2 * b2
  let c3 := p.c3 * a3 + 4 * p.c4 * a3 * b
  let c4 := p.c4 * a4
  ⟨c0, c1, c2, c3, c4⟩

private theorem Poly4Z.eval_compLin (p : Poly4Z) (a b t : Int) :
    (p.compLin a b).eval t = p.eval (a * t + b) := by
  simp [Poly4Z.compLin, Poly4Z.eval]; ring

/-- Sound check that `p(t) ≥ 0` for all `t : Nat`. -/
private def Poly4Z.nonnegNat (p : Poly4Z) : Bool :=
  if p.c1 < 0 && p.c2 ≥ -p.c1 then
    p.c0 ≥ 0 && p.c2 + p.c1 ≥ 0 && p.c3 ≥ 0 && p.c4 ≥ 0
  else
    p.c0 ≥ 0 && p.c1 ≥ 0 && p.c2 ≥ 0 && p.c3 ≥ 0 && p.c4 ≥ 0

private theorem Poly4Z.nonnegNat_sound (p : Poly4Z) (h : p.nonnegNat = true) (t : Nat) :
    0 ≤ p.eval (t : Int) := by
  unfold Poly4Z.nonnegNat at h
  have ht : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have ht2 : (t : Int) ≤ (t : Int) * (t : Int) := by
    cases t with
    | zero => simp
    | succ k => nlinarith
  split at h
  · rename_i hab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h hab
    rcases h with ⟨⟨⟨h0, h2⟩, h3⟩, h4⟩
    have hval : p.eval (t : Int) = p.c0 + (-p.c1) * ((t : Int) * (t : Int) - (t : Int)) +
        (p.c2 + p.c1) * ((t : Int) * (t : Int)) +
        p.c3 * ((t : Int) * (t : Int) * (t : Int)) +
        p.c4 * ((t : Int) * (t : Int) * (t : Int) * (t : Int)) := by
      simp [Poly4Z.eval]; ring
    rw [hval]
    have hsq : 0 ≤ (t : Int) * (t : Int) := by nlinarith
    have hcu : 0 ≤ (t : Int) * (t : Int) * (t : Int) := by nlinarith
    have hqu : 0 ≤ (t : Int) * (t : Int) * (t : Int) * (t : Int) := by nlinarith
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    have hval : p.eval (t : Int) = p.c0 + p.c1 * (t : Int) +
        p.c2 * ((t : Int) * (t : Int)) +
        p.c3 * ((t : Int) * (t : Int) * (t : Int)) +
        p.c4 * ((t : Int) * (t : Int) * (t : Int) * (t : Int)) := by
      simp [Poly4Z.eval]; ring
    rw [hval]
    have hsq : 0 ≤ (t : Int) * (t : Int) := by nlinarith
    have hcu : 0 ≤ (t : Int) * (t : Int) * (t : Int) := by nlinarith
    have hqu : 0 ≤ (t : Int) * (t : Int) * (t : Int) * (t : Int) := by nlinarith
    nlinarith

/-- Sound check that `p(u) > 0` for all `u : Nat` with `u ≥ u0`, by checking `(p(t + u0) - 1) ≥ 0`. -/
private def Poly4Z.strictPosFrom (p : Poly4Z) (u0 : Nat) : Bool :=
  let ps := p.compLin 1 (u0 : Int)
  (ps.sub (Poly4Z.const 1)).nonnegNat

private theorem Poly4Z.strictPosFrom_sound (p : Poly4Z) (u0 : Nat)
    (h : p.strictPosFrom u0 = true) (u : Nat) (hu : u0 ≤ u) :
    0 < p.eval (u : Int) := by
  unfold Poly4Z.strictPosFrom at h
  have hnn := Poly4Z.nonnegNat_sound _ h (u - u0)
  rw [Poly4Z.eval_sub, Poly4Z.eval_compLin] at hnn
  have heq : (1 : Int) * ((u - u0 : Nat) : Int) + (u0 : Int) = (u : Int) := by omega
  rw [heq] at hnn
  have hc1 : (Poly4Z.const 1).eval ((u - u0 : Nat) : Int) = 1 := by simp [Poly4Z.const, Poly4Z.eval]
  rw [hc1] at hnn
  omega

/-- Strictly increasing on `ℕ`: `c0 = 0`, all `c1..c4 ≥ 0`, and at least one `c_j > 0`. -/
private def Poly4Z.isStrictlyIncNat (p : Poly4Z) : Bool :=
  p.c0 == 0 && p.c1 ≥ 0 && p.c2 ≥ 0 && p.c3 ≥ 0 && p.c4 ≥ 0 &&
  (p.c1 > 0 || p.c2 > 0 || p.c3 > 0 || p.c4 > 0)

private theorem Poly4Z.isStrictlyIncNat_lt (p : Poly4Z) (h : p.isStrictlyIncNat = true)
    {v1 v2 : Nat} (hlt : v1 < v2) :
    p.eval (v1 : Int) < p.eval (v2 : Int) := by
  unfold Poly4Z.isStrictlyIncNat at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hpos⟩
  have hltZ : (v1 : Int) < (v2 : Int) := by exact_mod_cast hlt
  have hv1 : (0 : Int) ≤ (v1 : Int) := Int.natCast_nonneg v1
  have hv2 : (0 : Int) < (v2 : Int) := by omega
  have h2lt : (v1 : Int) * (v1 : Int) < (v2 : Int) * (v2 : Int) := by nlinarith
  have h3lt : (v1 : Int) * (v1 : Int) * (v1 : Int) < (v2 : Int) * (v2 : Int) * (v2 : Int) := by nlinarith
  have h4lt : (v1 : Int) * (v1 : Int) * (v1 : Int) * (v1 : Int) <
              (v2 : Int) * (v2 : Int) * (v2 : Int) * (v2 : Int) := by nlinarith
  have he1 : p.eval (v1 : Int) = p.c1 * (v1 : Int) + p.c2 * ((v1 : Int) * (v1 : Int)) +
      p.c3 * ((v1 : Int) * (v1 : Int) * (v1 : Int)) +
      p.c4 * ((v1 : Int) * (v1 : Int) * (v1 : Int) * (v1 : Int)) := by
    simp [Poly4Z.eval, h0]; ring
  have he2 : p.eval (v2 : Int) = p.c1 * (v2 : Int) + p.c2 * ((v2 : Int) * (v2 : Int)) +
      p.c3 * ((v2 : Int) * (v2 : Int) * (v2 : Int)) +
      p.c4 * ((v2 : Int) * (v2 : Int) * (v2 : Int) * (v2 : Int)) := by
    simp [Poly4Z.eval, h0]; ring
  rw [he1, he2]
  rcases hpos with ((hc1 | hc2) | hc3) | hc4 <;> nlinarith

private theorem Poly4Z.isStrictlyIncNat_ge (p : Poly4Z) (h : p.isStrictlyIncNat = true) (v : Nat) :
    (v : Int) ≤ p.eval (v : Int) := by
  induction v with
  | zero =>
    unfold Poly4Z.isStrictlyIncNat at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly4Z.eval, h.1.1.1.1.1]
  | succ k ih =>
    have hlt := p.isStrictlyIncNat_lt h (Nat.lt_succ_self k)
    rw [Nat.succ_eq_add_one] at hlt
    omega

/-- Convert a `Term 1` into separated `(fu, fv)` where `t(u, v) = fu(u) + fv(v)` (with `fv.c0 = 0`).
    `swap = false` means `u = x (var 1), v = y1 (var 0)`; `swap = true` swaps them. -/
private def termToSep (swap : Bool) : Term 1 → Option (Poly4Z × Poly4Z)
  | .zero => some (Poly4Z.zero, Poly4Z.zero)
  | .var ⟨0, _⟩ =>
    if swap then some (⟨0, 1, 0, 0, 0⟩, Poly4Z.zero)
    else some (Poly4Z.zero, ⟨0, 1, 0, 0, 0⟩)
  | .var ⟨1, _⟩ =>
    if swap then some (Poly4Z.zero, ⟨0, 1, 0, 0, 0⟩)
    else some (⟨0, 1, 0, 0, 0⟩, Poly4Z.zero)
  | .succ t => do
    let (fu, fv) ← termToSep swap t
    some (fu.add (Poly4Z.const 1), fv)
  | .add a b => do
    let (au, av) ← termToSep swap a
    let (bu, bv) ← termToSep swap b
    some (au.add bu, av.add bv)
  | .mul a b => do
    let (au, av) ← termToSep swap a
    let (bu, bv) ← termToSep swap b
    let hasU := au.c1 != 0 || au.c2 != 0 || au.c3 != 0 || au.c4 != 0 ||
                bu.c1 != 0 || bu.c2 != 0 || bu.c3 != 0 || bu.c4 != 0
    let hasV := av.c1 != 0 || av.c2 != 0 || av.c3 != 0 || av.c4 != 0 ||
                bv.c1 != 0 || bv.c2 != 0 || bv.c3 != 0 || bv.c4 != 0
    if hasU && hasV then none
    else if hasV then
      let pa : Poly4Z := ⟨au.c0, av.c1, av.c2, av.c3, av.c4⟩
      let pb : Poly4Z := ⟨bu.c0, bv.c1, bv.c2, bv.c3, bv.c4⟩
      let prod ← pa.mul? pb
      some (Poly4Z.const prod.c0, ⟨0, prod.c1, prod.c2, prod.c3, prod.c4⟩)
    else
      let prod ← au.mul? bu
      some (prod, Poly4Z.zero)

private theorem termToSep_eval (swap : Bool) (t : Term 1) (fu fv : Poly4Z)
    (h : termToSep swap t = some (fu, fv)) (x y1 : Nat) :
    (t.eval (extendEnv y1 (fun _ => x)) : Int) =
      fu.eval (if swap then (y1 : Int) else (x : Int)) +
      fv.eval (if swap then (x : Int) else (y1 : Int)) ∧ fv.c0 = 0 := by
  induction t generalizing fu fv with
  | zero =>
    simp only [termToSep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Term.eval, Poly4Z.zero, Poly4Z.eval]
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      simp only [termToSep] at h
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [Term.eval, extendEnv, Poly4Z.zero, Poly4Z.eval]
    | 1 =>
      simp only [termToSep] at h
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [Term.eval, extendEnv, Poly4Z.zero, Poly4Z.eval]
  | succ t ih =>
    simp only [termToSep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨au, av⟩, ha, rfl, rfl⟩
    obtain ⟨heval, h0⟩ := ih au av ha
    refine ⟨?_, h0⟩
    rw [Poly4Z.eval_add]
    have hc1 : (Poly4Z.const 1).eval (if swap then (y1 : Int) else (x : Int)) = 1 := by
      simp [Poly4Z.const, Poly4Z.eval]
    simp only [Term.eval, Nat.cast_add, Nat.cast_one, hc1, heval]
    omega
  | add a b iha ihb =>
    simp only [termToSep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨au, av⟩, ha, ⟨bu, bv⟩, hb, rfl, rfl⟩
    obtain ⟨hea, h0a⟩ := iha au av ha
    obtain ⟨heb, h0b⟩ := ihb bu bv hb
    refine ⟨?_, by simp [Poly4Z.add, h0a, h0b]⟩
    simp only [Term.eval, Nat.cast_add, Poly4Z.eval_add]
    omega
  | mul a b iha ihb =>
    simp only [termToSep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨au, av⟩, ha, ⟨bu, bv⟩, hb, hrest⟩
    obtain ⟨hea, h0a⟩ := iha au av ha
    obtain ⟨heb, h0b⟩ := ihb bu bv hb
    split at hrest
    · cases hrest
    · rename_i hnotBoth
      split at hrest
      · rename_i hhasV
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrest
        rcases hrest with ⟨prod, hmul, rfl, rfl⟩
        have hnoU : (au.c1 != 0 || au.c2 != 0 || au.c3 != 0 || au.c4 != 0 ||
            bu.c1 != 0 || bu.c2 != 0 || bu.c3 != 0 || bu.c4 != 0) = false := by
          cases hU : (au.c1 != 0 || au.c2 != 0 || au.c3 != 0 || au.c4 != 0 ||
            bu.c1 != 0 || bu.c2 != 0 || bu.c3 != 0 || bu.c4 != 0)
          · rfl
          · exfalso; exact hnotBoth (by simp [hU, hhasV])
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnoU
        rcases hnoU with ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩
        refine ⟨?_, rfl⟩
        have hme := Poly4Z.eval_mul? _ _ prod hmul (if swap then (x : Int) else (y1 : Int))
        simp only [Term.eval, Nat.cast_mul, hea, heb]
        simp only [Poly4Z.const, Poly4Z.eval, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, h0a, h0b] at hme ⊢
        linear_combination -hme
      · rename_i hnoV
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrest
        rcases hrest with ⟨prod, hmul, rfl, rfl⟩
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnoV
        rcases hnoV with ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩
        refine ⟨?_, rfl⟩
        have hme := Poly4Z.eval_mul? au bu prod hmul (if swap then (y1 : Int) else (x : Int))
        simp only [Term.eval, Nat.cast_mul, hea, heb]
        simp only [Poly4Z.zero, Poly4Z.eval, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, h0a, h0b] at hme ⊢
        linear_combination -hme

private def checkMonoSandwichFG (f g : Poly4Z) : Bool :=
  f.isStrictlyIncNat &&
  ([1, 2] : List Int).any fun ca =>
    ([-2, -1, 0, 1, 2] : List Int).any fun cb =>
      let fLo := f.compLin ca cb
      let fHi := f.compLin ca (cb + 1)
      let diffLo := g.sub fLo
      let diffHi := fHi.sub g
      (List.range 5).any fun u0 =>
        ca * (u0 : Int) + cb ≥ 0 &&
        diffLo.strictPosFrom u0 &&
        diffHi.strictPosFrom u0 &&
        (List.range u0).all fun u =>
          let gu := g.eval (u : Int)
          gu < 0 || (List.range (gu.toNat + 1)).all fun v => f.eval (v : Int) != gu

private theorem checkMonoSandwichFG_sound (f g : Poly4Z) (h : checkMonoSandwichFG f g = true)
    (u v : Nat) (heq : f.eval (v : Int) = g.eval (u : Int)) : False := by
  unfold checkMonoSandwichFG at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨hfInc, ca, hca, cb, _, u0, _, ⟨⟨⟨hnonneg, hlo⟩, hhi⟩, hsmall⟩⟩
  by_cases hu : u0 ≤ u
  · have hposLo := Poly4Z.strictPosFrom_sound _ u0 hlo u hu
    have hposHi := Poly4Z.strictPosFrom_sound _ u0 hhi u hu
    rw [Poly4Z.eval_sub, Poly4Z.eval_compLin] at hposLo hposHi
    have hca_pos : 0 < ca := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hca
      rcases hca with rfl | rfl <;> omega
    have hvlo_nn : 0 ≤ ca * (u : Int) + cb := by nlinarith
    set vLo : Nat := (ca * (u : Int) + cb).toNat
    have hvLo_eq : (vLo : Int) = ca * (u : Int) + cb := Int.toNat_of_nonneg hvlo_nn
    have hvLo1_eq : ((vLo + 1 : Nat) : Int) = ca * (u : Int) + (cb + 1) := by omega
    rw [← hvLo_eq] at hposLo
    rw [← hvLo1_eq] at hposHi
    have h1 : f.eval (vLo : Int) < f.eval (v : Int) := by omega
    have h2 : f.eval (v : Int) < f.eval ((vLo + 1 : Nat) : Int) := by omega
    by_cases hle : v ≤ vLo
    · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := f.isStrictlyIncNat_lt hfInc hlt; omega
    · have hge : vLo + 1 ≤ v := by omega
      rcases Nat.eq_or_lt_of_le hge with rfl | hlt
      · omega
      · have := f.isStrictlyIncNat_lt hfInc hlt; omega
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hsmall
    have hsu := hsmall u (by omega)
    rcases hsu with hneg | hall
    · have hge := f.isStrictlyIncNat_ge hfInc v
      omega
    · have hge := f.isStrictlyIncNat_ge hfInc v
      have hv_lt : v < (g.eval (u : Int)).toNat + 1 := by omega
      exact hall v hv_lt heq

private def checkMonoSandwichDir (swap : Bool) (a b : Term 1) : Bool :=
  match termToSep swap a, termToSep swap b with
  | some (au, av), some (bu, bv) =>
    let du := au.sub bu
    let dv := av.sub bv
    checkMonoSandwichFG dv du.neg || checkMonoSandwichFG dv.neg du
  | _, _ => false

private theorem checkMonoSandwichDir_sound (swap : Bool) (a b : Term 1)
    (h : checkMonoSandwichDir swap a b = true) (x y1 : Nat)
    (heq : a.eval (extendEnv y1 (fun _ => x)) = b.eval (extendEnv y1 (fun _ => x))) : False := by
  unfold checkMonoSandwichDir at h
  cases ha : termToSep swap a with
  | none => rw [ha] at h; cases h
  | some pa =>
    cases hb : termToSep swap b with
    | none => rw [ha, hb] at h; cases h
    | some pb =>
      rcases pa with ⟨au, av⟩; rcases pb with ⟨bu, bv⟩
      rw [ha, hb] at h
      obtain ⟨hea, _⟩ := termToSep_eval swap a au av ha x y1
      obtain ⟨heb, _⟩ := termToSep_eval swap b bu bv hb x y1
      have heqZ : (a.eval (extendEnv y1 (fun _ => x)) : Int) =
                  (b.eval (extendEnv y1 (fun _ => x)) : Int) := by exact_mod_cast heq
      set uNat : Nat := if swap then y1 else x
      set vNat : Nat := if swap then x else y1
      have huZ : (if swap then (y1 : Int) else (x : Int)) = (uNat : Int) := by
        cases swap <;> rfl
      have hvZ : (if swap then (x : Int) else (y1 : Int)) = (vNat : Int) := by
        cases swap <;> rfl
      rw [huZ, hvZ] at hea heb
      simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact checkMonoSandwichFG_sound (av.sub bv) (au.sub bu).neg h1 uNat vNat
          (by rw [Poly4Z.eval_sub, Poly4Z.eval_neg, Poly4Z.eval_sub]; omega)
      · exact checkMonoSandwichFG_sound (av.sub bv).neg (au.sub bu) h2 uNat vNat
          (by rw [Poly4Z.eval_neg, Poly4Z.eval_sub, Poly4Z.eval_sub]; omega)

private def verdictMonotoneSandwich : Formula 0 → Verdict
  | .ex (.eq a b) =>
    if checkMonoSandwichDir false a b || checkMonoSandwichDir true a b then .unsat else .unknown
  | .not (.ex (.eq a b)) =>
    if checkMonoSandwichDir false a b || checkMonoSandwichDir true a b then .constSat else .unknown
  | _ => .unknown

private theorem verdictMonotoneSandwich_sound (φ : Formula 0) :
    (verdictMonotoneSandwich φ).Holds φ := by
  match φ with
  | .ex (.eq a b) =>
    simp only [verdictMonotoneSandwich]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x ⟨y1, heq⟩
      rcases h with hl | hr
      · exact checkMonoSandwichDir_sound false a b hl x y1 heq
      · exact checkMonoSandwichDir_sound true a b hr x y1 heq
    · trivial
  | .not (.ex (.eq a b)) =>
    simp only [verdictMonotoneSandwich]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x; constructor <;> intro _ ⟨y1, heq⟩
      · rcases h with hl | hr
        · exact checkMonoSandwichDir_sound false a b hl 0 y1 heq
        · exact checkMonoSandwichDir_sound true a b hr 0 y1 heq
      · rcases h with hl | hr
        · exact checkMonoSandwichDir_sound false a b hl x y1 heq
        · exact checkMonoSandwichDir_sound true a b hr x y1 heq
    · trivial
  | .eq _ _ | .and _ _ | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .ex (.not _) | .ex (.and _ _) | .ex (.ex _)
  | .not (.ex (.not _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _)) =>
    trivial

def monotoneSandwichDecider : Decider :=
  ⟨verdictMonotoneSandwich, verdictMonotoneSandwich_sound⟩

/-! ## 3. `∃y1 ∀y2 ∃y3. C3*y3 + C2*y2 + C0 = 0` Exact Linear Solver -/

/-- Bivariate degree-(4,4) polynomial in `(x, y1)` as `Poly4Z` of `Poly4Z`. -/
private structure Biv4 where
  p0 : Poly4Z
  p1 : Poly4Z
  p2 : Poly4Z
  p3 : Poly4Z
  p4 : Poly4Z

private def Biv4.zero : Biv4 :=
  ⟨Poly4Z.zero, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero⟩

private def Biv4.const (c : Int) : Biv4 :=
  ⟨Poly4Z.const c, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero⟩

private def Biv4.varX : Biv4 :=
  ⟨Poly4Z.zero, Poly4Z.const 1, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero⟩

private def Biv4.varY : Biv4 :=
  ⟨⟨0, 1, 0, 0, 0⟩, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero, Poly4Z.zero⟩

private def Biv4.eval (b : Biv4) (x y : Int) : Int :=
  b.p0.eval y + x * (b.p1.eval y + x * (b.p2.eval y + x * (b.p3.eval y + x * b.p4.eval y)))

private def Biv4.add (a b : Biv4) : Biv4 :=
  ⟨a.p0.add b.p0, a.p1.add b.p1, a.p2.add b.p2, a.p3.add b.p3, a.p4.add b.p4⟩

private def Biv4.sub (a b : Biv4) : Biv4 :=
  ⟨a.p0.sub b.p0, a.p1.sub b.p1, a.p2.sub b.p2, a.p3.sub b.p3, a.p4.sub b.p4⟩

private def Biv4.neg (a : Biv4) : Biv4 :=
  ⟨a.p0.neg, a.p1.neg, a.p2.neg, a.p3.neg, a.p4.neg⟩

private def Biv4.isZero (a : Biv4) : Bool :=
  let zp (p : Poly4Z) := p.c0 == 0 && p.c1 == 0 && p.c2 == 0 && p.c3 == 0 && p.c4 == 0
  zp a.p0 && zp a.p1 && zp a.p2 && zp a.p3 && zp a.p4

private def Biv4.isConst (a : Biv4) : Bool :=
  let zp (p : Poly4Z) := p.c0 == 0 && p.c1 == 0 && p.c2 == 0 && p.c3 == 0 && p.c4 == 0
  a.p0.c1 == 0 && a.p0.c2 == 0 && a.p0.c3 == 0 && a.p0.c4 == 0 &&
  zp a.p1 && zp a.p2 && zp a.p3 && zp a.p4

private theorem Biv4.eval_add (a b : Biv4) (x y : Int) :
    (a.add b).eval x y = a.eval x y + b.eval x y := by
  simp [Biv4.add, Biv4.eval, Poly4Z.eval_add]; ring

private theorem Biv4.eval_sub (a b : Biv4) (x y : Int) :
    (a.sub b).eval x y = a.eval x y - b.eval x y := by
  simp [Biv4.sub, Biv4.eval, Poly4Z.eval_sub]; ring

private theorem Biv4.eval_neg (a : Biv4) (x y : Int) :
    a.neg.eval x y = -a.eval x y := by
  simp [Biv4.neg, Biv4.eval, Poly4Z.eval_neg]; ring

private theorem Biv4.isZero_eval (a : Biv4) (h : a.isZero = true) (x y : Int) :
    a.eval x y = 0 := by
  unfold Biv4.isZero at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h04⟩,
    ⟨⟨⟨⟨h10, h11⟩, h12⟩, h13⟩, h14⟩⟩,
    ⟨⟨⟨⟨h20, h21⟩, h22⟩, h23⟩, h24⟩⟩,
    ⟨⟨⟨⟨h30, h31⟩, h32⟩, h33⟩, h34⟩⟩,
    ⟨⟨⟨⟨h40, h41⟩, h42⟩, h43⟩, h44⟩⟩
  simp [Biv4.eval, Poly4Z.eval, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14,
    h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h41, h42, h43, h44]

private theorem Biv4.isConst_eval (a : Biv4) (h : a.isConst = true) (x y : Int) :
    a.eval x y = a.p0.c0 := by
  unfold Biv4.isConst at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩,
    ⟨⟨⟨⟨h10, h11⟩, h12⟩, h13⟩, h14⟩⟩,
    ⟨⟨⟨⟨h20, h21⟩, h22⟩, h23⟩, h24⟩⟩,
    ⟨⟨⟨⟨h30, h31⟩, h32⟩, h33⟩, h34⟩⟩,
    ⟨⟨⟨⟨h40, h41⟩, h42⟩, h43⟩, h44⟩⟩
  simp [Biv4.eval, Poly4Z.eval, h01, h02, h03, h04, h10, h11, h12, h13, h14,
    h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h41, h42, h43, h44]

private def Biv4.scalePoly? (p : Poly4Z) (b : Biv4) : Option Biv4 :=
  match p.mul? b.p0, p.mul? b.p1, p.mul? b.p2, p.mul? b.p3, p.mul? b.p4 with
  | some q0, some q1, some q2, some q3, some q4 => some ⟨q0, q1, q2, q3, q4⟩
  | _, _, _, _, _ => none

private theorem Biv4.eval_scalePoly? (p : Poly4Z) (b r : Biv4)
    (h : Biv4.scalePoly? p b = some r) (x y : Int) :
    r.eval x y = p.eval y * b.eval x y := by
  unfold Biv4.scalePoly? at h
  cases h0 : p.mul? b.p0 with
  | none => rw [h0] at h; cases h
  | some q0 =>
    cases h1 : p.mul? b.p1 with
    | none => rw [h0, h1] at h; cases h
    | some q1 =>
      cases h2 : p.mul? b.p2 with
      | none => rw [h0, h1, h2] at h; cases h
      | some q2 =>
        cases h3 : p.mul? b.p3 with
        | none => rw [h0, h1, h2, h3] at h; cases h
        | some q3 =>
          cases h4 : p.mul? b.p4 with
          | none => rw [h0, h1, h2, h3, h4] at h; cases h
          | some q4 =>
            rw [h0, h1, h2, h3, h4] at h
            simp only [Option.some.injEq] at h; subst h
            have e0 := Poly4Z.eval_mul? _ _ _ h0 y
            have e1 := Poly4Z.eval_mul? _ _ _ h1 y
            have e2 := Poly4Z.eval_mul? _ _ _ h2 y
            have e3 := Poly4Z.eval_mul? _ _ _ h3 y
            have e4 := Poly4Z.eval_mul? _ _ _ h4 y
            simp only [Biv4.eval, e0, e1, e2, e3, e4]; ring

private def Biv4.mulX? (b : Biv4) : Option Biv4 :=
  let zp (p : Poly4Z) := p.c0 == 0 && p.c1 == 0 && p.c2 == 0 && p.c3 == 0 && p.c4 == 0
  if zp b.p4 then some ⟨Poly4Z.zero, b.p0, b.p1, b.p2, b.p3⟩ else none

private theorem zp_eval (p : Poly4Z)
    (h : (p.c0 == 0 && p.c1 == 0 && p.c2 == 0 && p.c3 == 0 && p.c4 == 0) = true) (y : Int) :
    p.eval y = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp [Poly4Z.eval, h0, h1, h2, h3, h4]

private theorem Biv4.eval_mulX? (b r : Biv4) (h : b.mulX? = some r) (x y : Int) :
    r.eval x y = x * b.eval x y := by
  unfold Biv4.mulX? at h; dsimp only at h
  split at h
  · rename_i hz
    simp only [Option.some.injEq] at h; subst h
    have e4 := zp_eval b.p4 hz y
    simp only [Biv4.eval, e4]
    have hz0 : Poly4Z.zero.eval y = 0 := by simp [Poly4Z.zero, Poly4Z.eval]
    rw [hz0]; ring
  · cases h

private def Biv4.mul? (a b : Biv4) : Option Biv4 :=
  match Biv4.scalePoly? a.p0 b, Biv4.scalePoly? a.p1 b, Biv4.scalePoly? a.p2 b,
        Biv4.scalePoly? a.p3 b, Biv4.scalePoly? a.p4 b with
  | some s0, some s1, some s2, some s3, some s4 =>
    match s4.mulX? with
    | none => none
    | some t4 =>
      match (s3.add t4).mulX? with
      | none => none
      | some t3 =>
        match (s2.add t3).mulX? with
        | none => none
        | some t2 =>
          match (s1.add t2).mulX? with
          | none => none
          | some t1 => some (s0.add t1)
  | _, _, _, _, _ => none

private theorem Biv4.eval_mul? (a b r : Biv4) (h : a.mul? b = some r) (x y : Int) :
    r.eval x y = a.eval x y * b.eval x y := by
  unfold Biv4.mul? at h
  cases h0 : Biv4.scalePoly? a.p0 b with
  | none => rw [h0] at h; cases h
  | some s0 =>
    cases h1 : Biv4.scalePoly? a.p1 b with
    | none => rw [h0, h1] at h; cases h
    | some s1 =>
      cases h2 : Biv4.scalePoly? a.p2 b with
      | none => rw [h0, h1, h2] at h; cases h
      | some s2 =>
        cases h3 : Biv4.scalePoly? a.p3 b with
        | none => rw [h0, h1, h2, h3] at h; cases h
        | some s3 =>
          cases h4 : Biv4.scalePoly? a.p4 b with
          | none => rw [h0, h1, h2, h3, h4] at h; cases h
          | some s4 =>
            rw [h0, h1, h2, h3, h4] at h; dsimp only at h
            cases ht4 : s4.mulX? with
            | none => rw [ht4] at h; cases h
            | some t4 =>
              rw [ht4] at h; dsimp only at h
              cases ht3 : (s3.add t4).mulX? with
              | none => rw [ht3] at h; cases h
              | some t3 =>
                rw [ht3] at h; dsimp only at h
                cases ht2 : (s2.add t3).mulX? with
                | none => rw [ht2] at h; cases h
                | some t2 =>
                  rw [ht2] at h; dsimp only at h
                  cases ht1 : (s1.add t2).mulX? with
                  | none => rw [ht1] at h; cases h
                  | some t1 =>
                    rw [ht1] at h
                    simp only [Option.some.injEq] at h; subst h
                    have es0 := Biv4.eval_scalePoly? _ _ _ h0 x y
                    have es1 := Biv4.eval_scalePoly? _ _ _ h1 x y
                    have es2 := Biv4.eval_scalePoly? _ _ _ h2 x y
                    have es3 := Biv4.eval_scalePoly? _ _ _ h3 x y
                    have es4 := Biv4.eval_scalePoly? _ _ _ h4 x y
                    have et4 := Biv4.eval_mulX? _ _ ht4 x y
                    have et3 := Biv4.eval_mulX? _ _ ht3 x y
                    have et2 := Biv4.eval_mulX? _ _ ht2 x y
                    have et1 := Biv4.eval_mulX? _ _ ht1 x y
                    simp only [Biv4.eval_add] at et3 et2 et1 ⊢
                    rw [et1, et2, et3, et4, es0, es1, es2, es3, es4]
                    simp only [Biv4.eval]; ring

private def Biv4.nonnegNat (b : Biv4) : Bool :=
  b.p0.nonnegNat && b.p1.nonnegNat && b.p2.nonnegNat && b.p3.nonnegNat && b.p4.nonnegNat

private theorem Biv4.nonnegNat_sound (b : Biv4) (h : b.nonnegNat = true) (x y : Nat) :
    0 ≤ b.eval (x : Int) (y : Int) := by
  unfold Biv4.nonnegNat at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have e0 := b.p0.nonnegNat_sound h0 y
  have e1 := b.p1.nonnegNat_sound h1 y
  have e2 := b.p2.nonnegNat_sound h2 y
  have e3 := b.p3.nonnegNat_sound h3 y
  have e4 := b.p4.nonnegNat_sound h4 y
  have hx : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  simp only [Biv4.eval]
  have s3 : 0 ≤ b.p3.eval (y : Int) + (x : Int) * b.p4.eval (y : Int) := by nlinarith
  have s2 : 0 ≤ b.p2.eval (y : Int) + (x : Int) * (b.p3.eval (y : Int) + (x : Int) * b.p4.eval (y : Int)) := by nlinarith
  have s1 : 0 ≤ b.p1.eval (y : Int) + (x : Int) * (b.p2.eval (y : Int) + (x : Int) * (b.p3.eval (y : Int) + (x : Int) * b.p4.eval (y : Int))) := by nlinarith
  nlinarith

private def Biv4.strictPosNat (b : Biv4) : Bool :=
  (b.sub (Biv4.const 1)).nonnegNat

private theorem Biv4.strictPosNat_sound (b : Biv4) (h : b.strictPosNat = true) (x y : Nat) :
    0 < b.eval (x : Int) (y : Int) := by
  have hnn := Biv4.nonnegNat_sound _ h x y
  rw [Biv4.eval_sub] at hnn
  have hc1 : (Biv4.const 1).eval (x : Int) (y : Int) = 1 := by
    simp [Biv4.const, Biv4.eval, Poly4Z.const, Poly4Z.zero, Poly4Z.eval]
  rw [hc1] at hnn
  omega

private def Biv4.modUnsat (b : Biv4) (m : Nat) : Bool :=
  m ≥ 2 &&
  (List.range m).all fun x =>
    (List.range m).all fun y =>
      b.eval (x : Int) (y : Int) % (m : Int) != 0

private theorem Poly4Z.eval_mod_congr (p : Poly4Z) (m : Int) (y1 y2 : Int)
    (hy : y1 % m = y2 % m) : p.eval y1 % m = p.eval y2 % m := by
  simp only [Poly4Z.eval]
  have h1 : (p.c3 + y1 * p.c4) % m = (p.c3 + y2 * p.c4) % m := by
    rw [Int.add_emod, Int.mul_emod, hy, ← Int.mul_emod, ← Int.add_emod]
  have h2 : (p.c2 + y1 * (p.c3 + y1 * p.c4)) % m = (p.c2 + y2 * (p.c3 + y2 * p.c4)) % m := by
    rw [Int.add_emod, Int.mul_emod, hy, h1, ← Int.mul_emod, ← Int.add_emod]
  have h3 : (p.c1 + y1 * (p.c2 + y1 * (p.c3 + y1 * p.c4))) % m =
            (p.c1 + y2 * (p.c2 + y2 * (p.c3 + y2 * p.c4))) % m := by
    rw [Int.add_emod, Int.mul_emod, hy, h2, ← Int.mul_emod, ← Int.add_emod]
  rw [Int.add_emod, Int.mul_emod, hy, h3, ← Int.mul_emod, ← Int.add_emod]

private theorem Biv4.eval_mod_congr (b : Biv4) (m : Int) (x1 x2 y1 y2 : Int)
    (hx : x1 % m = x2 % m) (hy : y1 % m = y2 % m) :
    b.eval x1 y1 % m = b.eval x2 y2 % m := by
  simp only [Biv4.eval]
  have e0 := b.p0.eval_mod_congr m y1 y2 hy
  have e1 := b.p1.eval_mod_congr m y1 y2 hy
  have e2 := b.p2.eval_mod_congr m y1 y2 hy
  have e3 := b.p3.eval_mod_congr m y1 y2 hy
  have e4 := b.p4.eval_mod_congr m y1 y2 hy
  have h1 : (b.p3.eval y1 + x1 * b.p4.eval y1) % m = (b.p3.eval y2 + x2 * b.p4.eval y2) % m := by
    rw [Int.add_emod, e3, Int.mul_emod, hx, e4, ← Int.mul_emod, ← Int.add_emod]
  have h2 : (b.p2.eval y1 + x1 * (b.p3.eval y1 + x1 * b.p4.eval y1)) % m =
            (b.p2.eval y2 + x2 * (b.p3.eval y2 + x2 * b.p4.eval y2)) % m := by
    rw [Int.add_emod, e2, Int.mul_emod, hx, h1, ← Int.mul_emod, ← Int.add_emod]
  have h3 : (b.p1.eval y1 + x1 * (b.p2.eval y1 + x1 * (b.p3.eval y1 + x1 * b.p4.eval y1))) % m =
            (b.p1.eval y2 + x2 * (b.p2.eval y2 + x2 * (b.p3.eval y2 + x2 * b.p4.eval y2))) % m := by
    rw [Int.add_emod, e1, Int.mul_emod, hx, h2, ← Int.mul_emod, ← Int.add_emod]
  rw [Int.add_emod, e0, Int.mul_emod, hx, h3, ← Int.mul_emod, ← Int.add_emod]

private theorem Biv4.modUnsat_sound (b : Biv4) (m : Nat) (h : b.modUnsat m = true)
    (x y : Nat) (heq : b.eval (x : Int) (y : Int) = 0) : False := by
  unfold Biv4.modUnsat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at h
  rcases h with ⟨hm, hall⟩
  have hne := hall (x % m) (Nat.mod_lt x (by omega)) (y % m) (Nat.mod_lt y (by omega))
  have hx : ((x : Int) % (m : Int)) = (((x % m : Nat) : Int) % (m : Int)) := by
    rw [Int.natCast_emod, Int.emod_emod]
  have hy : ((y : Int) % (m : Int)) = (((y % m : Nat) : Int) % (m : Int)) := by
    rw [Int.natCast_emod, Int.emod_emod]
  have hc := b.eval_mod_congr (m : Int) (x : Int) ((x % m : Nat) : Int) (y : Int) ((y % m : Nat) : Int) hx hy
  rw [heq, Int.zero_emod] at hc
  exact hne hc.symm

private def Biv4.neverZero (b : Biv4) : Bool :=
  b.strictPosNat || b.neg.strictPosNat || b.modUnsat 2 || b.modUnsat 3 || b.modUnsat 4

private theorem Biv4.neverZero_sound (b : Biv4) (h : b.neverZero = true) (x y : Nat)
    (heq : b.eval (x : Int) (y : Int) = 0) : False := by
  unfold Biv4.neverZero at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · have := b.strictPosNat_sound h1 x y; omega
  · have := b.neg.strictPosNat_sound h2 x y; rw [Biv4.eval_neg] at this; omega
  · exact b.modUnsat_sound 2 h3 x y heq
  · exact b.modUnsat_sound 3 h4 x y heq
  · exact b.modUnsat_sound 4 h5 x y heq

/-- Decompose `Term 3` (`y3 = var 0, y2 = var 1, y1 = var 2, x = var 3`) into
    `c0(x, y1) + c2(x, y1)*y2 + c3(x, y1)*y3`, returning `none` if nonlinear in `(y2, y3)`. -/
private def term3ToLin23 : Term 3 → Option (Biv4 × Biv4 × Biv4)
  | .zero => some (Biv4.zero, Biv4.zero, Biv4.zero)
  | .var ⟨0, _⟩ => some (Biv4.zero, Biv4.zero, Biv4.const 1)
  | .var ⟨1, _⟩ => some (Biv4.zero, Biv4.const 1, Biv4.zero)
  | .var ⟨2, _⟩ => some (Biv4.varY, Biv4.zero, Biv4.zero)
  | .var ⟨3, _⟩ => some (Biv4.varX, Biv4.zero, Biv4.zero)
  | .succ t => do
    let (c0, c2, c3) ← term3ToLin23 t
    some (c0.add (Biv4.const 1), c2, c3)
  | .add a b => do
    let (a0, a2, a3) ← term3ToLin23 a
    let (b0, b2, b3) ← term3ToLin23 b
    some (a0.add b0, a2.add b2, a3.add b3)
  | .mul a b => do
    let (a0, a2, a3) ← term3ToLin23 a
    let (b0, b2, b3) ← term3ToLin23 b
    if a2.isZero && a3.isZero then
      let r0 ← a0.mul? b0
      let r2 ← a0.mul? b2
      let r3 ← a0.mul? b3
      some (r0, r2, r3)
    else if b2.isZero && b3.isZero then
      let r0 ← a0.mul? b0
      let r2 ← a2.mul? b0
      let r3 ← a3.mul? b0
      some (r0, r2, r3)
    else none

private theorem term3ToLin23_eval (t : Term 3) (c0 c2 c3 : Biv4)
    (h : term3ToLin23 t = some (c0, c2, c3)) (x y1 y2 y3 : Nat) :
    (t.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) : Int) =
      c0.eval (x : Int) (y1 : Int) +
      c2.eval (x : Int) (y1 : Int) * (y2 : Int) +
      c3.eval (x : Int) (y1 : Int) * (y3 : Int) := by
  induction t generalizing c0 c2 c3 with
  | zero =>
    simp only [term3ToLin23, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [Term.eval, Biv4.zero, Biv4.eval, Poly4Z.zero, Poly4Z.eval]
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      simp only [term3ToLin23, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [Term.eval, extendEnv, Biv4.zero, Biv4.const, Biv4.eval, Poly4Z.zero, Poly4Z.const, Poly4Z.eval]
    | 1 =>
      simp only [term3ToLin23, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [Term.eval, extendEnv, Biv4.zero, Biv4.const, Biv4.eval, Poly4Z.zero, Poly4Z.const, Poly4Z.eval]
    | 2 =>
      simp only [term3ToLin23, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [Term.eval, extendEnv, Biv4.zero, Biv4.varY, Biv4.eval, Poly4Z.zero, Poly4Z.eval]
    | 3 =>
      simp only [term3ToLin23, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp [Term.eval, extendEnv, Biv4.zero, Biv4.varX, Biv4.eval, Poly4Z.zero, Poly4Z.const, Poly4Z.eval]
  | succ t ih =>
    simp only [term3ToLin23, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨a0, a2, a3⟩, ha, rfl, rfl, rfl⟩
    have hea := ih a0 a2 a3 ha
    rw [Biv4.eval_add]
    have hc1 : (Biv4.const 1).eval (x : Int) (y1 : Int) = 1 := by
      simp [Biv4.const, Biv4.eval, Poly4Z.const, Poly4Z.zero, Poly4Z.eval]
    simp only [Term.eval, Nat.cast_add, Nat.cast_one, hc1, hea]
    omega
  | add a b iha ihb =>
    simp only [term3ToLin23, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨a0, a2, a3⟩, ha, ⟨b0, b2, b3⟩, hb, rfl, rfl, rfl⟩
    have hea := iha a0 a2 a3 ha
    have heb := ihb b0 b2 b3 hb
    simp only [Term.eval, Nat.cast_add, Biv4.eval_add]
    linarith
  | mul a b iha ihb =>
    simp only [term3ToLin23, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨a0, a2, a3⟩, ha, ⟨b0, b2, b3⟩, hb, hrest⟩
    have hea := iha a0 a2 a3 ha
    have heb := ihb b0 b2 b3 hb
    split at hrest
    · rename_i haz
      simp only [Bool.and_eq_true] at haz
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨r0, h0, r2, h2, r3, h3, rfl, rfl, rfl⟩
      have ez2 := a2.isZero_eval haz.1 (x : Int) (y1 : Int)
      have ez3 := a3.isZero_eval haz.2 (x : Int) (y1 : Int)
      have e0 := Biv4.eval_mul? _ _ _ h0 (x : Int) (y1 : Int)
      have e2 := Biv4.eval_mul? _ _ _ h2 (x : Int) (y1 : Int)
      have e3 := Biv4.eval_mul? _ _ _ h3 (x : Int) (y1 : Int)
      simp only [Term.eval, Nat.cast_mul, hea, heb, ez2, ez3, e0, e2, e3]; ring
    · split at hrest
      · rename_i hbz
        simp only [Bool.and_eq_true] at hbz
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrest
        rcases hrest with ⟨r0, h0, r2, h2, r3, h3, rfl, rfl, rfl⟩
        have ez2 := b2.isZero_eval hbz.1 (x : Int) (y1 : Int)
        have ez3 := b3.isZero_eval hbz.2 (x : Int) (y1 : Int)
        have e0 := Biv4.eval_mul? _ _ _ h0 (x : Int) (y1 : Int)
        have e2 := Biv4.eval_mul? _ _ _ h2 (x : Int) (y1 : Int)
        have e3 := Biv4.eval_mul? _ _ _ h3 (x : Int) (y1 : Int)
        simp only [Term.eval, Nat.cast_mul, hea, heb, ez2, ez3, e0, e2, e3]; ring
      · cases hrest

private def checkExForallExLinUnsat (a b : Term 3) : Bool :=
  match term3ToLin23 a, term3ToLin23 b with
  | some (_, a2, a3), some (_, b2, b3) =>
    let c2 := a2.sub b2
    let c3 := a3.sub b3
    -- 1. Same-sign check
    if (c3.nonnegNat && c2.strictPosNat) || (c3.neg.nonnegNat && c2.neg.strictPosNat) then true
    -- 2. Constant non-zero `c2 = c` with `|c| ≤ 12`: every valid signed divisor `d ∣ c` is impossible for `c3`
    else if c2.isConst && c2.p0.c0 != 0 && c2.p0.c0.natAbs ≤ 12 then
      let c := c2.p0.c0
      let cabs := c.natAbs
      (List.range cabs).all fun k =>
        let d := k + 1
        if cabs % d == 0 then
          let signedD : Int := if c > 0 then -(d : Int) else (d : Int)
          (c3.sub (Biv4.const signedD)).neverZero
        else true
    else false
  | _, _ => false

private theorem lin23_same_sign_contra (c0v c2v c3v : Int)
    (hfor : ∀ y2 : Nat, ∃ y3 : Nat, c0v + c2v * (y2 : Int) + c3v * (y3 : Int) = 0)
    (hsign : (0 ≤ c3v ∧ 0 < c2v) ∨ (c3v ≤ 0 ∧ c2v < 0)) : False := by
  set y2 : Nat := c0v.natAbs + 1
  obtain ⟨y3, hy3⟩ := hfor y2
  have hy3nn : (0 : Int) ≤ (y3 : Int) := Int.natCast_nonneg y3
  have hy2gt : (c0v.natAbs : Int) < (y2 : Int) := by omega
  rcases hsign with ⟨h3, h2⟩ | ⟨h3, h2⟩
  · have : 0 ≤ c3v * (y3 : Int) := by nlinarith
    have : (c0v.natAbs : Int) < c2v * (y2 : Int) := by nlinarith
    omega
  · have : c3v * (y3 : Int) ≤ 0 := by nlinarith
    have : c2v * (y2 : Int) < -(c0v.natAbs : Int) := by nlinarith
    omega

private theorem checkExForallExLinUnsat_sound (a b : Term 3)
    (h : checkExForallExLinUnsat a b = true) (x y1 : Nat)
    (hfor : ∀ y2 : Nat, ∃ y3 : Nat,
      a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) =
      b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) : False := by
  unfold checkExForallExLinUnsat at h
  cases ha : term3ToLin23 a with
  | none => rw [ha] at h; cases h
  | some pa =>
    cases hb : term3ToLin23 b with
    | none => rw [ha, hb] at h; cases h
    | some pb =>
      rcases pa with ⟨a0, a2, a3⟩; rcases pb with ⟨b0, b2, b3⟩
      rw [ha, hb] at h
      set c0 := a0.sub b0
      set c2 := a2.sub b2
      set c3 := a3.sub b3
      have hforZ : ∀ y2 : Nat, ∃ y3 : Nat,
          c0.eval (x : Int) (y1 : Int) + c2.eval (x : Int) (y1 : Int) * (y2 : Int) +
          c3.eval (x : Int) (y1 : Int) * (y3 : Int) = 0 := by
        intro y2
        obtain ⟨y3, hy3⟩ := hfor y2
        refine ⟨y3, ?_⟩
        have hea := term3ToLin23_eval a a0 a2 a3 ha x y1 y2 y3
        have heb := term3ToLin23_eval b b0 b2 b3 hb x y1 y2 y3
        have heqZ : (a.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) : Int) =
                    (b.eval (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))) : Int) := by
          exact_mod_cast hy3
        dsimp only [c0, c2, c3]
        rw [Biv4.eval_sub, Biv4.eval_sub, Biv4.eval_sub]
        linarith
      dsimp only at h
      split at h
      · rename_i hss
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hss
        rcases hss with ⟨h3, h2⟩ | ⟨h3, h2⟩
        · exact lin23_same_sign_contra _ _ _ hforZ
            (Or.inl ⟨c3.nonnegNat_sound h3 x y1, c2.strictPosNat_sound h2 x y1⟩)
        · have e3 := c3.neg.nonnegNat_sound h3 x y1
          have e2 := c2.neg.strictPosNat_sound h2 x y1
          rw [Biv4.eval_neg] at e3 e2
          exact lin23_same_sign_contra _ _ _ hforZ (Or.inr ⟨by omega, by omega⟩)
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨hconst, hne0⟩, hle12⟩
          have hc2eq : c2.eval (x : Int) (y1 : Int) = c2.p0.c0 := c2.isConst_eval hconst (x : Int) (y1 : Int)
          rw [hc2eq] at hforZ
          set c := c2.p0.c0
          set c3v := c3.eval (x : Int) (y1 : Int)
          -- `c3v` must have opposite sign to `c` and divide `c`
          obtain ⟨y3_0, h0⟩ := hforZ 0
          obtain ⟨y3_1, h1⟩ := hforZ 1
          have hdiff : c3v * ((y3_1 : Int) - (y3_0 : Int)) = -c := by
            simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at h0 h1
            linarith
          have hc3ne : c3v ≠ 0 := by intro hz; rw [hz, zero_mul] at hdiff; omega
          have hopp : (c > 0 ∧ c3v < 0) ∨ (c < 0 ∧ c3v > 0) := by
            by_cases hcpos : c > 0
            · by_cases h3pos : c3v ≥ 0
              · exact False.elim (lin23_same_sign_contra _ _ _ hforZ (Or.inl ⟨h3pos, hcpos⟩))
              · exact Or.inl ⟨hcpos, by omega⟩
            · have hcneg : c < 0 := by omega
              by_cases h3neg : c3v ≤ 0
              · exact False.elim (lin23_same_sign_contra _ _ _ hforZ (Or.inr ⟨h3neg, hcneg⟩))
              · exact Or.inr ⟨hcneg, by omega⟩
          have hdvd_abs : c3v.natAbs ∣ c.natAbs := by
            have h1 : c3v ∣ -c := ⟨(y3_1 : Int) - (y3_0 : Int), hdiff.symm⟩
            have h2 : c3v ∣ c := by rwa [dvd_neg] at h1
            exact Int.natAbs_dvd_natAbs.mpr h2
          have hd_pos : 0 < c3v.natAbs := Int.natAbs_pos.mpr hc3ne
          have hd_le : c3v.natAbs ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) hdvd_abs
          simp only [List.all_eq_true, List.mem_range] at h
          have hchk := h (c3v.natAbs - 1) (by omega)
          have hk1 : c3v.natAbs - 1 + 1 = c3v.natAbs := by omega
          rw [hk1] at hchk
          have hmod0 : (c.natAbs % c3v.natAbs == 0) = true := by
            simp only [beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hdvd_abs
          rw [hmod0] at hchk
          simp only [↓reduceIte] at hchk
          apply Biv4.neverZero_sound _ hchk x y1
          rw [Biv4.eval_sub]
          have hcc : ∀ k : Int, (Biv4.const k).eval (x : Int) (y1 : Int) = k := fun k => by
            simp [Biv4.const, Biv4.eval, Poly4Z.const, Poly4Z.zero, Poly4Z.eval]
          rw [hcc]
          rcases hopp with ⟨hcpos, h3neg⟩ | ⟨hcneg, h3pos⟩
          · simp only [hcpos, ↓reduceIte]
            change c3v - -(c3v.natAbs : Int) = 0; omega
          · have hnotpos : ¬ (c > 0) := by omega
            simp only [hnotpos, ↓reduceIte]
            change c3v - (c3v.natAbs : Int) = 0; omega
        · cases h

private def verdictExForallExLinear : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    if checkExForallExLinUnsat a b then .unsat else .unknown
  | _ => .unknown

private theorem verdictExForallExLinear_sound (φ : Formula 0) :
    (verdictExForallExLinear φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.ex (.eq a b))))) =>
    simp only [verdictExForallExLinear]
    split
    · rename_i h
      intro x ⟨y1, hnot⟩
      apply checkExForallExLinUnsat_sound a b h x y1
      intro y2
      by_contra hno
      apply hnot
      exact ⟨y2, fun ⟨y3, heq⟩ => hno ⟨y3, heq⟩⟩
    · trivial
  | .eq _ _ | .not _ | .and _ _
  | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.eq _ _)))) | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex (.not _))))) | .ex (.not (.ex (.not (.ex (.and _ _))))) | .ex (.not (.ex (.not (.ex (.ex _))))) =>
    trivial

def exForallExLinearDecider : Decider :=
  ⟨verdictExForallExLinear, verdictExForallExLinear_sound⟩

/-! ## 4. Four-Quantifier Modular Obstruction Decider -/

private def checkFourQuantMod (m : Nat) (a b : Term 4) : Bool :=
  m ≥ 2 &&
  (List.range m).all fun x =>
    (List.range m).all fun y1 =>
      (List.range m).all fun y2 =>
        (List.range m).all fun y3 =>
          (List.range m).all fun y4 =>
            let env := extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))
            evalTermMod m env a != evalTermMod m env b

private theorem checkFourQuantMod_sound (m : Nat) (a b : Term 4)
    (h : checkFourQuantMod m a b = true) (x y1 y2 y3 y4 : Nat)
    (heq : a.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))) =
           b.eval (extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x)))))) : False := by
  unfold checkFourQuantMod at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at h
  rcases h with ⟨hm, hall⟩
  have hne := hall (x % m) (Nat.mod_lt x (by omega))
    (y1 % m) (Nat.mod_lt y1 (by omega))
    (y2 % m) (Nat.mod_lt y2 (by omega))
    (y3 % m) (Nat.mod_lt y3 (by omega))
    (y4 % m) (Nat.mod_lt y4 (by omega))
  set env := extendEnv y4 (extendEnv y3 (extendEnv y2 (extendEnv y1 (fun _ => x))))
  set envM := extendEnv (y4 % m) (extendEnv (y3 % m) (extendEnv (y2 % m) (extendEnv (y1 % m) (fun _ => x % m))))
  have hmod : ∀ i : Fin 5, env i % m = envM i % m := fun ⟨i, hi⟩ => by
    match i with
    | 0 => simp [env, envM, extendEnv]
    | 1 => simp [env, envM, extendEnv]
    | 2 => simp [env, envM, extendEnv]
    | 3 => simp [env, envM, extendEnv]
    | 4 => simp [env, envM, extendEnv]
  have hmEq : evalTermMod m envM a = evalTermMod m envM b := by
    rw [← evalTermMod_congr m env envM hmod a,
        ← evalTermMod_congr m env envM hmod b,
        evalTermMod_eq, evalTermMod_eq, heq]
  exact hne hmEq

private def verdictFourQuantMod : Formula 0 → Verdict
  | .ex (.ex (.ex (.ex (.eq a b)))) =>
    if checkFourQuantMod 2 a b || checkFourQuantMod 3 a b then .unsat else .unknown
  | .not (.ex (.ex (.ex (.ex (.eq a b))))) =>
    if checkFourQuantMod 2 a b || checkFourQuantMod 3 a b then .constSat else .unknown
  | _ => .unknown

private theorem verdictFourQuantMod_sound (φ : Formula 0) :
    (verdictFourQuantMod φ).Holds φ := by
  match φ with
  | .ex (.ex (.ex (.ex (.eq a b)))) =>
    simp only [verdictFourQuantMod]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x ⟨y1, y2, y3, y4, heq⟩
      rcases h with h2 | h3
      · exact checkFourQuantMod_sound 2 a b h2 x y1 y2 y3 y4 heq
      · exact checkFourQuantMod_sound 3 a b h3 x y1 y2 y3 y4 heq
    · trivial
  | .not (.ex (.ex (.ex (.ex (.eq a b))))) =>
    simp only [verdictFourQuantMod]
    split
    · rename_i h; simp only [Bool.or_eq_true] at h
      intro x; constructor <;> intro _ ⟨y1, y2, y3, y4, heq⟩
      · rcases h with h2 | h3
        · exact checkFourQuantMod_sound 2 a b h2 0 y1 y2 y3 y4 heq
        · exact checkFourQuantMod_sound 3 a b h3 0 y1 y2 y3 y4 heq
      · rcases h with h2 | h3
        · exact checkFourQuantMod_sound 2 a b h2 x y1 y2 y3 y4 heq
        · exact checkFourQuantMod_sound 3 a b h3 x y1 y2 y3 y4 heq
    · trivial
  | .eq _ _ | .and _ _ | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .ex (.eq _ _) | .ex (.not _) | .ex (.and _ _)
  | .ex (.ex (.eq _ _)) | .ex (.ex (.not _)) | .ex (.ex (.and _ _))
  | .ex (.ex (.ex (.eq _ _))) | .ex (.ex (.ex (.not _))) | .ex (.ex (.ex (.and _ _)))
  | .ex (.ex (.ex (.ex (.not _)))) | .ex (.ex (.ex (.ex (.and _ _)))) | .ex (.ex (.ex (.ex (.ex _))))
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.eq _ _))) | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _)))
  | .not (.ex (.ex (.ex (.eq _ _)))) | .not (.ex (.ex (.ex (.not _)))) | .not (.ex (.ex (.ex (.and _ _))))
  | .not (.ex (.ex (.ex (.ex (.not _))))) | .not (.ex (.ex (.ex (.ex (.and _ _))))) | .not (.ex (.ex (.ex (.ex (.ex _))))) =>
    trivial

def fourQuantOvershootModDecider : Decider :=
  ⟨verdictFourQuantMod, verdictFourQuantMod_sound⟩

/-! ## 5. `∃y1. (x = t(y1) ∧ φ(x, y1))` Substitution Decider -/

/-- Lift a `Term 0` (free var `0`) to `Term d` (pointing at `var d`). -/
private def liftTerm0 (d : Nat) : Term 0 → Term d
  | .zero => .zero
  | .var _ => .var ⟨d, Nat.lt_succ_self d⟩
  | .succ t => .succ (liftTerm0 d t)
  | .add a b => .add (liftTerm0 d a) (liftTerm0 d b)
  | .mul a b => .mul (liftTerm0 d a) (liftTerm0 d b)

private theorem liftTerm0_eval (d : Nat) (t : Term 0) (env : Fin (d + 1) → Nat) :
    (liftTerm0 d t).eval env = t.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩) := by
  induction t with
  | zero => rfl
  | var i => rfl
  | succ t ih => simp [liftTerm0, Term.eval, ih]
  | add a b iha ihb => simp [liftTerm0, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [liftTerm0, Term.eval, iha, ihb]

/-- Check if a `Term 1` does NOT mention `x` (`var 1`), and convert it to a `Term 0` in `y1`. -/
private def term1ToY1Only : Term 1 → Option (Term 0)
  | .zero => some .zero
  | .var ⟨0, _⟩ => some (.var 0)
  | .var ⟨1, _⟩ => none
  | .succ t => (term1ToY1Only t).map .succ
  | .add a b => do
    let a' ← term1ToY1Only a
    let b' ← term1ToY1Only b
    some (.add a' b')
  | .mul a b => do
    let a' ← term1ToY1Only a
    let b' ← term1ToY1Only b
    some (.mul a' b')

private theorem term1ToY1Only_eval (t : Term 1) (t0 : Term 0)
    (h : term1ToY1Only t = some t0) (x y1 : Nat) :
    t.eval (extendEnv y1 (fun _ => x)) = t0.eval (fun _ => y1) := by
  induction t generalizing t0 with
  | zero => simp only [term1ToY1Only, Option.some.injEq] at h; subst h; rfl
  | var i =>
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => simp only [term1ToY1Only, Option.some.injEq] at h; subst h; rfl
    | 1 => simp [term1ToY1Only] at h
  | succ t ih =>
    simp only [term1ToY1Only, Option.map_eq_some_iff] at h
    rcases h with ⟨a, ha, rfl⟩
    simp [Term.eval, ih a ha]
  | add a b iha ihb =>
    simp only [term1ToY1Only, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp [Term.eval, iha a' ha, ihb b' hb]
  | mul a b iha ihb =>
    simp only [term1ToY1Only, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp [Term.eval, iha a' ha, ihb b' hb]

/-- Substitute `x` (`var (d + 1)`) := `t(y1)` into a `Term (d + 1)`, dropping `x` so `y1` becomes `var d`. -/
private def substXElimTerm (t : Term 0) : {d : Nat} → Term (d + 1) → Term d
  | _, .zero => .zero
  | d, .var i =>
    if h : i.val < d + 1 then .var ⟨i.val, h⟩
    else liftTerm0 d t
  | _, .succ u => .succ (substXElimTerm t u)
  | _, .add a b => .add (substXElimTerm t a) (substXElimTerm t b)
  | _, .mul a b => .mul (substXElimTerm t a) (substXElimTerm t b)

private theorem substXElimTerm_eval (t : Term 0) {d : Nat} (u : Term (d + 1))
    (env : Fin (d + 1) → Nat) (env' : Fin (d + 2) → Nat)
    (hagree : ∀ i : Fin (d + 1), env' ⟨i.val, by omega⟩ = env i)
    (hx : env' ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = t.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩)) :
    (substXElimTerm t u).eval env = u.eval env' := by
  induction u with
  | zero => simp [substXElimTerm, Term.eval]
  | var i =>
    simp only [substXElimTerm]
    split
    · rename_i hlt
      simp only [Term.eval]
      have := hagree ⟨i.val, hlt⟩
      simpa using this.symm
    · rename_i hge
      have hi_lt : i.val < d + 2 := i.isLt
      have hge' : ¬ (i.val < d + 1) := hge
      have hi : i = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
        apply Fin.ext; dsimp only; omega
      subst hi
      rw [liftTerm0_eval, ← hx]; rfl
  | succ u ih => simp [substXElimTerm, Term.eval, ih]
  | add a b iha ihb => simp [substXElimTerm, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXElimTerm, Term.eval, iha, ihb]

private def substXElimFormula (t : Term 0) : {d : Nat} → Formula (d + 1) → Formula d
  | _, .eq a b => .eq (substXElimTerm t a) (substXElimTerm t b)
  | _, .not f => .not (substXElimFormula t f)
  | _, .and a b => .and (substXElimFormula t a) (substXElimFormula t b)
  | _, .ex f => .ex (substXElimFormula t f)

private theorem substXElimFormula_eval (t : Term 0) : {d : Nat} → (f : Formula (d + 1)) →
    (env : Fin (d + 1) → Nat) → (env' : Fin (d + 2) → Nat) →
    (∀ i : Fin (d + 1), env' ⟨i.val, by omega⟩ = env i) →
    env' ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = t.eval (fun _ => env ⟨d, Nat.lt_succ_self d⟩) →
    ((substXElimFormula t f).eval env ↔ f.eval env')
  | _, .eq a b, env, env', hagree, hx => by
    simp only [substXElimFormula, Formula.eval,
      substXElimTerm_eval t a env env' hagree hx,
      substXElimTerm_eval t b env env' hagree hx]
  | _, .not f, env, env', hagree, hx => by
    simp only [substXElimFormula, Formula.eval, substXElimFormula_eval t f env env' hagree hx]
  | _, .and a b, env, env', hagree, hx => by
    simp only [substXElimFormula, Formula.eval,
      substXElimFormula_eval t a env env' hagree hx,
      substXElimFormula_eval t b env env' hagree hx]
  | d, .ex f, env, env', hagree, hx => by
    simp only [substXElimFormula, Formula.eval]
    constructor <;> intro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩
    · exact (substXElimFormula_eval t f (extendEnv w env) (extendEnv w env')
        (fun ⟨i, hi⟩ => by
          cases i with
          | zero => rfl
          | succ k => exact hagree ⟨k, by omega⟩)
        (by simpa [extendEnv] using hx)).mp hw
    · exact (substXElimFormula_eval t f (extendEnv w env) (extendEnv w env')
        (fun ⟨i, hi⟩ => by
          cases i with
          | zero => rfl
          | succ k => exact hagree ⟨k, by omega⟩)
        (by simpa [extendEnv] using hx)).mpr hw

/-- Extract `t(y1)` if `f` is `x = t(y1)` or `t(y1) = x` (at depth 1, `x = var 1`). -/
private def extractXEqTerm1 : Formula 1 → Option (Term 0)
  | .eq (.var ⟨1, _⟩) rhs => term1ToY1Only rhs
  | .eq lhs (.var ⟨1, _⟩) => term1ToY1Only lhs
  | _ => none

private theorem extractXEqTerm1_sound (f : Formula 1) (t : Term 0)
    (h : extractXEqTerm1 f = some t) (x y1 : Nat) :
    f.eval (extendEnv y1 (fun _ => x)) ↔ x = t.eval (fun _ => y1) := by
  match f with
  | .eq (.var ⟨1, _⟩) rhs =>
    simp only [extractXEqTerm1] at h
    simp only [Formula.eval, Term.eval, extendEnv, term1ToY1Only_eval rhs t h x y1]
  | .eq (.var ⟨0, _⟩) (.var ⟨1, _⟩) =>
    simp only [extractXEqTerm1] at h
    have he := term1ToY1Only_eval (.var ⟨0, by decide⟩) t h x y1
    simp only [Formula.eval]; rw [he]; simp only [Term.eval, extendEnv]; exact eq_comm
  | .eq .zero (.var ⟨1, _⟩) =>
    simp only [extractXEqTerm1] at h
    have he := term1ToY1Only_eval .zero t h x y1
    simp only [Formula.eval]; rw [he]; simp only [Term.eval, extendEnv]; exact eq_comm
  | .eq (.succ lhs) (.var ⟨1, _⟩) =>
    simp only [extractXEqTerm1] at h
    have he := term1ToY1Only_eval (.succ lhs) t h x y1
    simp only [Formula.eval]; rw [he]; simp only [Term.eval, extendEnv]; exact eq_comm
  | .eq (.add a b) (.var ⟨1, _⟩) =>
    simp only [extractXEqTerm1] at h
    have he := term1ToY1Only_eval (.add a b) t h x y1
    simp only [Formula.eval]; rw [he]; simp only [Term.eval, extendEnv]; exact eq_comm
  | .eq (.mul a b) (.var ⟨1, _⟩) =>
    simp only [extractXEqTerm1] at h
    have he := term1ToY1Only_eval (.mul a b) t h x y1
    simp only [Formula.eval]; rw [he]; simp only [Term.eval, extendEnv]; exact eq_comm
  | .eq .zero .zero | .eq .zero (.var ⟨0, _⟩) | .eq .zero (.succ _) | .eq .zero (.add _ _) | .eq .zero (.mul _ _)
  | .eq (.var ⟨0, _⟩) .zero | .eq (.var ⟨0, _⟩) (.var ⟨0, _⟩) | .eq (.var ⟨0, _⟩) (.succ _) | .eq (.var ⟨0, _⟩) (.add _ _) | .eq (.var ⟨0, _⟩) (.mul _ _)
  | .eq (.succ _) .zero | .eq (.succ _) (.var ⟨0, _⟩) | .eq (.succ _) (.succ _) | .eq (.succ _) (.add _ _) | .eq (.succ _) (.mul _ _)
  | .eq (.add _ _) .zero | .eq (.add _ _) (.var ⟨0, _⟩) | .eq (.add _ _) (.succ _) | .eq (.add _ _) (.add _ _) | .eq (.add _ _) (.mul _ _)
  | .eq (.mul _ _) .zero | .eq (.mul _ _) (.var ⟨0, _⟩) | .eq (.mul _ _) (.succ _) | .eq (.mul _ _) (.add _ _) | .eq (.mul _ _) (.mul _ _)
  | .not _ | .and _ _ | .ex _ =>
    simp [extractXEqTerm1] at h

/-- Lightweight fast sub-decider list used inside `exSubstXConjDecider` (no recursion). -/
private def subDecidersForSubst : List Decider :=
  [ pnfDecider, higherLinearElimDecider, bivDivRefuteDecider, bivModDecider, multiVarModDecider
  , polyQFDecider, polyPosDecider, exBivBoundDecider 0, notExAddBoundDecider 0
  , quadSandwichDecider, conicDiscDecider, qrFactorDecider, monotoneSandwichDecider
  , evalDecider 2 3 ]

private def runSubstXPair (negated : Bool) (eqF restF : Formula 1) : Verdict :=
  match extractXEqTerm1 eqF with
  | none => .unknown
  | some t =>
    let phi0 := substXElimFormula t restF
    let v := runPipeline subDecidersForSubst .both 0 phi0
    match v with
    | .unsat => if negated then .constSat else .unsat
    | .witness w => if negated then .unknown else .witness (t.eval (fun _ => w))
    | _ => .unknown

private theorem runSubstXPair_sound (negated : Bool) (eqF restF : Formula 1)
    (φ : Formula 0)
    (hiff : ∀ x, Sat φ x ↔
      if negated then ¬ ∃ y1, eqF.eval (extendEnv y1 (fun _ => x)) ∧ restF.eval (extendEnv y1 (fun _ => x))
      else ∃ y1, eqF.eval (extendEnv y1 (fun _ => x)) ∧ restF.eval (extendEnv y1 (fun _ => x))) :
    (runSubstXPair negated eqF restF).Holds φ := by
  unfold runSubstXPair
  cases hext : extractXEqTerm1 eqF with
  | none => dsimp only; trivial
  | some t =>
    dsimp only
    have hv : (runPipeline subDecidersForSubst .both 0 (substXElimFormula t restF)).Holds
        (substXElimFormula t restF) := runPipeline_sound subDecidersForSubst .both 0 _
    cases hrun : runPipeline subDecidersForSubst .both 0 (substXElimFormula t restF) with
    | unsat =>
      dsimp only
      rw [hrun] at hv
      have hno : ∀ x y1, ¬ (eqF.eval (extendEnv y1 (fun _ => x)) ∧ restF.eval (extendEnv y1 (fun _ => x))) := by
        intro x y1 ⟨heq, hrest⟩
        have hxt : x = t.eval (fun _ => y1) := (extractXEqTerm1_sound eqF t hext x y1).mp heq
        have hsub := (substXElimFormula_eval t restF (fun _ => y1) (extendEnv y1 (fun _ => x))
          (fun ⟨i, hi⟩ => by match i with | 0 => rfl) (by simpa [extendEnv] using hxt)).mpr hrest
        exact hv y1 hsub
      cases negated
      · intro x hsat
        rw [hiff x] at hsat
        rcases hsat with ⟨y1, h1, h2⟩
        exact hno x y1 ⟨h1, h2⟩
      · intro x; constructor <;> intro _
        · rw [hiff 0]; intro ⟨y1, h1, h2⟩; exact hno 0 y1 ⟨h1, h2⟩
        · rw [hiff x]; intro ⟨y1, h1, h2⟩; exact hno x y1 ⟨h1, h2⟩
    | witness w =>
      dsimp only
      rw [hrun] at hv
      cases negated
      · simp only [Bool.false_eq_true, ↓reduceIte, Verdict.Holds, Verdict.HoldsP]
        rw [hiff (t.eval (fun _ => w))]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨w, (extractXEqTerm1_sound eqF t hext _ w).mpr rfl, ?_⟩
        exact (substXElimFormula_eval t restF (fun _ => w)
          (extendEnv w (fun _ => t.eval (fun _ => w)))
          (fun ⟨i, hi⟩ => by match i with | 0 => rfl) rfl).mp hv
      · simp only [↓reduceIte, Verdict.Holds, Verdict.HoldsP]
    | unknown | constSat | allLe _ | notUnique _ => dsimp only; trivial

private def verdictExSubstXConj : Formula 0 → Verdict
  | .ex (.and a b) =>
    let v1 := runSubstXPair false a b
    match v1 with
    | .unknown => runSubstXPair false b a
    | _ => v1
  | .not (.ex (.and a b)) =>
    let v1 := runSubstXPair true a b
    match v1 with
    | .unknown => runSubstXPair true b a
    | _ => v1
  | _ => .unknown

private theorem verdictExSubstXConj_sound (φ : Formula 0) :
    (verdictExSubstXConj φ).Holds φ := by
  match φ with
  | .ex (.and a b) =>
    simp only [verdictExSubstXConj]
    have h1 := runSubstXPair_sound false a b (.ex (.and a b)) (fun x => by simp [Sat, Formula.eval])
    have h2 := runSubstXPair_sound false b a (.ex (.and a b)) (fun x => by
      simp [Sat, Formula.eval, and_comm])
    cases h : runSubstXPair false a b <;> simp only [h] at h1 ⊢ <;> assumption
  | .not (.ex (.and a b)) =>
    simp only [verdictExSubstXConj]
    have h1 := runSubstXPair_sound true a b (.not (.ex (.and a b))) (fun x => by simp [Sat, Formula.eval])
    have h2 := runSubstXPair_sound true b a (.not (.ex (.and a b))) (fun x => by
      simp [Sat, Formula.eval, and_comm])
    cases h : runSubstXPair true a b <;> simp only [h] at h1 ⊢ <;> assumption
  | .eq _ _ | .and _ _ | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .ex (.eq _ _) | .ex (.not _) | .ex (.ex _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.ex _)) =>
    trivial

def exSubstXConjDecider : Decider :=
  ⟨verdictExSubstXConj, verdictExSubstXConj_sound⟩

/-! ## Combined Size 15 Extra Decider List -/

def ds15Extra : List Decider :=
  [ qrFactorDecider
  , monotoneSandwichDecider
  , exForallExLinearDecider
  , fourQuantOvershootModDecider
  , exSubstXConjDecider ]

end RayoFOA
