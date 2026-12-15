import RayoFOA.Defs
import RayoFOA.Enum
import RayoFOA.PrunedEnum
import RayoFOA.PrunedEnum2Sound
import RayoFOA.Deciders.FreeVar
import RayoFOA.Deciders.Eval
import RayoFOA.Deciders.PolyQF
import RayoFOA.Deciders.PNF
import RayoFOA.Deciders.Diophantine
import RayoFOA.Deciders.Higher
import RayoFOA.Deciders.Decider13

/-!
# `Mayo_FOA(n)` — Minimum-Solution Rayo's Function for FOA

Like `Rayo_FOA(n)`, except a formula may have multiple solutions and we take the
*minimum* `k ∈ Nat` satisfying it (`MinSol φ k`).

Because any single witness `w ≤ k` with `Sat φ w` immediately implies
`MinSol φ m → m ≤ w ≤ k`, bounding `Mayo_FOA` only requires:
1. Finding a single witness `w ≤ k` (via `evalFormula` / `anyTrueUpTo`), OR
2. Proving `φ` is unsatisfiable (e.g. via `PNF.isAlwaysFalse`), OR
3. Proving `φ` is always true (so `Sat φ 0`, hence `m = 0 ≤ k`).
-/

namespace RayoFOA

/-- `MinSol φ k` means `k` is the minimum natural number satisfying `φ`. -/
def MinSol (φ : Formula 0) (k : Nat) : Prop :=
  Sat φ k ∧ ∀ m : Nat, Sat φ m → k ≤ m

/-- `IsMayoFOA n k` means `k = Mayo_FOA(n)`: some size-`n` formula has minimum
    solution `k`, and no size-`n` formula has minimum solution `m > k`. -/
def IsMayoFOA (n k : Nat) : Prop :=
  (∃ φ : Formula 0, φ.size = n ∧ MinSol φ k) ∧
  (∀ φ : Formula 0, φ.size = n → ∀ m : Nat, MinSol φ m → m ≤ k)

theorem UniqueSol.toMinSol {φ : Formula 0} {k : Nat} (h : UniqueSol φ k) : MinSol φ k :=
  ⟨h.1, fun m hm => Nat.le_of_eq (h.2 m hm).symm⟩

theorem minSol_of_equiv {φ ψ : Formula 0} {k : Nat}
    (heq : ∀ m : Nat, Sat φ m ↔ Sat ψ m) (h : MinSol φ k) : MinSol ψ k :=
  ⟨(heq k).mp h.1, fun m hm => h.2 m ((heq m).mpr hm)⟩

/-- If `φ` does not use the free variable `x`, any `MinSol φ m` must be `0`. -/
theorem minSol_no_free_var {φ : Formula 0} (hfree : φ.usesFreeVar = false)
    {m : Nat} (hm : MinSol φ m) : m = 0 := by
  have hagree : AgreeBound (fun _ : Fin 1 => m) (fun _ : Fin 1 => 0) := by
    intro i hi; exfalso; omega
  have h0 : Sat φ 0 := (Formula.eval_iff_of_not_usesFreeVar φ hagree hfree).mp hm.1
  have hle := hm.2 0 h0
  omega

/-! ## Core `Mayo` decider -/

/-- Check if `evalFormula exBound (fun _ => w) φ = .ttrue` for some `w ≤ k`. -/
def hasWitnessLe (exBound k : Nat) (φ : Formula 0) : Bool :=
  anyTrueUpTo (fun w => evalFormula exBound (fun _ => w) φ) k

theorem hasWitnessLe_sound (exBound k : Nat) (φ : Formula 0)
    (h : hasWitnessLe exBound k φ = true) : ∃ w ≤ k, Sat φ w := by
  rcases anyTrueUpTo_sound (fun w => evalFormula exBound (fun _ => w) φ) k h with ⟨w, hwle, hwt⟩
  exact ⟨w, hwle, evalFormula_ttrue hwt⟩

/-- Check if `φ` is always false, or always true at some `x ∈ {0..min k 5}`. -/
def decideMayoPNF (k : Nat) (φ : Formula 0) : Bool :=
  let p := φ.toPNF
  p.isAlwaysFalse ||
  (p.substX 0).isAlwaysTrue ||
  (k ≥ 1 && (p.substX 1).isAlwaysTrue) ||
  (k ≥ 2 && (p.substX 2).isAlwaysTrue) ||
  (k ≥ 3 && (p.substX 3).isAlwaysTrue) ||
  (k ≥ 4 && (p.substX 4).isAlwaysTrue) ||
  (k ≥ 5 && (p.substX 5).isAlwaysTrue)

theorem decideMayoPNF_sound (k : Nat) (φ : Formula 0) (h : decideMayoPNF k φ = true) :
    ∀ m : Nat, MinSol φ m → m ≤ k := by
  intro m hm
  have satAt : ∀ w : Nat, w ≤ k → (φ.toPNF.substX w).isAlwaysTrue = true → m ≤ k := by
    intro w hwk ht
    have hw : Sat φ w := (φ.eval_toPNF (fun _ => w)).mp
      ((PNF.eval_substX w φ.toPNF (fun _ => w) rfl).mp (PNF.eval_of_isAlwaysTrue _ ht (fun _ => w)))
    have := hm.2 w hw; omega
  unfold decideMayoPNF at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((hf | ht0) | ⟨hk1, ht1⟩) | ⟨hk2, ht2⟩) | ⟨hk3, ht3⟩) | ⟨hk4, ht4⟩) | ⟨hk5, ht5⟩
  · exfalso
    exact PNF.not_eval_of_isAlwaysFalse φ.toPNF hf (fun _ => m) ((φ.eval_toPNF (fun _ => m)).mpr hm.1)
  · exact satAt 0 (Nat.zero_le k) ht0
  · exact satAt 1 hk1 ht1
  · exact satAt 2 hk2 ht2
  · exact satAt 3 hk3 ht3
  · exact satAt 4 hk4 ht4
  · exact satAt 5 hk5 ht5

/-- Check if an existential chain over `a = b` is unsat via parity mismatch or strict `ltTerm`. -/
def checkExEqUnsat : {d : Nat} → PNF d → Bool
  | _, .ex body => checkExEqUnsat body
  | _, .qf (.eq a b) =>
    (match a.parity, b.parity with
     | some pa, some pb => pa != pb
     | _, _ => false) ||
    Term.ltTerm a b || Term.ltTerm b a
  | _, _ => false

theorem checkExEqUnsat_sound {d : Nat} (p : PNF d) (h : checkExEqUnsat p = true)
    (env : Fin (d + 1) → Nat) : ¬ p.eval env := by
  induction p with
  | ex body ih =>
    rintro ⟨v, hv⟩; exact ih h (extendEnv v env) hv
  | all _ => simp [checkExEqUnsat] at h
  | qf q =>
    cases q with
    | eq a b =>
      simp only [checkExEqUnsat, Bool.or_eq_true] at h
      intro heq; simp only [PNF.eval, QF.eval] at heq
      rcases h with (hpar | hlt1) | hlt2
      · cases hpa : a.parity with
        | none => rw [hpa] at hpar; simp at hpar
        | some pa =>
          cases hpb : b.parity with
          | none => rw [hpa, hpb] at hpar; simp at hpar
          | some pb =>
            rw [hpa, hpb] at hpar
            have ha := Term.eval_parity a pa hpa env
            have hb := Term.eval_parity b pb hpb env
            rw [heq] at ha
            cases pa <;> cases pb <;> simp at hpar ha hb <;> omega
      · have := Term.ltTerm_sound a b hlt1 env; omega
      · have := Term.ltTerm_sound b a hlt2 env; omega
    | _ => simp [checkExEqUnsat] at h

/-- Check Diophantine / EPNF unsat or small-witness conditions sound for `MinSol`. -/
def decideMayoDioph (k : Nat) (φ : Formula 0) : Bool :=
  match φ.toEPNF with
  | .ex false p =>
    checkExEqUnsat p || (checkExEqOne p).1 || (checkExSuccEq p).1
  | .ex true p =>
    checkExEqUnsat p || (checkExEqOne p).1 || (checkExSuccEq p).1 ||
    match p with
    | .qf (.eq a b) =>
      ex1UnsatAtPoly 0 a b ||
      (k ≥ 1 && ex1UnsatAtPoly 1 a b) ||
      (k ≥ 2 && ex1UnsatAtPoly 2 a b) ||
      (k ≥ 3 && ex1UnsatAtPoly 3 a b) ||
      (k ≥ 4 && ex1UnsatAtPoly 4 a b) ||
      (k ≥ 5 && ex1UnsatAtPoly 5 a b) ||
      ex1ShiftSatAbove0 a b
    | .qf (.neq a b) =>
      twoPointRefutesEq a b
    | _ => false
  | _ => false

theorem decideMayoDioph_sound (k : Nat) (φ : Formula 0) (h : decideMayoDioph k φ = true) :
    ∀ m : Nat, MinSol φ m → m ≤ k := by
  intro m hm
  have hm_epnf : ∀ n, φ.toEPNF.eval n ↔ Sat φ n := fun n => φ.eval_toEPNF n
  have helperUnsat : ∀ (neg : Bool) (p : PNF 1), φ.toEPNF = .ex neg p →
      (∀ env, ¬ p.eval env) → m ≤ k := by
    intro neg p he hnot
    cases neg with
    | false =>
      exfalso; have hsat := (hm_epnf m).mpr hm.1; rw [he] at hsat
      rcases hsat with ⟨v, hv⟩; exact hnot (extendEnv v (fun _ => m)) hv
    | true =>
      have h0 : Sat φ 0 := (hm_epnf 0).mp (by rw [he]; rintro ⟨v, hv⟩; exact hnot (extendEnv v (fun _ => 0)) hv)
      have := hm.2 0 h0; omega
  unfold decideMayoDioph at h
  cases he : φ.toEPNF with
  | qf _ => rw [he] at h; simp at h
  | ex neg p =>
    rw [he] at h
    cases neg with
    | false =>
      simp only [Bool.or_eq_true] at h
      rcases h with (h1 | h2) | h3
      · exact helperUnsat false p he (checkExEqUnsat_sound p h1)
      · exact helperUnsat false p he (checkExEqOne_unsat p h2)
      · exact helperUnsat false p he (checkExSuccEq_unsat p h3)
    | true =>
      simp only [Bool.or_eq_true] at h
      rcases h with ((h1 | h2) | h3) | h4
      · exact helperUnsat true p he (checkExEqUnsat_sound p h1)
      · exact helperUnsat true p he (checkExEqOne_unsat p h2)
      · exact helperUnsat true p he (checkExSuccEq_unsat p h3)
      · cases p with
        | qf q =>
          cases q with
          | eq a b =>
            have satAt : ∀ w : Nat, w ≤ k → ex1UnsatAtPoly w a b = true → m ≤ k := by
              intro w hwk hu
              have hsw : Sat φ w := (hm_epnf w).mp (by rw [he]; exact ex1UnsatAtPoly_sound w a b hu)
              have := hm.2 w hsw; omega
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h4
            rcases h4 with (((((h0 | ⟨hk1, h1⟩) | ⟨hk2, h2⟩) | ⟨hk3, h3⟩) | ⟨hk4, h4'⟩) | ⟨hk5, h5⟩) | hsh
            · exact satAt 0 (Nat.zero_le k) h0
            · exact satAt 1 hk1 h1
            · exact satAt 2 hk2 h2
            · exact satAt 3 hk3 h3
            · exact satAt 4 hk4 h4'
            · exact satAt 5 hk5 h5
            · cases m with
              | zero => exact Nat.zero_le k
              | succ m' =>
                exfalso
                have hsat := (hm_epnf (m' + 1)).mpr hm.1
                rw [he] at hsat
                exact hsat (ex1ShiftSatAbove0_sound a b hsh m')
          | neq a b =>
            cases m with
            | zero => exact Nat.zero_le k
            | succ m' =>
              exfalso
              have hsat := (hm_epnf (m' + 1)).mpr hm.1
              rw [he] at hsat
              have hall : ∀ y : Nat, a.eval (extendEnv y (envShiftX1 (fun _ => m'))) =
                  b.eval (extendEnv y (envShiftX1 (fun _ => m'))) := by
                intro y
                have hshift : envShiftX1 (fun _ : Fin 1 => m') = (fun _ : Fin 1 => m' + 1) := by
                  funext i; rcases i with ⟨iv, hiv⟩; match iv with | 0 => rfl | iv' + 1 => omega
                rw [hshift]
                by_cases heq : a.eval (extendEnv y (fun _ => m' + 1)) = b.eval (extendEnv y (fun _ => m' + 1))
                · exact heq
                · exact False.elim (hsat ⟨y, heq⟩)
              exact twoPointRefutesEq_sound a b h4 (fun _ => m') hall
          | _ => simp at h4
        | _ => simp at h4

/-- Combined fast `Mayo` decider:
    1. No free variable → `m = 0 ≤ k`
    2. Single witness `w ≤ k` found by `evalFormula` → `m ≤ w ≤ k`
    3. `decideQFUnsat` → unsat
    4. `PNF.isAlwaysFalse` or `PNF.isAlwaysTrue` at `x = 0, 1, 2`
    5. `decideMayoDioph` (`ex1UnsatAtPoly` at `x = 0, 1, 2` and `twoPointRefutesEq`) -/
def decideMayo (exBound k : Nat) (φ : Formula 0) : Bool :=
  !φ.usesFreeVar || hasWitnessLe exBound k φ || decideQFUnsat φ ||
  decideMayoPNF k φ || decideMayoDioph k φ

theorem decideMayo_sound (exBound k : Nat) (φ : Formula 0) (h : decideMayo exBound k φ = true) :
    ∀ m : Nat, MinSol φ m → m ≤ k := by
  intro m hm
  unfold decideMayo at h
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (((hfree | hw) | hqf) | hpnf) | hdioph
  · have := minSol_no_free_var hfree hm; omega
  · rcases hasWitnessLe_sound exBound k φ hw with ⟨w, hwk, hsat⟩
    have hmw := hm.2 w hsat
    omega
  · exact False.elim (decideQFUnsat_sound φ hqf m hm.1)
  · exact decideMayoPNF_sound k φ hpnf m hm
  · exact decideMayoDioph_sound k φ hdioph m hm

/-- Driver theorem for `IsMayoFOA n k` using `enumFormulas`. -/
theorem isMayoFOA_of_enum (n k exBound : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : MinSol champ k)
    (h_all : (enumFormulas 0 n).all (decideMayo exBound k) = true) :
    IsMayoFOA n k := by
  refine ⟨⟨champ, h_size, h_champ⟩, ?_⟩
  intro φ hφsz m hm
  have hmem : φ ∈ enumFormulas 0 n := by rw [← hφsz]; exact mem_enumFormulas φ
  have hdec : decideMayo exBound k φ = true := List.all_eq_true.mp h_all φ hmem
  exact decideMayo_sound exBound k φ hdec m hm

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

/-- Holdouts of `enumPrunedFormulas 0 n` under `decideMayo exBound k`. -/
def holdoutsMayo (exBound k : Nat) (l : List (Formula 0)) : List (Formula 0) :=
  l.filter (fun f => !decideMayo exBound k f)

/-- Driver theorem for `IsMayoFOA n k` using `enumPrunedFormulas` + holdouts. -/
theorem isMayoFOA_of_pruned (n k exBound : Nat) (champ : Formula 0)
    (h_size : champ.size = n) (h_champ : MinSol champ k)
    (h_prev : ∀ s < n, ∀ φ : Formula 0, φ.size = s → ∀ m, MinSol φ m → m ≤ k)
    (h_holdouts : ∀ φ ∈ holdoutsMayo exBound k (enumPrunedFormulas 0 n), ∀ m, MinSol φ m → m ≤ k) :
    IsMayoFOA n k := by
  refine ⟨⟨champ, h_size, h_champ⟩, ?_⟩
  intro φ hφsz m hm
  rcases enumPrunedExact_step_mayo n φ hφsz m hm with ⟨s', hs', ψ, hψsz, hψmin⟩ | ⟨ψ, hψmem, hψmin⟩
  · exact h_prev s' hs' ψ hψsz m hψmin
  · cases hd : decideMayo exBound k ψ with
    | true => exact decideMayo_sound exBound k ψ hd m hψmin
    | false =>
      have hho : ψ ∈ holdoutsMayo exBound k (enumPrunedFormulas 0 n) := by
        simp only [holdoutsMayo, List.mem_filter]; exact ⟨hψmem, by simp [hd]⟩
      exact h_holdouts ψ hho m hψmin

end RayoFOA
