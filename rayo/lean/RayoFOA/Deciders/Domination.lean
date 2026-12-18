import RayoFOA.Deciders.Standard

/-!
# Domination & Inner-Tautology `Verdict` Deciders + `standardDecidersV3`

Provides `Verdict`-producing deciders for:
- `innerExTautDecider`: inner existential tautology refutation (`.unsat`)
- `notExExDom2Decider`: `¬∃y1 y2. a = b` small-`x` witnesses via `eqBivUnsat2` (`.witness c`)
- `forallExDom2Decider`: `¬∃y1. ¬∃y2. a = b` small-`x` witnesses via linear `y2` (`.witness c`)
- `exForallEqBoundDecider`: `∃y1. ¬∃y2. ¬(a = b)` upper bound via `y2 ∈ {0, 1}` (`.allLe k`)
- `exNotExExDomDecider`: `∃y1. ¬∃y2 y3. a = b` small-`x` witnesses via `eqBivUnsat2` (`.witness cx`)

Defines `standardDecidersV3` extending `standardDecidersV2` in its own module so
`Small`, `Size9`, `Size10`, and `Size11` (pinned to `V2`) never need to recompile.
-/

namespace RayoFOA

/-! ## 1. `innerExTautDecider` -/

/-- `decideInnerExTaut` as a `Verdict` decider (`.unsat`). -/
def verdictInnerExTaut (φ : Formula 0) : Verdict :=
  if decideInnerExTaut φ then .unsat else .unknown

theorem verdictInnerExTaut_sound (φ : Formula 0) : (verdictInnerExTaut φ).Holds φ := by
  unfold verdictInnerExTaut
  split
  · rename_i h; exact decideInnerExTaut_sound φ h
  · trivial

def innerExTautDecider : Decider := ⟨verdictInnerExTaut, verdictInnerExTaut_sound⟩

/-! ## 2. Stronger Bivariate Unsat (`eqBivUnsat2'`) -/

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

private def eqBivUnsat2' (a b : Term 1) : Bool :=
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

private theorem eqBivUnsat2'_sound (a b : Term 1) (h : eqBivUnsat2' a b = true) (x y : Nat) :
    a.eval (extendEnv y (fun _ => x)) ≠ b.eval (extendEnv y (fun _ => x)) := by
  simp only [eqBivUnsat2', Bool.or_eq_true, Bool.and_eq_true] at h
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

/-! ## 3. `notExExDom2Decider` -/

/-- `¬∃y1 y2. a = b` small-`x` witness decider (`c ∈ {0, 1, 2, 3}`) via `eqBivUnsat2'`. -/
def verdictNotExExDom2 : Formula 0 → Verdict
  | .not (.ex (.ex (.eq a b))) =>
    if eqBivUnsat2' (a.substX2 0) (b.substX2 0) then .witness 0
    else if eqBivUnsat2' (a.substX2 1) (b.substX2 1) then .witness 1
    else if eqBivUnsat2' (a.substX2 2) (b.substX2 2) then .witness 2
    else if eqBivUnsat2' (a.substX2 3) (b.substX2 3) then .witness 3
    else .unknown
  | _ => .unknown

theorem verdictNotExExDom2_sound (φ : Formula 0) : (verdictNotExExDom2 φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq a b))) =>
    have satAt : ∀ c : Nat, eqBivUnsat2' (a.substX2 c) (b.substX2 c) = true →
        Sat (.not (.ex (.ex (.eq a b)))) c := by
      intro c hc
      rintro ⟨y1, y2, hy⟩
      have hne := eqBivUnsat2'_sound (a.substX2 c) (b.substX2 c) hc y1 y2
      rw [Term.eval_substX2, Term.eval_substX2] at hne
      exact hne hy
    simp only [verdictNotExExDom2]
    split; · exact satAt 0 ‹_›
    split; · exact satAt 1 ‹_›
    split; · exact satAt 2 ‹_›
    split; · exact satAt 3 ‹_›
    trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _))) =>
    trivial

def notExExDom2Decider : Decider := ⟨verdictNotExExDom2, verdictNotExExDom2_sound⟩

/-! ## 4. `forallExDom2Decider` -/

private def bivLinY1SatAllAux' : BivPoly → Bool
  | p0 :: p1 :: rest => (Poly.trim p1 == [-1]) && BivPoly.allZero rest && p0.allNonNegNat
  | _ => false

private theorem bivLinY1SatAllAux'_sound (d : BivPoly) (h : bivLinY1SatAllAux' d = true) (y1 : Nat) :
    ∃ y2 : Nat, BivPoly.eval d (y1 : Int) (y2 : Int) = 0 := by
  match d with
  | p0 :: p1 :: rest =>
    simp only [bivLinY1SatAllAux', Bool.and_eq_true, beq_iff_eq] at h
    have hnn := Poly.eval_nonneg_of_allNonNegNat p0 h.2 y1
    let y2 := (Poly.eval p0 (y1 : Int)).toNat
    have hy2 : (y2 : Int) = Poly.eval p0 (y1 : Int) := Int.toNat_of_nonneg hnn
    refine ⟨y2, ?_⟩
    have hp1 : Poly.eval p1 (y1 : Int) = -1 := by rw [← Poly.eval_trim, h.1.1]; simp [Poly.eval]
    have hrest := BivPoly.eval_allZero rest h.1.2 (y1 : Int) (y2 : Int)
    simp only [BivPoly.eval, hp1, hrest]; rw [hy2]; omega
  | [] | [_] => simp [bivLinY1SatAllAux'] at h

/-- `¬∃y1. ¬∃y2. a = b` small-`x` witness decider (`c ∈ {0, 1, 2}`). -/
def verdictForallExDom2 : Formula 0 → Verdict
  | .not (.ex (.not (.ex (.eq a b)))) =>
    let check (c : Nat) : Bool :=
      let pa := (a.substX2 c).toBivPoly
      let pb := (b.substX2 c).toBivPoly
      bivLinY1SatAllAux' (BivPoly.sub pa pb) || bivLinY1SatAllAux' (BivPoly.sub pb pa)
    if check 0 then .witness 0
    else if check 1 then .witness 1
    else if check 2 then .witness 2
    else .unknown
  | _ => .unknown

theorem verdictForallExDom2_sound (φ : Formula 0) : (verdictForallExDom2 φ).Holds φ := by
  match φ with
  | .not (.ex (.not (.ex (.eq a b)))) =>
    have satAt : ∀ c : Nat,
        (bivLinY1SatAllAux' (BivPoly.sub (a.substX2 c).toBivPoly (b.substX2 c).toBivPoly) ||
         bivLinY1SatAllAux' (BivPoly.sub (b.substX2 c).toBivPoly (a.substX2 c).toBivPoly)) = true →
        Sat (.not (.ex (.not (.ex (.eq a b))))) c := by
      intro c hc
      simp only [Bool.or_eq_true] at hc
      rintro ⟨y1, hy1⟩
      rcases hc with h1 | h2
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAllAux'_sound _ h1 y1
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
            Term.eval_substX2, Term.eval_substX2] at hy2
        exact hy1 ⟨y2, by simp only [Formula.eval]; omega⟩
      · obtain ⟨y2, hy2⟩ := bivLinY1SatAllAux'_sound _ h2 y1
        rw [BivPoly.eval_sub, Term.eval_toBivPoly, Term.eval_toBivPoly,
            Term.eval_substX2, Term.eval_substX2] at hy2
        exact hy1 ⟨y2, by simp only [Formula.eval]; omega⟩
    simp only [verdictForallExDom2]
    split; · exact satAt 0 ‹_›
    split; · exact satAt 1 ‹_›
    split; · exact satAt 2 ‹_›
    trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.and _ _)) | .not (.ex (.ex _))
  | .not (.ex (.not (.eq _ _))) | .not (.ex (.not (.not _))) | .not (.ex (.not (.and _ _)))
  | .not (.ex (.not (.ex (.not _)))) | .not (.ex (.not (.ex (.and _ _))))
  | .not (.ex (.not (.ex (.ex _)))) =>
    trivial

def forallExDom2Decider : Decider := ⟨verdictForallExDom2, verdictForallExDom2_sound⟩

/-! ## 5. `exForallEqBoundDecider` -/

/-- `∃y1. ¬(∃y2. ¬(a = b))` upper-bound decider via `y2 ∈ {0, 1}` + `y1 = 0 / y1 ≥ 1` split. -/
def verdictExForallEqBound (k : Nat) : Formula 0 → Verdict
  | .ex (.not (.ex (.not (.eq a b)))) =>
    let c : Int := ((k + 1 : Nat) : Int)
    let a0 := (a.substY2 .zero).toBivPoly.shiftXBy c
    let b0 := (b.substY2 .zero).toBivPoly.shiftXBy c
    let d0 := BivPoly.sub a0 b0; let nd0 := BivPoly.sub b0 a0
    let a1 := (a.substY2 (.succ .zero)).toBivPoly.shiftXBy c
    let b1 := (b.substY2 (.succ .zero)).toBivPoly.shiftXBy c
    let d1 := BivPoly.sub a1 b1; let nd1 := BivPoly.sub b1 a1
    let dd := BivPoly.sub d1 d0; let ndd := BivPoly.sub d0 d1
    if bivDiffUnsat' d0 nd0 || bivDiffUnsat' d1 nd1 || bivDiffUnsat' dd ndd ||
      ((bivAtZeroUnsat' d0 nd0 || bivAtZeroUnsat' d1 nd1) &&
       (bivDiffUnsat' d0.shiftY nd0.shiftY || bivDiffUnsat' d1.shiftY nd1.shiftY ||
        bivDiffUnsat' dd.shiftY ndd.shiftY)) then .allLe k else .unknown
  | _ => .unknown

theorem verdictExForallEqBound_sound (k : Nat) (φ : Formula 0) :
    (verdictExForallEqBound k φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.not (.eq a b)))) =>
    simp only [verdictExForallEqBound]
    split
    · rename_i h
      intro m hsat
      by_cases hle : m ≤ k
      · exact hle
      · exfalso
        have hgt : k < m := by omega
        let x' : Nat := m - (k + 1)
        have hmx : (x' : Int) + ((k + 1 : Nat) : Int) = (m : Int) := by omega
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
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
    · trivial
  | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.and _ _))) | .ex (.not (.ex (.ex _)))
  | .ex (.not (.ex (.not (.not _)))) | .ex (.not (.ex (.not (.and _ _))))
  | .ex (.not (.ex (.not (.ex _)))) =>
    trivial

def exForallEqBoundDecider (k : Nat) : Decider :=
  ⟨verdictExForallEqBound k, verdictExForallEqBound_sound k⟩

/-! ## 6. `exNotExExDomDecider` -/

private def substXY1' (cx cy1 : Nat) : Term 3 → Term 1
  | .zero => .zero
  | .var ⟨0, _⟩ => .var 0
  | .var ⟨1, _⟩ => .var 1
  | .var ⟨2, _⟩ => Term.numeralAt 1 cy1
  | .var ⟨3, _⟩ => Term.numeralAt 1 cx
  | .succ t => .succ (substXY1' cx cy1 t)
  | .add a b => .add (substXY1' cx cy1 a) (substXY1' cx cy1 b)
  | .mul a b => .mul (substXY1' cx cy1 a) (substXY1' cx cy1 b)

private theorem eval_substXY1' (cx cy1 : Nat) (t : Term 3) (y2 y3 : Nat) :
    (substXY1' cx cy1 t).eval (extendEnv y3 (fun _ => y2)) =
    t.eval (extendEnv y3 (extendEnv y2 (extendEnv cy1 (fun _ => cx)))) := by
  induction t with
  | zero => rfl
  | var i =>
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => simp [substXY1', Term.eval_numeralAt, Term.eval, extendEnv]
    | 3, _ => simp [substXY1', Term.eval_numeralAt, Term.eval, extendEnv]
  | succ s ih => simp [substXY1', Term.eval, ih]
  | add a b iha ihb => simp [substXY1', Term.eval, iha, ihb]
  | mul a b iha ihb => simp [substXY1', Term.eval, iha, ihb]

private def smallPairs' : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]

/-- `∃y1. ¬(∃y2. ∃y3. a = b)` small-`x` witness decider. -/
def verdictExNotExExDom : Formula 0 → Verdict
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    match smallPairs'.find? fun (cx, cy1) =>
        eqBivUnsat2' (substXY1' cx cy1 a) (substXY1' cx cy1 b) with
    | some (cx, _) => .witness cx
    | none => .unknown
  | _ => .unknown

theorem verdictExNotExExDom_sound (φ : Formula 0) : (verdictExNotExExDom φ).Holds φ := by
  match φ with
  | .ex (.not (.ex (.ex (.eq a b)))) =>
    simp only [verdictExNotExExDom]
    cases hfind : smallPairs'.find? (fun p => eqBivUnsat2' (substXY1' p.1 p.2 a) (substXY1' p.1 p.2 b)) with
    | none => trivial
    | some p =>
      rcases p with ⟨cx, cy1⟩
      have hsat := List.find?_some hfind
      dsimp only at hsat
      refine ⟨cy1, ?_⟩
      rintro ⟨y2, y3, hy⟩
      have hne := eqBivUnsat2'_sound (substXY1' cx cy1 a) (substXY1' cx cy1 b) hsat y2 y3
      rw [eval_substXY1', eval_substXY1'] at hne
      exact hne hy
  | .eq _ _ | .not _ | .and _ _ | .ex (.eq _ _) | .ex (.and _ _) | .ex (.ex _)
  | .ex (.not (.eq _ _)) | .ex (.not (.not _)) | .ex (.not (.and _ _))
  | .ex (.not (.ex (.eq _ _))) | .ex (.not (.ex (.not _))) | .ex (.not (.ex (.and _ _)))
  | .ex (.not (.ex (.ex (.not _)))) | .ex (.not (.ex (.ex (.and _ _))))
  | .ex (.not (.ex (.ex (.ex _)))) =>
    trivial

def exNotExExDomDecider : Decider := ⟨verdictExNotExExDom, verdictExNotExExDom_sound⟩

/-! ## 7. `standardDecidersV3` -/

/-- V3 standard pipeline: adds `innerExTautDecider`, `notExExDom2Decider`,
    `forallExDom2Decider`, `exForallEqBoundDecider`, and `exNotExExDomDecider`
    before `evalExactDecider`. -/
def standardDecidersV3 (exBound k : Nat) : List Decider :=
  [ freeVarDecider
  , evalDecider 2 3
  , polyQFDecider
  , pnfDecider
  , univInstDecider
  , innerExTautDecider
  , conjDecider k
  , diophDecider k
  , unitSuccDecider
  , bivModDecider
  , multiVarModDecider
  , notExAddBoundDecider k
  , exBivBoundDecider k
  , higherDecider
  , higherExtDecider
  , forallExUnsatDecider
  , forallExBoundDecider k
  , exNotExDecider
  , notExExDom2Decider
  , forallExDom2Decider
  , exForallEqBoundDecider k
  , exNotExExDomDecider
  , polyPosDecider
  , evalDecider exBound k
  , evalExactDecider 3 12 k
  ]

end RayoFOA
