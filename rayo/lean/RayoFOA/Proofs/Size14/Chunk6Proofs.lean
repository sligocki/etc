import RayoFOA.Proofs.Size14.Chunk6

/-!
# Size 14 Chunk 6 Proofs: `ex(and)` (70/70 holdouts proven, 0 `sorry`)
-/

namespace RayoFOA

private theorem no_sq_eq_mul_succ {a b : Nat} (ha : a ≠ 0) (h : a * a = b * (a + 1)) : False := by
  have h1 : (a + 1) ∣ a * a := ⟨b, by rw [h, Nat.mul_comm]⟩
  have h2 : (a + 1) ∣ a * a + a := ⟨a, by rw [Nat.add_mul, Nat.one_mul]⟩
  have h3 : (a + 1) ∣ a := (Nat.dvd_add_right h1).mp h2
  have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h3
  omega

private theorem no_sq_eq_consec {a b : Nat} (hb : b ≠ 0) (h : a * a = b * (b + 1)) : False := by
  by_cases hle : a ≤ b
  · have h1 := Nat.mul_le_mul hle hle
    have h2 : b * b < b * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    omega
  · have hge : b + 1 ≤ a := by omega
    have h1 := Nat.mul_le_mul hge hge
    have h2 : b * (b + 1) < (b + 1) * (b + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega

private theorem no_succ_eq_sq_mul {a b : Nat} (h : a + 1 = b * (b * a)) : False := by
  match b with
  | 0 => simp at h
  | 1 => simp at h
  | k + 2 =>
    match a with
    | 0 => simp at h
    | m + 1 =>
      have h1 : 2 * (2 * (m + 1)) ≤ (k + 2) * ((k + 2) * (m + 1)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.le_refl _))
      omega

private theorem no_sq_eq_2x_plus_1 {a : Nat} (h : a * a = a + a + 1) : False := by
  match a with
  | 0 | 1 | 2 => omega
  | k + 3 =>
    have := Nat.mul_le_mul (show 3 ≤ k + 3 by omega) (Nat.le_refl (k + 3))
    omega

theorem s14_exAnd_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 4))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exAnd_4_eq] at h
  simp only [s14_exAnd_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · -- [0] `y1=x+1 ∧ y1=y2*(y2*x)`
    refine bound14_of_unsat fun x ⟨y1, hy1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    exact no_succ_eq_sq_mul (hy1.symm.trans h2)
  · -- [1] `y1=x+1 ∧ y1=x*(y2*y2)`
    refine bound14_of_unsat fun x ⟨y1, hy1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    exact no_succ_eq_sq_mul (show x + 1 = y2 * (y2 * x) by rw [← hy1, h2]; ac_rfl)
  · -- [2] `x=y1+1 ∧ x=y2*(y2*y1)`
    refine bound14_of_unsat fun x ⟨y1, hy1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    exact no_succ_eq_sq_mul (hy1.symm.trans h2)
  · -- [3] `x=y1+1 ∧ x=y1*(y2*y2)`
    refine bound14_of_unsat fun x ⟨y1, hy1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    exact no_succ_eq_sq_mul (show y1 + 1 = y2 * (y2 * y1) by rw [← hy1, h2]; ac_rfl)
  · -- [4] `0≠y1 ∧ y1²=x*(y1+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    exact no_sq_eq_mul_succ (Ne.symm hne) h2
  · -- [5] `0≠y1 ∧ y1²=x*(x+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    cases x with
    | zero => simp at h2; exact hne ((Nat.mul_eq_zero.mp h2).elim id id).symm
    | succ k => exact no_sq_eq_consec (Nat.succ_ne_zero k) h2
  · -- [6] `0≠y1 ∧ x²=y1²+1`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    by_cases hle : x ≤ y1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : y1 + 1 ≤ x := by omega
      have := Nat.mul_le_mul hge hge
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at this; omega
  · -- [7] `0≠y1 ∧ x²=y1*x+1`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    match x with
    | 0 => omega
    | 1 => have : x = 0 := by omega
           subst this; omega
    | k + 2 =>
      have hdvd : (k + 2) ∣ 1 := by
        have h1 : (k + 2) ∣ (k + 2) * (k + 2) := ⟨k + 2, rfl⟩
        have h2' : (k + 2) ∣ y1 * (k + 2) := ⟨y1, Nat.mul_comm _ _⟩
        rw [h2] at h1
        exact (Nat.dvd_add_right h2').mp h1
      have := Nat.le_of_dvd (by omega) hdvd; omega
  · -- [8] `0≠y1 ∧ x²=y1*(y1+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    exact no_sq_eq_consec (Ne.symm hne) h2
  · -- [9] `0≠y1 ∧ x²=y1*(x+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    cases x with
    | zero => simp at h2; exact hne h2
    | succ k => exact no_sq_eq_mul_succ (Nat.succ_ne_zero k) h2
  · -- [10] `0≠y1 ∧ (0=x ∧ x=y1+1)`
    exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- [11] `0≠y1 ∧ (y1=x ∧ y1=x+1)`
    exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- [12] `0≠y1 ∧ (y1=x ∧ x=y1+1)`
    exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- [13] `y1≠x ∧ y1²=2*y1+1`
    refine bound14_of_unsat fun _ ⟨_, _, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h2
    exact no_sq_eq_2x_plus_1 h2
  · -- [14] `y1≠x ∧ y1²=x*(y1+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    cases y1 with
    | zero => simp at h2; exact hne h2
    | succ k => exact no_sq_eq_mul_succ (Nat.succ_ne_zero k) h2
  · -- [15] `y1≠x ∧ y1²=x*(x+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    cases x with
    | zero => simp at h2; exact hne ((Nat.mul_eq_zero.mp h2).elim id id)
    | succ k => exact no_sq_eq_consec (Nat.succ_ne_zero k) h2
  · -- [16] `y1≠x ∧ x²=y1*(y1+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    cases y1 with
    | zero => simp at h2; exact hne ((Nat.mul_eq_zero.mp h2).elim id id).symm
    | succ k => exact no_sq_eq_consec (Nat.succ_ne_zero k) h2
  · -- [17] `y1≠x ∧ x²=y1*(x+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    cases x with
    | zero => simp at h2; exact hne h2.symm
    | succ k => exact no_sq_eq_mul_succ (Nat.succ_ne_zero k) h2
  · -- [18] `y1≠x ∧ ¬∃y2. y2+1=y1+x`
    refine bound14_of_unsat fun x ⟨y1, hne, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne hno
    cases h : y1 + x with
    | zero => omega
    | succ k => exact hno ⟨k, h.symm⟩
  · -- [19] `y1≠x ∧ ¬∃y2. y1+1=y2+y1`
    refine bound14_of_unsat fun _ ⟨y1, _, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hno
    exact hno ⟨1, by omega⟩
  · -- [20] `y1≠x ∧ ¬∃y2. y1≠y2*x`
    refine bound14_of_unsat fun x ⟨y1, hne, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne hno
    have h1 : ¬(y1 ≠ 1 * x) := fun hc => hno ⟨1, hc⟩
    omega
  · -- [21] `y1≠x ∧ ¬∃y2. x≠y2*y1`
    refine bound14_of_unsat fun x ⟨y1, hne, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne hno
    have h1 : ¬(x ≠ 1 * y1) := fun hc => hno ⟨1, hc⟩
    omega
  · -- [22] `y1≠x ∧ ∃y2. y1=y2+4` -> witness `x = 0`
    exact bound14_of_witness 0 (by omega) ⟨4, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨by omega, 0, rfl⟩⟩
  · -- [23] `y1≠x ∧ ∃y2. y2+y1=y2+x`
    exact bound14_of_unsat fun _ ⟨_, hne, ⟨_, heq⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne heq; omega
  · -- [24]..[32] trivial UNSAT
    exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound14_of_unsat fun _ ⟨_, _, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound14_of_unsat fun _ ⟨_, hne, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne h1; exact hne h1
  · exact bound14_of_unsat fun _ ⟨_, hne, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne h1; exact hne h1
  · exact bound14_of_unsat fun _ ⟨_, hne, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne h1; exact hne h1
  · exact bound14_of_unsat fun _ ⟨_, hne, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne h1; exact hne h1
  · exact bound14_of_unsat fun _ ⟨_, hne, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne h1; exact hne h1
  · exact bound14_of_unsat fun _ ⟨_, hne, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hne h1; exact hne h1

theorem s14_exAnd_5_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 5))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exAnd_5_eq] at h
  simp only [s14_exAnd_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · -- [0] `0=y1*x ∧ y2+1=y1*x`
    exact bound14_of_unsat fun _ ⟨_, h1, ⟨_, h2⟩⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · -- [1] `y1=x+2 ∧ y1+1=y2*y1`
    refine bound14_of_unsat fun x ⟨y1, hy1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    match y2 with
    | 0 | 1 => omega
    | k + 2 =>
      have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (Nat.le_refl y1); omega
  · -- [2] `y1=x² ∧ ¬∃y2. x=y2+y1` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ⟨4, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, fun ⟨y2, h⟩ => by omega⟩⟩
  · -- [3] `y1=x² ∧ ¬∃y2. x=y2*y1` -> witness `x = 2`
    refine bound14_of_witness 2 (by omega) ⟨4, by simp only [Formula.eval, Term.eval, extendEnv]; exact ⟨trivial, fun ⟨y2, h⟩ => by omega⟩⟩
  · -- [4] `y1=x² ∧ y2+1=y2*y1`
    refine bound14_of_unsat fun x ⟨y1, hy1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    match y2 with
    | 0 => omega
    | 1 =>
      have : x * x = 2 := by omega
      match x with
      | 0 | 1 => omega
      | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
    | k + 2 =>
      match y1 with
      | 0 | 1 => omega
      | m + 2 => have := Nat.mul_le_mul (Nat.le_refl (k + 2)) (show 2 ≤ m + 2 by omega); omega
  · -- [5] `x=y1+y1 ∧ ¬∃y2. x=y2*y1`
    refine bound14_of_unsat fun x ⟨y1, hy1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hno
    exact hno ⟨2, by omega⟩
  · -- [6] `x=y1² ∧ ¬∃y2. x=y2+y1`
    refine bound14_of_unsat fun x ⟨y1, hy1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hno
    cases y1 with
    | zero => exact hno ⟨0, by omega⟩
    | succ k => exact hno ⟨k * (k + 1), by rw [hy1, Nat.add_mul, Nat.one_mul, Nat.add_comm]⟩
  · -- [7] `x=y1*x ∧ ¬∃y2. x=y2*y1`
    refine bound14_of_unsat fun x ⟨y1, hy1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 hno
    exact hno ⟨x, by rw [Nat.mul_comm, ← hy1]⟩
  · -- [8] `y1≠1 ∧ x+1=y1*(x+1)`
    refine bound14_of_unsat fun x ⟨y1, hne, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hne h2
    match y1 with
    | 0 => omega
    | 1 => exact hne rfl
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (Nat.le_refl (x + 1)); omega
  · -- [9] `∃y2.y1=y2+1 ∧ y1=y1*(x+x)`
    refine bound14_of_unsat fun x ⟨y1, ⟨y2, hy1⟩, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    cases x with
    | zero => simp at h2; omega
    | succ k => have := Nat.mul_le_mul (Nat.le_refl y1) (show 2 ≤ k + 1 + (k + 1) by omega); omega
  · -- [10] `∃y2.y1=y2+1 ∧ y1=x*(y1+y1)`
    refine bound14_of_unsat fun x ⟨y1, ⟨y2, hy1⟩, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at hy1 h2
    cases x with
    | zero => simp at h2; omega
    | succ k => have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (Nat.le_refl (y1 + y1)); omega
  · -- [11]..[13]
    exact bound14_of_unsat fun _ ⟨_, ⟨_, hy1⟩, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy1 h1; omega
  · exact bound14_of_unsat fun _ ⟨_, ⟨_, hy1⟩, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy1 h1; omega
  · exact bound14_of_unsat fun _ ⟨_, ⟨_, hy1⟩, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at hy1 h1 h2; omega

theorem s14_exAnd_6_bound (φ : Formula 0)
    (h : φ ∈ holdoutsPipelineSafe ds14_exAnd .both 67 (s14WrapEx (s14AndsAt 1 12 6))) :
    (∀ m, UniqueSol φ m → m ≤ 67) ∧ (∀ m, MinSol φ m → m ≤ 77) := by
  rw [s14_exAnd_6_eq] at h
  simp only [s14_exAnd_6_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · -- [0] `y1=y1*(x+1) ∧ y1+1=x+x`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    cases x with
    | zero => omega
    | succ k =>
      have : y1 = 0 := by
        cases y1 with
        | zero => rfl
        | succ m => have := Nat.mul_le_mul (Nat.le_refl (m + 1)) (show 2 ≤ k + 1 + 1 by omega); omega
      omega
  · -- [1] `y1=y1*(x+1) ∧ x+1=y1+y1`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    cases x with
    | zero => omega
    | succ k =>
      have : y1 = 0 := by
        cases y1 with
        | zero => rfl
        | succ m => have := Nat.mul_le_mul (Nat.le_refl (m + 1)) (show 2 ≤ k + 1 + 1 by omega); omega
      omega
  · -- [2] `y1=y1*(x+1) ∧ 0≠y1*x`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    cases x with
    | zero => simp at h2
    | succ k =>
      cases y1 with
      | zero => simp at h2
      | succ m => have := Nat.mul_le_mul (Nat.le_refl (m + 1)) (show 2 ≤ k + 1 + 1 by omega); omega
  · -- [3] `x=x*(y1+1) ∧ y1+1=x+x`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    cases y1 with
    | zero => omega
    | succ m =>
      cases x with
      | zero => omega
      | succ k => have := Nat.mul_le_mul (Nat.le_refl (k + 1)) (show 2 ≤ m + 1 + 1 by omega); omega
  · -- [4] `x=x*(y1+1) ∧ x+1=y1+y1`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    cases y1 with
    | zero => omega
    | succ m =>
      cases x with
      | zero => omega
      | succ k => have := Nat.mul_le_mul (Nat.le_refl (k + 1)) (show 2 ≤ m + 1 + 1 by omega); omega
  · -- [5] `x=x*(y1+1) ∧ 0≠y1*x`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    cases y1 with
    | zero => simp at h2
    | succ m =>
      cases x with
      | zero => simp at h2
      | succ k => have := Nat.mul_le_mul (Nat.le_refl (k + 1)) (show 2 ≤ m + 1 + 1 by omega); omega
  · -- [6] `1=y1² ∧ y1+1=x²`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hy1 : y1 = 1 := by
      match y1 with
      | 0 => omega
      | 1 => rfl
      | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
    subst hy1
    match x with
    | 0 | 1 => omega
    | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
  · -- [7] `1=y1² ∧ x≠y1*x`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have hy1 : y1 = 1 := by
      match y1 with
      | 0 => omega
      | 1 => rfl
      | k + 2 => have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 2 ≤ k + 2 by omega); omega
    subst hy1; omega
  · -- [8] `y1+1=x+2 ∧ ¬∃y2. y1=y2+1`
    refine bound14_of_unsat fun x ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    exact hno ⟨x, by omega⟩
  · -- [9] `y1+1=x+x ∧ x+1=y1²`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match y1 with
    | 0 | 1 => omega
    | k + 2 =>
      have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (Nat.le_refl (k + 2)); omega
  · -- [10] `y1+1=x+x ∧ ¬∃y2. y1=y2+1`
    refine bound14_of_unsat fun x ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    cases y1 with
    | zero => omega
    | succ k => exact hno ⟨k, rfl⟩
  · -- [11] `y1+1=x² ∧ x+1=y1+y1`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match x with
    | 0 | 1 => omega
    | k + 2 =>
      have := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (Nat.le_refl (k + 2)); omega
  · -- [12] `y1+1=x² ∧ x+1=y1²`
    refine bound14_of_unsat fun x ⟨y1, h1, h2⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match x, y1 with
    | 0, _ | _, 0 => omega
    | 1, y => have : y = 0 := by omega
              subst this; omega
    | x, 1 => have : x = 0 := by omega
              subst this; omega
    | k + 2, m + 2 =>
      have hx := Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (Nat.le_refl (k + 2))
      have hy := Nat.mul_le_mul (show 2 ≤ m + 2 by omega) (Nat.le_refl (m + 2))
      omega
  · -- [13] `y1+1=x² ∧ ∃y2. x=y2*y1`
    refine bound14_of_unsat fun x ⟨y1, h1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match x with
    | 0 => omega
    | 1 =>
      have : y1 = 0 := by omega
      subst this; omega
    | k + 2 =>
      have hx : 2 * (k + 2) ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
      match y2 with
      | 0 => omega
      | m + 1 =>
        have hle := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (Nat.le_refl y1)
        simp only [Nat.one_mul] at hle; omega
  · -- [14] `x+1=y1+y1 ∧ ¬∃y2. y1=y2+1`
    refine bound14_of_unsat fun _ ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    cases y1 with
    | zero => omega
    | succ k => exact hno ⟨k, rfl⟩
  · -- [15] `x+1=y1² ∧ ¬∃y2. y1=y2+1`
    refine bound14_of_unsat fun _ ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    cases y1 with
    | zero => omega
    | succ k => exact hno ⟨k, rfl⟩
  · -- [16] `x+1=y1² ∧ ∃y2. y1=y2*x`
    refine bound14_of_unsat fun x ⟨y1, h1, ⟨y2, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    match y1 with
    | 0 => omega
    | 1 => have : x = 0 := by omega
           subst this; omega
    | k + 2 =>
      have hy : 2 * (k + 2) ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
      match y2 with
      | 0 => omega
      | m + 1 =>
        have hle := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (Nat.le_refl x)
        simp only [Nat.one_mul] at hle; omega
  · -- [17]..[22] `y1 = 0` contradictions
    refine bound14_of_unsat fun _ ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    cases y1 with | zero => simp at h1 | succ k => exact hno ⟨k, rfl⟩
  · refine bound14_of_unsat fun _ ⟨y1, h1, ⟨_, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have : y1 = 0 := by omega
    subst this; simp at h1
  · refine bound14_of_unsat fun _ ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    cases y1 with | zero => simp at h1 | succ k => exact hno ⟨k, rfl⟩
  · refine bound14_of_unsat fun _ ⟨y1, h1, ⟨_, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have : y1 = 0 := by omega
    subst this; simp at h1
  · refine bound14_of_unsat fun _ ⟨y1, h1, hno⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 hno
    cases y1 with | zero => simp at h1 | succ k => exact hno ⟨k, rfl⟩
  · refine bound14_of_unsat fun _ ⟨y1, h1, ⟨_, h2⟩⟩ => ?_
    simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
    have : y1 = 0 := by omega
    subst this; simp at h1

end RayoFOA
