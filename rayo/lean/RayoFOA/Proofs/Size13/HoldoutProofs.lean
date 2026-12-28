import RayoFOA.DFSEnum
import RayoFOA.Deciders.Full
import RayoFOA.NumberTheory.Mordell
import RayoFOA.NumberTheory.Size13Curves

/-!
# Size 13 Holdout Proofs (175 holdouts, 0 `sorry`)

Discharges all 175 holdouts remaining after the Size 13 `DFSEnum` + `dsFull 18` pass:
- 62 elementary holdouts discharged in 1 line by `standardDecidersV5 10 18` (`decide +kernel`)
- 113 holdouts discharged by direct elementary / number-theoretic / elliptic-curve proofs
  (reusing `RayoFOA.NumberTheory.Mordell` and `RayoFOA.NumberTheory.Size13Curves`).
-/

namespace RayoFOA.Size13DFS

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem bound13_of_unsat {φ : Formula 0} (h : ∀ m, ¬ Sat φ m) : BoundedRM 18 18 φ :=
  ⟨fun m hm => absurd hm.1 (h m), fun m hm => absurd hm.1 (h m)⟩

private theorem bound13_of_witness {φ : Formula 0} (c : Nat) (hc : c ≤ 18) (hsat : Sat φ c) :
    BoundedRM 18 18 φ :=
  ⟨fun m hm => by have := hm.2 c hsat; omega,
   fun m hm => by have := hm.2 c hsat; omega⟩

private theorem bound13_of_two_witnesses {φ : Formula 0} (c1 c2 : Nat) (_hne : c1 ≠ c2)
    (hc1 : c1 ≤ 18) (h1 : Sat φ c1) (h2 : Sat φ c2) : BoundedRM 18 18 φ :=
  ⟨fun m hm => by have e1 := hm.2 c1 h1; have e2 := hm.2 c2 h2; omega,
   fun m hm => by have := hm.2 c1 h1; omega⟩

private theorem bound13_of_ds13 {φ : Formula 0}
    (h : (runPipeline (standardDecidersV5 10 18) .both 18 φ).bounds .both 18 = true) :
    BoundedRM 18 18 φ := by
  have hb := Bool.and_eq_true _ _ |>.mp h
  exact ⟨fun m hm => Verdict.boundsRayo_sound (runPipeline_sound (standardDecidersV5 10 18) .both 18 φ) hb.1 m hm,
         fun m hm => Verdict.boundsMayo_sound (runPipeline_sound (standardDecidersV5 10 18) .both 18 φ) hb.2 m hm⟩

private theorem sq_ne_consec (a b : Nat) (h : b * b = (a + 1) * (a + 2)) : False := by
  by_cases hle : b ≤ a + 1
  · have : b * b ≤ (a + 1) * (a + 1) := Nat.mul_le_mul hle hle
    have : (a + 1) * (a + 1) < (a + 1) * (a + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · have hge : a + 2 ≤ b := by omega
    have : (a + 2) * (a + 2) ≤ b * b := Nat.mul_le_mul hge hge
    have : (a + 1) * (a + 2) < (a + 2) * (a + 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

private theorem sq_ne_consec3b (a b : Nat) (h : b * b = (a + 1) * (a + 2)) : False :=
  sq_ne_consec a b h

private theorem sq_ne_succ_mul_succ3b (v k : Nat) : v * v ≠ v * (k + 1) + 1 := by
  intro h
  cases v with
  | zero => simp at h
  | succ v' =>
    cases v' with
    | zero => simp at h
    | succ v'' =>
      have h1 : (v'' + 2) * (v'' + 2) % (v'' + 2) = 0 := Nat.mul_mod_right _ _
      rw [h, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h1
      omega

private theorem sq_ne_succ_mul_pos3b (v k : Nat) : v * v ≠ (v + 1) * (k + 1) := by
  intro h
  cases v with
  | zero => simp at h
  | succ v' =>
    have h1 : (v' + 1) * (v' + 1) % (v' + 2) = 1 := by
      have : (v' + 1) * (v' + 1) = (v' + 2) * v' + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h, Nat.mul_mod_right] at h1
    omega

private theorem even_mul_succ (k : Nat) : ∃ t, t + t = k * (k + 1) := by
  by_cases h : k % 2 = 0
  · refine ⟨(k / 2) * (k + 1), ?_⟩
    have hk : k / 2 + k / 2 = k := by omega
    rw [← Nat.add_mul, hk]
  · refine ⟨k * ((k + 1) / 2), ?_⟩
    have hk : (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
    rw [← Nat.mul_add, hk]

private theorem even_mul_mul_succ (a k : Nat) : ∃ t, t + t = a * (k * (k + 1)) := by
  obtain ⟨t, ht⟩ := even_mul_succ k
  exact ⟨a * t, by rw [← Nat.mul_add, ht]⟩

private theorem ex_not_mul_succ (a : Nat) : ∃ y2 : Nat, ¬∃ y3 : Nat, y2 = a * (y3 + 1) := by
  cases a with
  | zero => exact ⟨1, fun ⟨y3, h⟩ => by simp at h⟩
  | succ a' => exact ⟨0, fun ⟨y3, h⟩ => by simp at h⟩

/-! ## Elementary Number-Theoretic Helpers -/

private theorem sq_mod2_zero (a : Nat) (h : a * a % 2 = 0) : a % 2 = 0 := by
  rw [Nat.mul_mod] at h
  have : a % 2 < 2 := Nat.mod_lt a (by omega)
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with hr | hr <;> simp [hr] at h ⊢

private theorem sq_mod5_zero (a : Nat) (h : a * a % 5 = 0) : a % 5 = 0 := by
  rw [Nat.mul_mod] at h
  have : a % 5 < 5 := Nat.mod_lt a (by omega)
  rcases (by omega : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with
    hr | hr | hr | hr | hr <;> simp [hr] at h ⊢

private theorem no_sqrt2 : ∀ b a : Nat, 1 ≤ b → a * a = 2 * (b * b) → False := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h
    have ha2 : a % 2 = 0 := sq_mod2_zero a (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have h1 : 2 * (k * k) = b * b := by
      have : 2 * (2 * (k * k)) = 2 * (b * b) := by
        calc 2 * (2 * (k * k)) = (2 * k) * (2 * k) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc, Nat.mul_assoc]
          _ = 2 * (b * b) := h
      omega
    have hb2 : b % 2 = 0 := sq_mod2_zero b (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, b = 2 * m := ⟨b / 2, by omega⟩
    have h2 : k * k = 2 * (m * m) := by
      have : 2 * (k * k) = 2 * (2 * (m * m)) := by
        calc 2 * (k * k) = (2 * m) * (2 * m) := h1
          _ = 2 * (2 * (m * m)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc, Nat.mul_assoc]
      omega
    exact ih m (by omega) k (by omega) h2

private theorem no_sqrt5 : ∀ b a : Nat, 1 ≤ b → a * a = 5 * (b * b) → False := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h
    have ha5 : a % 5 = 0 := sq_mod5_zero a (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, a = 5 * k := ⟨a / 5, by omega⟩
    have h1 : 5 * (k * k) = b * b := by
      have : 5 * (5 * (k * k)) = 5 * (b * b) := by
        calc 5 * (5 * (k * k)) = (5 * k) * (5 * k) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm k 5 k, ← Nat.mul_assoc, Nat.mul_assoc]
          _ = 5 * (b * b) := h
      omega
    have hb5 : b % 5 = 0 := sq_mod5_zero b (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, b = 5 * m := ⟨b / 5, by omega⟩
    have h2 : k * k = 5 * (m * m) := by
      have : 5 * (k * k) = 5 * (5 * (m * m)) := by
        calc 5 * (k * k) = (5 * m) * (5 * m) := h1
          _ = 5 * (5 * (m * m)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm m 5 m, ← Nat.mul_assoc, Nat.mul_assoc]
      omega
    exact ih m (by omega) k (by omega) h2

private theorem coprime_mul_eq_sq (a b y : Nat) (hcop : Nat.Coprime a b) (h : a * b = y * y) :
    ∃ u, b = u * u := by
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · exact ⟨0, rfl⟩
  let g := Nat.gcd b y
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y hbpos
  have hgb : g ∣ b := Nat.gcd_dvd_left b y
  have hgy : g ∣ y := Nat.gcd_dvd_right b y
  have ⟨b', hb'⟩ := hgb
  have ⟨y', hy'⟩ := hgy
  have hcop_ag : Nat.Coprime a g := hcop.coprime_dvd_right hgb
  have hgg_ab : g * g ∣ a * b := by rw [h]; exact Nat.mul_dvd_mul hgy hgy
  have hgg_b : g * g ∣ b := (hcop_ag.mul_right hcop_ag).symm.dvd_of_dvd_mul_left hgg_ab
  have hg_b' : g ∣ b' := by
    rw [hb'] at hgg_b
    exact (Nat.mul_dvd_mul_iff_left hgpos).mp hgg_b
  have hcop_by : Nat.Coprime b' y' := by
    have h1 := Nat.gcd_mul_left g b' y'
    rw [← hb', ← hy'] at h1
    have h2 : g * 1 = g * Nat.gcd b' y' := by omega
    exact (Nat.mul_left_cancel hgpos h2).symm
  have hb_yy : b ∣ y * y := ⟨a, by rw [← h, Nat.mul_comm]⟩
  have hb'_gy : b' ∣ g * (y' * y') := by
    have hb_yy' : g * b' ∣ (g * y') * (g * y') := by
      have htmp := hb_yy
      conv at htmp => lhs; rw [hb']
      conv at htmp => rhs; rw [hy']
      exact htmp
    have : g * b' ∣ g * (g * (y' * y')) := by
      have heq : (g * y') * (g * y') = g * (g * (y' * y')) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm y' g y', ← Nat.mul_assoc, Nat.mul_assoc]
      rw [← heq]; exact hb_yy'
    exact (Nat.mul_dvd_mul_iff_left hgpos).mp this
  have hb'_g : b' ∣ g := (hcop_by.mul_right hcop_by).dvd_of_dvd_mul_right hb'_gy
  have heq : b' = g := Nat.dvd_antisymm hb'_g hg_b'
  exact ⟨g, by rw [hb', heq]⟩

private theorem coprime_mul_eq_cube (a b y : Nat) (hcop : Nat.Coprime a b) (h : a * b = y * (y * y)) :
    ∃ u, b = u * (u * u) := by
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · exact ⟨0, rfl⟩
  let g := Nat.gcd b y
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y hbpos
  have hgb : g ∣ b := Nat.gcd_dvd_left b y
  have hgy : g ∣ y := Nat.gcd_dvd_right b y
  have ⟨b', hb'⟩ := hgb
  have ⟨y', hy'⟩ := hgy
  have hcop_ag : Nat.Coprime a g := hcop.coprime_dvd_right hgb
  have hggg_ab : g * (g * g) ∣ a * b := by
    rw [h]; exact Nat.mul_dvd_mul hgy (Nat.mul_dvd_mul hgy hgy)
  have hggg_b : g * (g * g) ∣ b :=
    (hcop_ag.mul_right (hcop_ag.mul_right hcop_ag)).symm.dvd_of_dvd_mul_left hggg_ab
  have hgg_b' : g * g ∣ b' := by
    rw [hb'] at hggg_b
    exact (Nat.mul_dvd_mul_iff_left hgpos).mp hggg_b
  have hcop_by : Nat.Coprime b' y' := by
    have h1 := Nat.gcd_mul_left g b' y'
    rw [← hb', ← hy'] at h1
    have h2 : g * 1 = g * Nat.gcd b' y' := by omega
    exact (Nat.mul_left_cancel hgpos h2).symm
  have hb_yyy : b ∣ y * (y * y) := ⟨a, by rw [← h, Nat.mul_comm]⟩
  have hb'_gy : b' ∣ (g * g) * (y' * (y' * y')) := by
    have hb_yyy' : g * b' ∣ (g * y') * ((g * y') * (g * y')) := by
      have htmp := hb_yyy
      conv at htmp => lhs; rw [hb']
      conv at htmp => rhs; rw [hy']
      exact htmp
    have : g * b' ∣ g * ((g * g) * (y' * (y' * y'))) := by
      have heq : (g * y') * ((g * y') * (g * y')) = g * ((g * g) * (y' * (y' * y'))) := by
        rw [Nat.mul_assoc g y' (g * y'), Nat.mul_left_comm y' g y', ← Nat.mul_assoc g g (y' * y')]
        rw [Nat.mul_assoc g y' ((g * g) * (y' * y')), Nat.mul_left_comm y' (g * g) (y' * y')]
      rw [← heq]; exact hb_yyy'
    exact (Nat.mul_dvd_mul_iff_left hgpos).mp this
  have hb'_gg : b' ∣ g * g :=
    (hcop_by.mul_right (hcop_by.mul_right hcop_by)).dvd_of_dvd_mul_right hb'_gy
  have heq : b' = g * g := Nat.dvd_antisymm hb'_gg hgg_b'
  exact ⟨g, by rw [hb', heq]⟩

private theorem mod_unsat (m : Nat) (hm : 0 < m) (f g : Nat → Nat → Nat)
    (hf : ∀ a b, f a b % m = f (a % m) (b % m) % m)
    (hg : ∀ a b, g a b % m = g (a % m) (b % m) % m)
    (hcheck : ∀ i : Fin m, ∀ j : Fin m, f i.1 j.1 % m ≠ g i.1 j.1 % m)
    (a b : Nat) (h : f a b = g a b) : False := by
  have h1 := congrArg (· % m) h
  rw [hf a b, hg a b] at h1
  exact hcheck ⟨a % m, Nat.mod_lt a hm⟩ ⟨b % m, Nat.mod_lt b hm⟩ h1

/-! ## Symmetric UNSAT Lemmas -/

private theorem unsat_mod5_a (y x : Nat) (h : y * y = x * (y + x) + 3) : False :=
  mod_unsat 5 (by omega) (fun y _ => y * y) (fun y x => x * (y + x) + 3)
    (fun y _ => by simp [Nat.mul_mod])
    (fun y x => by simp [Nat.add_mod, Nat.mul_mod])
    (by decide) y x h

private theorem unsat_mod8_a (y x : Nat) (h : y * y = x * (x + x) + 3) : False :=
  mod_unsat 8 (by omega) (fun y _ => y * y) (fun _ x => x * (x + x) + 3)
    (fun y _ => by simp [Nat.mul_mod])
    (fun _ x => by simp [Nat.add_mod, Nat.mul_mod])
    (by decide) y x h

private theorem unsat_mod9_a (y x : Nat) (h : y * y = x * (x + x + 1) + 2) : False :=
  mod_unsat 9 (by omega) (fun y _ => y * y) (fun _ x => x * (x + x + 1) + 2)
    (fun y _ => by simp [Nat.mul_mod])
    (fun _ x => by simp [Nat.add_mod, Nat.mul_mod])
    (by decide) y x h

private theorem unsat_mod8_b (y x : Nat) (h : y * y + 1 = (x + 2) * (x + x)) : False :=
  mod_unsat 8 (by omega) (fun y _ => y * y + 1) (fun _ x => (x + 2) * (x + x))
    (fun y _ => by simp [Nat.add_mod, Nat.mul_mod])
    (fun _ x => by simp [Nat.add_mod, Nat.mul_mod])
    (by decide) y x h

private theorem unsat_mod8_c (y x : Nat) (h : y * (y + y) = x * x + 3) : False :=
  mod_unsat 8 (by omega) (fun y _ => y * (y + y)) (fun _ x => x * x + 3)
    (fun y _ => by simp [Nat.add_mod, Nat.mul_mod])
    (fun _ x => by simp [Nat.add_mod, Nat.mul_mod])
    (by decide) y x h

private theorem unsat_mod5_b (y x : Nat) (h : y * (y + x) = x * x + 3) : False :=
  mod_unsat 5 (by omega) (fun y x => y * (y + x)) (fun _ x => x * x + 3)
    (fun y x => by simp [Nat.add_mod, Nat.mul_mod])
    (fun _ x => by simp [Nat.add_mod, Nat.mul_mod])
    (by decide) y x h

private theorem unsat_sand1 (y x : Nat) (h : y * y = x * (y * x + 1) + 2) : False := by
  match x with
  | 0 =>
    simp at h
    rcases (by omega : y = 0 ∨ y = 1 ∨ y ≥ 2) with rfl | rfl | hy
    · simp at h
    · simp at h
    · have : 2 * 2 ≤ y * y := Nat.mul_le_mul hy hy; omega
  | 1 =>
    simp at h
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y ≥ 3) with rfl | rfl | rfl | hy
    · simp at h
    · simp at h
    · simp at h
    · have : 3 * y ≤ y * y := Nat.mul_le_mul_right y hy; omega
  | x' + 2 =>
    have hmul : (x' + 2) * (y * (x' + 2) + 1) = ((x' + 2) * (x' + 2)) * y + (x' + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y (x' + 2), ← Nat.mul_assoc]
    rw [hmul] at h
    by_cases hle : y ≤ (x' + 2) * (x' + 2)
    · have : y * y ≤ ((x' + 2) * (x' + 2)) * y := Nat.mul_le_mul_right y hle
      omega
    · have hge : (x' + 2) * (x' + 2) + 1 ≤ y := by omega
      have h1 : ((x' + 2) * (x' + 2) + 1) * y ≤ y * y := Nat.mul_le_mul_right y hge
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : 2 * (x' + 2) ≤ (x' + 2) * (x' + 2) := Nat.mul_le_mul_right _ (by omega)
      omega

private theorem unsat_sand2 (y x : Nat) (h : y * y = (x + 1) * (y * x + 2)) : False := by
  match x with
  | 0 =>
    simp at h
    rcases (by omega : y = 0 ∨ y = 1 ∨ y ≥ 2) with rfl | rfl | hy
    · simp at h
    · simp at h
    · have : 2 * 2 ≤ y * y := Nat.mul_le_mul hy hy; omega
  | 1 =>
    simp at h
    rcases (by omega : y ≤ 3 ∨ y ≥ 4) with hy | hy
    · rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;> simp at h
    · have : 4 * y ≤ y * y := Nat.mul_le_mul_right y hy; omega
  | x' + 2 =>
    have hmul : (x' + 3) * (y * (x' + 2) + 2) = ((x' + 3) * (x' + 2)) * y + 2 * (x' + 3) := by
      rw [Nat.mul_add, Nat.mul_comm (x' + 3) 2, Nat.mul_comm y (x' + 2), ← Nat.mul_assoc]
    rw [hmul] at h
    by_cases hle : y ≤ (x' + 3) * (x' + 2)
    · have : y * y ≤ ((x' + 3) * (x' + 2)) * y := Nat.mul_le_mul_right y hle
      omega
    · have hge : (x' + 3) * (x' + 2) + 1 ≤ y := by omega
      have h1 : ((x' + 3) * (x' + 2) + 1) * y ≤ y * y := Nat.mul_le_mul_right y hge
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : (x' + 3) * 2 ≤ (x' + 3) * (x' + 2) := Nat.mul_le_mul_left _ (by omega)
      omega

private theorem unsat_sand3 (y x : Nat) (h : y * y = (x + 1) * (y * (x + 1) + 1)) : False := by
  have hmul : (x + 1) * (y * (x + 1) + 1) = ((x + 1) * (x + 1)) * y + (x + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y (x + 1), ← Nat.mul_assoc]
  rw [hmul] at h
  by_cases hle : y ≤ (x + 1) * (x + 1)
  · have : y * y ≤ ((x + 1) * (x + 1)) * y := Nat.mul_le_mul_right y hle
    omega
  · have hge : (x + 1) * (x + 1) + 1 ≤ y := by omega
    have h1 : ((x + 1) * (x + 1) + 1) * y ≤ y * y := Nat.mul_le_mul_right y hge
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : 1 * (x + 1) ≤ (x + 1) * (x + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem unsat_sand4 (y x : Nat) (h : y * y = (x + 2) * (y * x + 1)) : False := by
  match x with
  | 0 =>
    simp at h
    rcases (by omega : y = 0 ∨ y = 1 ∨ y ≥ 2) with rfl | rfl | hy
    · simp at h
    · simp at h
    · have : 2 * 2 ≤ y * y := Nat.mul_le_mul hy hy; omega
  | x' + 1 =>
    have hmul : (x' + 3) * (y * (x' + 1) + 1) = ((x' + 3) * (x' + 1)) * y + (x' + 3) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y (x' + 1), ← Nat.mul_assoc]
    rw [hmul] at h
    by_cases hle : y ≤ (x' + 3) * (x' + 1)
    · have : y * y ≤ ((x' + 3) * (x' + 1)) * y := Nat.mul_le_mul_right y hle
      omega
    · have hge : (x' + 3) * (x' + 1) + 1 ≤ y := by omega
      have h1 : ((x' + 3) * (x' + 1) + 1) * y ≤ y * y := Nat.mul_le_mul_right y hge
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : (x' + 3) * 1 ≤ (x' + 3) * (x' + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

private theorem unsat_sand5 (y x : Nat) (h : y * (y + 1) = x * (y * x + 1) + 1) : False := by
  match x with
  | 0 =>
    simp at h
    rcases (by omega : y = 0 ∨ y ≥ 1) with rfl | hy
    · simp at h
    · have : 1 * 2 ≤ y * (y + 1) := Nat.mul_le_mul hy (by omega); omega
  | 1 =>
    simp at h
    rw [Nat.mul_add, Nat.mul_one] at h
    have hy2 : y * y = 2 := by omega
    rcases (by omega : y = 0 ∨ y = 1 ∨ y ≥ 2) with rfl | rfl | hy
    · simp at hy2
    · simp at hy2
    · have : 2 * 2 ≤ y * y := Nat.mul_le_mul hy hy; omega
  | x' + 2 =>
    have hmul : (x' + 2) * (y * (x' + 2) + 1) = ((x' + 2) * (x' + 2)) * y + (x' + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y (x' + 2), ← Nat.mul_assoc]
    rw [hmul] at h
    by_cases hle : y + 1 ≤ (x' + 2) * (x' + 2)
    · have : y * (y + 1) ≤ y * ((x' + 2) * (x' + 2)) := Nat.mul_le_mul_left y hle
      rw [Nat.mul_comm y ((x' + 2) * (x' + 2))] at this
      omega
    · have hge : (x' + 2) * (x' + 2) ≤ y := by omega
      have h1 : y * ((x' + 2) * (x' + 2) + 1) ≤ y * (y + 1) := Nat.mul_le_mul_left y (by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y ((x' + 2) * (x' + 2))] at h1
      have h2 : 2 * (x' + 2) ≤ (x' + 2) * (x' + 2) := Nat.mul_le_mul_right _ (by omega)
      omega

private theorem unsat_sqrt2_a (y x : Nat) (h : y * y = (x + 1) * (x + x + 2)) : False := by
  refine no_sqrt2 (x + 1) y (by omega) ?_
  calc y * y = (x + 1) * (x + x + 2) := h
    _ = (x + 1) * (2 * (x + 1)) := by congr 1; omega
    _ = 2 * ((x + 1) * (x + 1)) := by rw [Nat.mul_left_comm]

private theorem unsat_sqrt2_b (y x : Nat) (h : y * (y + y) = x * (x + 2) + 1) : False := by
  refine no_sqrt2 y (x + 1) ?_ ?_
  · cases y with
    | zero => simp at h
    | succ _ => omega
  · calc (x + 1) * (x + 1) = x * (x + 2) + 1 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      _ = y * (y + y) := h.symm
      _ = y * (2 * y) := by congr 1; omega
      _ = 2 * (y * y) := by rw [Nat.mul_left_comm]

private theorem unsat_sq_x2_x2_aux (y z : Nat) (hz : 2 ≤ z) (h : y * y + 1 = z * (z * (z + 2))) : False := by
  have h1 : 1 ≤ z * (z + 1) := by
    have : 2 * 3 ≤ z * (z + 1) := Nat.mul_le_mul (by omega) (by omega); omega
  have hfac : (z + 1) * (z * (z + 1) - 1) = y * y := by
    have h2 : (z + 1) * (z * (z + 1) - 1) + (z + 1) = (z + 1) * (z * (z + 1)) := by
      calc (z + 1) * (z * (z + 1) - 1) + (z + 1)
          = (z + 1) * (z * (z + 1) - 1) + (z + 1) * 1 := by rw [Nat.mul_one]
        _ = (z + 1) * (z * (z + 1) - 1 + 1) := by rw [← Nat.mul_add]
        _ = (z + 1) * (z * (z + 1)) := by rw [Nat.sub_add_cancel h1]
    have h3 : (z + 1) * (z * (z + 1)) = z * (z * (z + 2)) + z := by
      have ha : (z + 1) * (z * (z + 1)) = z * (z * z) + 2 * (z * z) + z := by
        calc (z + 1) * (z * (z + 1))
            = z * (z * (z + 1)) + 1 * (z * (z + 1)) := Nat.add_mul _ _ _
          _ = z * (z * z + z) + (z * z + z) := by rw [Nat.one_mul, Nat.mul_add, Nat.mul_one]
          _ = z * (z * z) + z * z + (z * z + z) := by rw [Nat.mul_add]
          _ = z * (z * z) + 2 * (z * z) + z := by omega
      have hb : z * (z * (z + 2)) = z * (z * z) + 2 * (z * z) := by
        calc z * (z * (z + 2))
            = z * (z * z + z * 2) := by rw [Nat.mul_add]
          _ = z * (z * z) + z * (z * 2) := Nat.mul_add _ _ _
          _ = z * (z * z) + 2 * (z * z) := by
              rw [Nat.mul_comm z 2, Nat.mul_left_comm z 2 z]
      omega
    omega
  have hcop : Nat.Coprime (z + 1) (z * (z + 1) - 1) := by
    rw [Nat.Coprime]
    have hd : Nat.gcd (z + 1) (z * (z + 1) - 1) ∣ 1 := by
      have hd1 : Nat.gcd (z + 1) (z * (z + 1) - 1) ∣ z * (z + 1) :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
      have hd2 : Nat.gcd (z + 1) (z * (z + 1) - 1) ∣ z * (z + 1) - 1 :=
        Nat.gcd_dvd_right _ _
      have hsub := Nat.dvd_sub hd1 hd2
      rwa [Nat.sub_sub_self h1] at hsub
    exact Nat.eq_one_of_dvd_one hd
  obtain ⟨u, hu⟩ := coprime_mul_eq_sq _ _ y hcop hfac
  have hlow : z * z < u * u := by
    rw [← hu]
    have : z * (z + 1) = z * z + z := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hhi : u * u < (z + 1) * (z + 1) := by
    rw [← hu]
    have : (z + 1) * (z + 1) = z * (z + 1) + (z + 1) := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hu1 : z < u := Classical.byContradiction fun hle => by
    have : u * u ≤ z * z := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hu2 : u < z + 1 := Classical.byContradiction fun hge => by
    have : (z + 1) * (z + 1) ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

private theorem unsat_sq_x2_x2 (y x : Nat) (h : y * y + 1 = x * (x * (x + 2))) : False := by
  match x with
  | 0 => simp at h
  | 1 =>
    simp at h
    rcases (by omega : y = 0 ∨ y = 1 ∨ y ≥ 2) with rfl | rfl | hy
    · simp at h
    · simp at h
    · have : 2 * 2 ≤ y * y := Nat.mul_le_mul hy hy; omega
  | x' + 2 => exact unsat_sq_x2_x2_aux y (x' + 2) (by omega) h

private theorem unsat_cube_consec (y x : Nat) (h : y * (y * y) = (x + 1) * (x + 2)) : False := by
  have hcop : Nat.Coprime (x + 1) (x + 2) := by
    rw [Nat.Coprime]
    have hd : Nat.gcd (x + 1) (x + 2) ∣ 1 := by
      have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (x + 1) (x + 2)) (Nat.gcd_dvd_left (x + 1) (x + 2))
      rwa [show x + 2 - (x + 1) = 1 by omega] at hsub
    exact Nat.eq_one_of_dvd_one hd
  obtain ⟨u, hu⟩ := coprime_mul_eq_cube (x + 2) (x + 1) y hcop.symm (by rw [Nat.mul_comm, ← h])
  obtain ⟨v, hv⟩ := coprime_mul_eq_cube (x + 1) (x + 2) y hcop h.symm
  have hu1 : 1 ≤ u := by
    cases u with
    | zero => simp at hu
    | succ _ => omega
  have huv : u < v := Classical.byContradiction fun hle => by
    have : v * (v * v) ≤ u * (u * u) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hge : (u + 1) * ((u + 1) * (u + 1)) ≤ v * (v * v) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have hexp : (u + 1) * ((u + 1) * (u + 1)) = u * (u * u) + 3 * (u * u) + 3 * u + 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  omega

private theorem unsat_sq_x_x2p1_aux (y z : Nat) (hz : 1 ≤ z) (h : (y + 1) * (y + 1) = z * (z * z + 1)) : False := by
  have hcop : Nat.Coprime z (z * z + 1) := by
    rw [Nat.Coprime]
    have hd : Nat.gcd z (z * z + 1) ∣ 1 := by
      have hd1 : Nat.gcd z (z * z + 1) ∣ z * z :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
      have hd2 : Nat.gcd z (z * z + 1) ∣ z * z + 1 :=
        Nat.gcd_dvd_right _ _
      have hsub := Nat.dvd_sub hd2 hd1
      rwa [Nat.add_sub_cancel_left] at hsub
    exact Nat.eq_one_of_dvd_one hd
  obtain ⟨u, hu⟩ := coprime_mul_eq_sq _ _ (y + 1) hcop h.symm
  have hu1 : z < u := Classical.byContradiction fun hle => by
    have : u * u ≤ z * z := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hge : (z + 1) * (z + 1) ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
  have hexp : (z + 1) * (z + 1) = z * z + 2 * z + 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  omega

private theorem unsat_sq_x_x2p1 (y x : Nat) (h : (y + 1) * (y + 1) = x * (x * x + 1)) : False := by
  match x with
  | 0 => simp at h
  | x' + 1 => exact unsat_sq_x_x2p1_aux y (x' + 1) (by omega) h

private theorem unsat_golden_aux (A B : Nat) (hB : 1 ≤ B) (h1 : A * A = B * A + B * B) : False := by
  have hle : B ≤ 2 * A := Classical.byContradiction fun hgt => by
    have hsq : (2 * A) * (2 * A) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have h4A : (2 * A) * (2 * A) = 4 * (A * A) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm A 2 A, ← Nat.mul_assoc]
    have hBpos : 1 ≤ B * B := Nat.mul_le_mul hB hB
    omega
  have hsq5 : (2 * A - B) * (2 * A - B) = 5 * (B * B) := by
    have hAB : (2 * A - B) * (2 * A - B) + 2 * (B * (2 * A - B)) + B * B = (2 * A) * (2 * A) := by
      have h0 : ((2 * A - B) + B) * ((2 * A - B) + B) = (2 * A) * (2 * A) := by
        rw [Nat.sub_add_cancel hle]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at h0
      have hc : (2 * A - B) * B = B * (2 * A - B) := Nat.mul_comm _ _
      omega
    have h2B : 2 * (B * (2 * A - B)) + 2 * (B * B) = 4 * (B * A) := by
      calc 2 * (B * (2 * A - B)) + 2 * (B * B)
          = 2 * (B * (2 * A - B) + B * B) := by rw [← Nat.mul_add]
        _ = 2 * (B * ((2 * A - B) + B)) := by rw [← Nat.mul_add]
        _ = 2 * (B * (2 * A)) := by rw [Nat.sub_add_cancel hle]
        _ = 4 * (B * A) := by rw [Nat.mul_left_comm B 2 A, ← Nat.mul_assoc]
    have hA2 : (2 * A) * (2 * A) = 4 * (A * A) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm A 2 A, ← Nat.mul_assoc]
    have h4 : 4 * (A * A) = 4 * (B * A) + 4 * (B * B) := by
      rw [h1, Nat.mul_add]
    omega
  exact no_sqrt5 B (2 * A - B) hB hsq5

private theorem unsat_golden (y x : Nat) (h : (y + 1) * (y + 1) = x * (y + x + 1)) : False := by
  match x with
  | 0 => simp at h
  | x' + 1 =>
    refine unsat_golden_aux (y + 1) (x' + 1) (by omega) ?_
    calc (y + 1) * (y + 1) = (x' + 1) * (y + (x' + 1) + 1) := h
      _ = (x' + 1) * ((y + 1) + (x' + 1)) := by congr 1; omega
      _ = (x' + 1) * (y + 1) + (x' + 1) * (x' + 1) := Nat.mul_add _ _ _


/-! ## Per-Sub-Root Holdout Bounds -/

private def r23_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 1))       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 0))       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 0))       (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.eq       (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.eq       (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))     (RayoFOA.Formula.eq       (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.and     (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 0)))     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 1))       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))
]

theorem r23_holdouts_bound : ∀ φ ∈ r23_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r23_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      by_cases hlt : y < m
      · have : y * y < m * m := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      · by_cases hgt : m < y
        · have : m * m < y * y := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
          omega
        · exact h1 (by omega)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_unsat fun m ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega
  · exact bound13_of_unsat fun m ⟨y, h1, h2, h3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2 h3; omega

private def r26_ho_list : List (Formula 0) := [
    RayoFOA.Formula.and   (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 0)))   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
]

theorem r26_holdouts_bound : ∀ φ ∈ r26_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r26_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact bound13_of_two_witnesses 1 2 (by omega) (by omega)
    ⟨by simp [Formula.eval, Term.eval],
     fun ⟨y1, hno⟩ => hno ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
    ⟨by simp [Formula.eval, Term.eval],
     fun ⟨y1, hno⟩ => hno ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩

private def r17_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))       (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))       (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.var 0))       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.var 0))       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))     (RayoFOA.Term.succ       (RayoFOA.Term.succ         (RayoFOA.Term.mul           (RayoFOA.Term.var 0)           (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1)))       (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1)))       (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.var 1))       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.var 1))       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))     (RayoFOA.Term.succ       (RayoFOA.Term.succ         (RayoFOA.Term.mul           (RayoFOA.Term.var 1)           (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
]

theorem r17_holdouts_bound : ∀ φ ∈ r17_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r17_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand4 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_320d1 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [19] x^2 = (y+2)(yx+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand2 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)
  -- [17] x^2 = (y+1)(x(y+1)+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_384c1 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [16] x^2 = (y+1)(yx+2) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand1 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)
  -- [14] x^2 = (y+1)(2y+2) = 2(y+1)^2 (√2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_320d1 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [10] x^2 = y(y+y) + 3 (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand4 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [9] Elliptic curve 320d1: y^2 = (x+2)(x^2+1) (Fermat descent via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_384c1 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [7] y^2 = (x+1)(y(x+1)+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand2 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [5] y^2 = (x+1)(2x+2) = 2(x+1)^2 (√2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand1 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [3] y^2 = x(x+x+1) + 2 (mod 9)

private def r18_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))     (RayoFOA.Term.succ       (RayoFOA.Term.mul         (RayoFOA.Term.var 0)         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))     (RayoFOA.Term.succ       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
]

theorem r18_holdouts_bound : ∀ φ ∈ r18_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r18_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand5 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand5 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [13] y(y+1) = (x+1)(x^2+1): witness x = 5, y = 12 (12*13 = 156 = 6*26)

private def r19_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))     (RayoFOA.Term.mul       (RayoFOA.Term.var 0)       (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))     (RayoFOA.Term.mul       (RayoFOA.Term.var 1)       (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.var 0))       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))     (RayoFOA.Term.succ       (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 0)) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))     (RayoFOA.Term.succ       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))     (RayoFOA.Term.succ       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))     (RayoFOA.Term.mul       (RayoFOA.Term.succ (RayoFOA.Term.var 1))       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))     (RayoFOA.Term.succ       (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))     (RayoFOA.Term.succ       (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.eq     (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0))))     (RayoFOA.Term.succ       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
]

theorem r19_holdouts_bound : ∀ φ ∈ r19_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r19_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x_x2p1 x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [17] (x+1)^2 = y(y+x+1) (golden ratio / √5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x_x2p1 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [16] (x+1)^2 = y(y^2+1) (coprime squares)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_cube_consec x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [14] (y+1)^2 = x(y+x+1) (golden ratio / √5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_cube_eq_succ_sq_add_one ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [13] x^3 = (y+1)(y+2) (coprime cubes)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_cube_eq_sq_add_three ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [12] Mordell curve 144a1: x^3 = (y+1)^2 + 1 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => square_ne_cube_add_two ⟨x + 1, y, by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h ⊢
      omega⟩
  -- [8] x(y+x) = y^2 + 3 (mod 5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_cube_consec y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [6] y(y+x) = x^2 + 3 (mod 5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_cube_eq_succ_sq_add_one ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [5] y^3 = (x+1)(x+2) (coprime cubes)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => no_cube_eq_sq_add_three ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [4] Mordell curve 144a1: y^3 = (x+1)^2 + 1 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => square_ne_cube_add_two ⟨y + 1, x, by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h ⊢
      omega⟩
  -- [1] 2y^2 = x^2 + 3 (mod 8)

private def r11_0_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul           (RayoFOA.Term.var 1)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul           (RayoFOA.Term.var 1)           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.add           (RayoFOA.Term.var 0)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.add         (RayoFOA.Term.var 0)         (RayoFOA.Term.mul           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.var 1)       (RayoFOA.Term.add         (RayoFOA.Term.var 0)         (RayoFOA.Term.mul           (RayoFOA.Term.var 1)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))))
]

theorem r11_0_holdouts_bound : ∀ φ ∈ r11_0_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_0_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)

private def r11_2_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.zero)))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.zero))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.add         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.add         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))       (RayoFOA.Term.add         (RayoFOA.Term.var 1)         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.var 1))         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul (RayoFOA.Term.succ (RayoFOA.Term.var 1)) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))       (RayoFOA.Term.succ         (RayoFOA.Term.mul           (RayoFOA.Term.succ (RayoFOA.Term.var 0))           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
]

theorem r11_2_holdouts_bound : ∀ φ ∈ r11_2_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_2_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_unsat fun m hno =>
    hno ⟨2 * m + 1, by
      simp only [Formula.eval, Term.eval, extendEnv]
      have h1 : (2 * m) * (2 * m) = 4 * (m * m) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
      have h2 : (2 * m + 1) * m = 2 * (m * m) + m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
      omega⟩

private def r11_3_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.var 1))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))       (RayoFOA.Term.succ         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))       (RayoFOA.Term.mul         (RayoFOA.Term.succ (RayoFOA.Term.var 1))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))       (RayoFOA.Term.mul         (RayoFOA.Term.var 1)         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
]

theorem r11_3_holdouts_bound : ∀ φ ∈ r11_3_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_3_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, rfl⟩
      | succ m' =>
        refine hno ⟨2 * m' + 3, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h2 : m' * (2 * m') = 2 * (m' * m') := Nat.mul_left_comm m' 2 m'
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨1, rfl⟩
      | succ m' =>
        refine hno ⟨m' * m' + m' + 1, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have hmul : (m' * m' + m' + 1) * (m' + 2) = (m' + 1) * ((m' + 1) * (m' + 1)) + 1 := by
          have h2 : m' * (m' * 2) = 2 * (m' * m') := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
          omega
        exact hmul
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)

private def r11_4_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0))))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.eq       (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))       (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))))
]

theorem r11_4_holdouts_bound : ∀ φ ∈ r11_4_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_4_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, rfl⟩
      | succ m' =>
        refine hno ⟨m' * (m' + 1), ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        congr 1
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)

private def r11_8_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.not         (RayoFOA.Formula.ex (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
]

theorem r11_8_holdouts_bound : ∀ φ ∈ r11_8_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_8_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno => hno ⟨(m + 2) * (m + 2), by
      simp only [Formula.eval, Term.eval, extendEnv]
      have : (m + 2) * 2 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul_left _ (by omega)
      omega, ⟨m + 2, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m hno => hno ⟨2 * (m + 1), by simp only [Formula.eval, Term.eval, extendEnv]; omega, ⟨m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      cases y with
      | zero => exact h1 rfl
      | succ y' => exact h2 ⟨y', rfl⟩
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)

private def r11_9_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.and       (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.zero))))))
]

theorem r11_9_holdouts_bound : ∀ φ ∈ r11_9_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_9_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)

private def r11_5_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 1)))         (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.var 1)))         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.and         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.zero)))         (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.and           (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))           (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.and           (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))           (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.and           (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))           (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.and           (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))           (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.var 2)               (RayoFOA.Term.mul (RayoFOA.Term.var 3) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.var 2)               (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 3)))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.not           (RayoFOA.Formula.and             (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))             (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.not           (RayoFOA.Formula.ex             (RayoFOA.Formula.eq               (RayoFOA.Term.var 3)               (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0))))           (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
]

theorem r11_5_holdouts_bound : ∀ φ ∈ r11_5_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_5_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_witness 1 (by omega) fun ⟨y, hno⟩ =>
      hno ⟨by simp [Formula.eval, Term.eval, extendEnv], ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, fun ⟨h0, _⟩ => h0 rfl⟩
      | succ m' => exact hno ⟨m', fun ⟨_, h1⟩ => h1 rfl⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y, hno⟩ =>
      hno ⟨rfl, ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, hno⟩ =>
      hno ⟨y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m hall => by
      cases m with
      | zero => exact hall ⟨0, fun ⟨y2, h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
      | succ m' => exact hall ⟨m', fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound13_of_unsat fun m hall => hall ⟨m, fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound13_of_unsat fun m hall => hall ⟨m + 1, fun ⟨y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
      hno ⟨y1 + 1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
      hno ⟨y1 + 1, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, hno⟩ =>
      hno ⟨y1 + 1, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, hno⟩ =>
      hno ⟨2, fun ⟨y3, hy3⟩ => by
        simp only [Formula.eval, Term.eval, extendEnv] at hy3
        cases y1 with
        | zero => simp at hy3
        | succ y1' =>
          have : 1 * 2 ≤ (y1' + 1) * (y3 + 2) := Nat.mul_le_mul (by omega) (by omega)
          omega⟩
  · exact bound13_of_unsat fun m hall => by
      have h2 : ∃ b, b * (m + 2 + 1) = (m + 2) * (m + 1) := Classical.byContradiction fun hn => hall ⟨m + 2, hn⟩
      obtain ⟨b, hb⟩ := h2
      have hmod : ((m + 2) * (m + 1)) % (m + 3) = 0 := by rw [← hb]; exact Nat.mul_mod_left b (m + 3)
      have heq : (m + 2) * (m + 1) = (m + 3) * m + 2 := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  · exact bound13_of_witness 3 (by omega) fun ⟨y1, hno⟩ =>
      hno ⟨3 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

private def r11_6_0_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.var 2)         (RayoFOA.Term.add           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
]

theorem r11_6_0_holdouts_bound : ∀ φ ∈ r11_6_0_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_6_0_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact bound13_of_witness 5 (by omega) fun ⟨y1, y2, h⟩ => by
    simp only [Formula.eval, Term.eval, extendEnv] at h
    match y2, y1 with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => simp at h
    | y2' + 3, _ => have : 3 * 3 ≤ (y2' + 3) * (y2' + 3) := Nat.mul_le_mul (by omega) (by omega); omega
    | _, y1' + 2 => have : 2 * 3 ≤ (y1' + 2) * (y1' + 2 + 1) := Nat.mul_le_mul (by omega) (by omega); omega

private def r11_6_2_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.succ (RayoFOA.Term.var 1))           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.succ (RayoFOA.Term.var 1))           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.succ (RayoFOA.Term.var 0))           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.var 2)           (RayoFOA.Term.succ (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.var 2)           (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 1))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.add           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.add           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.add           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.succ           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
]

theorem r11_6_2_holdouts_bound : ∀ φ ∈ r11_6_2_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_6_2_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_witness 2 (by omega) fun ⟨y1, y2, h⟩ =>
      sq_ne_consec3b y1 y2 (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_pos3b y2 y1 (by simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm (y1 + 1) (y2 + 1)] at h; exact h)
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_pos3b y2 y1 (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, 0, rfl⟩
      | succ m' =>
        refine hno ⟨3 * m' + 2, 2 * (m' + 1), ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
        have h2 : (m' + 1) * (3 * m' + 2 + (m' + 1) + 1) = 4 * ((m' + 1) * (m' + 1)) := by
          have : 3 * m' + 2 + (m' + 1) + 1 = 4 * (m' + 1) := by omega
          rw [this, Nat.mul_left_comm]
        rw [h1, h2]
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, 0, rfl⟩
      | succ m' =>
        refine hno ⟨4 * m' + 1, 2 * (m' + 1), ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
        have h2 : (m' + 1) * (4 * m' + 1 + 3) = 4 * ((m' + 1) * (m' + 1)) := by
          have : 4 * m' + 1 + 3 = 4 * (m' + 1) := by omega
          rw [this, Nat.mul_left_comm]
        rw [h1, h2]
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨0, 0, rfl⟩
      | succ m' =>
        refine hno ⟨4 * m' + 2, 2 * (m' + 1), ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have h1 : (2 * (m' + 1)) * (2 * (m' + 1)) = 4 * ((m' + 1) * (m' + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (m' + 1) 2 (m' + 1), ← Nat.mul_assoc]
        have h2 : (m' + 1) + (m' + 1) * (4 * m' + 2 + 1) = 4 * ((m' + 1) * (m' + 1)) := by
          have : (m' + 1) + (m' + 1) * (4 * m' + 2 + 1) = (m' + 1) * (4 * (m' + 1)) := by
            rw [show 4 * (m' + 1) = 1 + (4 * m' + 2 + 1) by omega, Nat.mul_add, Nat.mul_one]
            simp only [Nat.mul_add, Nat.mul_one]
          rw [this, Nat.mul_left_comm]
        rw [h1, h2]
  · exact bound13_of_witness 2 (by omega) fun ⟨y1, y2, h⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      match y2 with
      | 0 | 1 => simp at h; omega
      | y2' + 2 =>
        have h1 : (y2' + 2) * (y2' + 2) % (y2' + 3) = 1 := by
          have : (y2' + 2) * (y2' + 2) = (y2' + 3) * (y2' + 1) + 1 := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h1
        omega
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_succ3b y2 y1 (by simp only [Formula.eval, Term.eval, extendEnv] at h; omega)
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h⟩ =>
      sq_ne_succ_mul_succ3b y2 y1 (by simpa [Formula.eval, Term.eval, extendEnv] using h)

private def r11_6_3_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.succ (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))         (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
]

theorem r11_6_3_holdouts_bound : ∀ φ ∈ r11_6_3_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_6_3_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m hno => by
      match m with
      | 0 => exact hno ⟨1, 2, rfl⟩
      | 1 => exact hno ⟨1, 1, rfl⟩
      | m' + 2 =>
        refine hno ⟨m' + 1, m', ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  · exact bound13_of_unsat fun m hno => by
      cases m with
      | zero => exact hno ⟨2, 1, rfl⟩
      | succ m' =>
        refine hno ⟨m' * m' + 1, m' * m' + m' + 1, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        have : (m' * m' + m' + 1) * (m' * m' + m' + 1) + 1 =
            (m' * m' + 1) * (m' * m' + m' + 1 + (m' + 1)) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          have h1 : m' * (m' * m') = m' * m' * m' := (Nat.mul_assoc m' m' m').symm
          have h2 : m' * (m' * m' * m') = (m' * m') * (m' * m') := by
            rw [Nat.mul_assoc m' m' m', ← Nat.mul_assoc]
          have h3 : (m' * m') * (m' * 2) = 2 * (m' * m' * m') := by rw [Nat.mul_comm m' 2, Nat.mul_left_comm]
          omega
        exact this
  · exact bound13_of_witness 3 (by omega) fun ⟨y1, y2, h⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      match y2 with
      | 0 => simp at h
      | 1 => simp at h
      | y2' + 2 =>
        have h1 : ((y2' + 2) * (y2' + 2) + 1) % (y2' + 2) = 1 := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h, Nat.mul_mod_right] at h1; omega
  · exact bound13_of_unsat fun m hno => by
      match m with
      | 0 => exact hno ⟨2, 1, rfl⟩
      | 1 => exact hno ⟨1, 1, rfl⟩
      | m' + 2 =>
        refine hno ⟨m', m' + 1, ?_⟩
        simp only [Formula.eval, Term.eval, extendEnv]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

private def r11_6_4_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.and               (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))               (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.var 3))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 3))               (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 3))               (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))))))
]

theorem r11_6_4_holdouts_bound : ∀ φ ∈ r11_6_4_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_6_4_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 + 1, fun ⟨h1, _⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1; omega⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hno⟩ => hno ⟨y2 * y1 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_comm]; simp)
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_comm]; simp)
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; omega)
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, hne⟩ => hne (by simp only [Formula.eval, Term.eval, extendEnv]; omega)

private def r11_6_7_ho_list : List (Formula 0) := [
    RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.not   (RayoFOA.Formula.ex     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))         (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
]

theorem r11_6_7_holdouts_bound : ∀ φ ∈ r11_6_7_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r11_6_7_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      have hy2 := Nat.eq_one_of_mul_eq_one_right h2.symm
      omega
  · exact bound13_of_unsat fun m hno => hno ⟨(m + 1) * (m + 1), m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound13_of_unsat fun m hno => hno ⟨2 * m + 1, m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m hno => hno ⟨2 * (m + 1), m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m hno => hno ⟨m + 3, m + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp [Formula.eval, Term.eval, extendEnv]⟩
  · exact bound13_of_witness 1 (by omega) fun ⟨y1, y2, h1, h2⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at h1 h2
      have hy2 := Nat.eq_one_of_mul_eq_one_right h2.symm
      have hy1 := Nat.eq_one_of_mul_eq_one_left h2.symm
      omega
  · exact bound13_of_witness 0 (by omega) fun ⟨y1, y2, h1, h2⟩ => by simp only [Formula.eval, Term.eval, extendEnv] at h1 h2; omega

private def r20_8_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.and       (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))       (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.and       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))       (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.and       (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.zero) (RayoFOA.Term.succ (RayoFOA.Term.var 1))))       (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
]

theorem r20_8_holdouts_bound : ∀ φ ∈ r20_8_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r20_8_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y, hno⟩ =>
      hno ⟨⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩, ⟨m + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m ⟨y, hno⟩ =>
      hno ⟨by simp [Formula.eval, Term.eval, extendEnv], ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩
  · exact bound13_of_unsat fun m ⟨y, hno⟩ =>
      hno ⟨by simp [Formula.eval, Term.eval, extendEnv], ⟨y + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩

private def r20_5_2_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))         (RayoFOA.Term.mul           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))         (RayoFOA.Term.add           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))         (RayoFOA.Term.succ           (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 2)))))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.succ (RayoFOA.Term.var 2))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.succ (RayoFOA.Term.var 1))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.var 2)           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.var 1)           (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))         (RayoFOA.Term.mul           (RayoFOA.Term.var 1)           (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
]

theorem r20_5_2_holdouts_bound : ∀ φ ∈ r20_5_2_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r20_5_2_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      obtain ⟨t, ht⟩ := even_mul_mul_succ y1 m
      exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_comm (m + 1), Nat.mul_assoc, Nat.mul_comm m (m + 1)]⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      obtain ⟨t, ht⟩ := even_mul_mul_succ m y1
      exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_comm (y1 + 1), Nat.mul_left_comm, ← Nat.mul_assoc]⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      obtain ⟨t, ht⟩ := even_mul_mul_succ y1 m
      exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_left_comm]⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      obtain ⟨t, ht⟩ := even_mul_mul_succ m y1
      exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; exact ht⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      obtain ⟨t, ht⟩ := even_mul_mul_succ y1 m
      exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; exact ht⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      obtain ⟨t, ht⟩ := even_mul_mul_succ m y1
      exact hno ⟨t, by simp only [Formula.eval, Term.eval, extendEnv]; rw [ht, Nat.mul_left_comm]⟩

private def r20_5_3_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))         (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))         (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.eq         (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))         (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))))))
]

theorem r20_5_3_holdouts_bound : ∀ φ ∈ r20_5_3_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r20_5_3_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)
  · exact bound13_of_ds13 (by decide +kernel)

private def r20_5_4_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.and           (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))           (RayoFOA.Formula.ex (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.and           (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))           (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.var 1)               (RayoFOA.Term.mul (RayoFOA.Term.var 3) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.var 1)               (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 3)))))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.var 1)               (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.var 3)))))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.not             (RayoFOA.Formula.eq               (RayoFOA.Term.var 1)               (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.var 3)))))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.not         (RayoFOA.Formula.ex           (RayoFOA.Formula.eq             (RayoFOA.Term.succ (RayoFOA.Term.var 2))             (RayoFOA.Term.mul (RayoFOA.Term.var 3) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1))))))))
]

theorem r20_5_4_holdouts_bound : ∀ φ ∈ r20_5_4_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r20_5_4_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_witness 0 (by omega) ⟨0, fun ⟨y2, hno⟩ => hno ⟨rfl, ⟨y2 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩⟩⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨2, fun ⟨_, h2⟩ => by simp [Formula.eval, Term.eval, extendEnv] at h2⟩
  · exact bound13_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_witness 1 (by omega) ⟨1, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_witness 1 (by omega) ⟨0, fun ⟨y2, hno⟩ => hno ⟨y2 + 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + 2, fun ⟨y3, hy3⟩ => by
      simp only [Formula.eval, Term.eval, extendEnv] at hy3
      cases m with
      | zero => simp at hy3
      | succ m' => have : 1 * (y3 + (y1 + 2)) ≤ (m' + 1) * (y3 + (y1 + 2)) := Nat.mul_le_mul_right _ (by omega); omega⟩

private def r20_5_7_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 1) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 2)))         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 2) (RayoFOA.Term.succ (RayoFOA.Term.var 0)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.and         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))         (RayoFOA.Formula.not (RayoFOA.Formula.eq (RayoFOA.Term.var 0) (RayoFOA.Term.succ (RayoFOA.Term.var 2)))))))
]

theorem r20_5_7_holdouts_bound : ∀ φ ∈ r20_5_7_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r20_5_7_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨y1 + m + 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

private def r20_5_5_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))           (RayoFOA.Term.add (RayoFOA.Term.var 3) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 0))           (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 3)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 3))           (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2))           (RayoFOA.Term.add (RayoFOA.Term.var 3) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 3))           (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.add (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))           (RayoFOA.Term.add (RayoFOA.Term.var 3) (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 1)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))           (RayoFOA.Term.add (RayoFOA.Term.var 3) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.not     (RayoFOA.Formula.ex       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.succ (RayoFOA.Term.succ (RayoFOA.Term.var 0)))           (RayoFOA.Term.add (RayoFOA.Term.var 2) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 3)))))))
]

theorem r20_5_5_holdouts_bound : ∀ φ ∈ r20_5_5_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r20_5_5_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      cases hmul : y1 * m with
      | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hmul]⟩
      | succ s => exact hno ⟨1, s, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      cases hmul : y1 * m with
      | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hmul]⟩
      | succ s => exact hno ⟨s, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨(y1 + m) * (y1 + m) - (y1 + m), y1 + m, by
      simp only [Formula.eval, Term.eval, extendEnv]
      have : y1 + m ≤ (y1 + m) * (y1 + m) := Nat.le_mul_self _
      omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨(y1 + m) * (y1 + m) - (y1 + m), y1 + m, by
      simp only [Formula.eval, Term.eval, extendEnv]
      have : y1 + m ≤ (y1 + m) * (y1 + m) := Nat.le_mul_self _
      omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      cases hsum : y1 + m with
      | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hsum]⟩
      | succ s => exact hno ⟨1, s, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      cases hsum : y1 + m with
      | zero => exact hno ⟨0, 0, by simp [Formula.eval, Term.eval, extendEnv, hsum]⟩
      | succ s => exact hno ⟨s, 1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      by_cases hle : y1 ≤ m
      · exact hno ⟨m - y1, 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact hno ⟨y1 - m, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      by_cases hle : m ≤ y1
      · exact hno ⟨y1 - m, 2, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact hno ⟨m - y1, 0, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      by_cases hle : y1 ≤ m
      · exact hno ⟨2, m - y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact hno ⟨0, y1 - m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => by
      by_cases hle : m ≤ y1
      · exact hno ⟨2, y1 - m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
      · exact hno ⟨0, m - y1, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨2, y1 + m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩
  · exact bound13_of_unsat fun m ⟨y1, hno⟩ => hno ⟨2, y1 + m, by simp only [Formula.eval, Term.eval, extendEnv]; omega⟩

private def r21_5_ho_list : List (Formula 0) := [
    RayoFOA.Formula.ex   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 3) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 3) (RayoFOA.Term.add (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 3))           (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.mul (RayoFOA.Term.var 2) (RayoFOA.Term.var 3)))))))
  , RayoFOA.Formula.ex   (RayoFOA.Formula.ex     (RayoFOA.Formula.not       (RayoFOA.Formula.ex         (RayoFOA.Formula.eq           (RayoFOA.Term.mul (RayoFOA.Term.var 0) (RayoFOA.Term.var 2))           (RayoFOA.Term.mul (RayoFOA.Term.var 3) (RayoFOA.Term.mul (RayoFOA.Term.var 1) (RayoFOA.Term.var 2)))))))
]

theorem r21_5_holdouts_bound : ∀ φ ∈ r21_5_ho_list, BoundedRM 18 18 φ := by
  intro φ h
  simp only [r21_5_ho_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
      hno ⟨y2 * y1, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
      hno ⟨y2 + y1, by simp [Formula.eval, Term.eval, extendEnv, Nat.mul_comm]⟩
  · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
      hno ⟨y2 * y1, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_assoc]⟩
  · exact bound13_of_unsat fun m ⟨y1, y2, hno⟩ =>
      hno ⟨m * y2, by simp only [Formula.eval, Term.eval, extendEnv]; rw [Nat.mul_assoc, Nat.mul_comm y2 y1]⟩

end RayoFOA.Size13DFS
