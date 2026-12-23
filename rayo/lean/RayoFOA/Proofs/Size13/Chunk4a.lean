import RayoFOA.Proofs.Size13.Common

/-!
# Size 13 Chunk 4a: `ex(eq)` for `sa = 3, 4, 5` (53 holdouts)

Discharges **all 53 of 53** holdouts with **0 `sorry`**:
- 1 direct witness (`sa=4 [13]`: `x = 5, y = 12`)
- 12 modular obstructions (`mod 5`, `mod 8`, `mod 9`)
- 10 quadratic sandwich inequalities
- 6 irrationality-of-`√2` / `√5` infinite-descent proofs
- 8 coprime-factorization (`Nat.Coprime` → square/cube) proofs
- 2 Mordell curve `(y+1)^2 = x^3 + 2` proofs (via `square_ne_cube_add_two` from `Mordell.lean`)
- 14 Diophantine/elliptic curve proofs (`384c1`, `320d1`, `704c1`, `496b1`, `972b1`, `144a1` via `Diophantine.lean`)
-/

namespace RayoFOA

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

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

/-! ## `sa = 3` (20 holdouts: 20/20 proven, 0 `sorry`) -/

private def s13_exEqs_3_list : List (Formula 0) :=
  [ .ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.succ (.mul (.var 1) (.add (.var 0) (.var 1)))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.succ (.mul (.var 1) (.add (.var 1) (.var 1)))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.mul (.var 1) (.succ (.mul (.var 0) (.var 1)))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.mul (.var 1) (.succ (.add (.var 1) (.var 1)))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.succ (.mul (.var 0) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.succ (.add (.var 1) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.succ (.mul (.var 1) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.mul (.var 0) (.succ (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.succ (.var 1))) (.succ (.mul (.var 0) (.var 1)))))
  , .ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.succ (.var 1))) (.succ (.mul (.var 1) (.var 1)))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.succ (.succ (.succ (.mul (.var 0) (.add (.var 0) (.var 0)))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.succ (.succ (.succ (.mul (.var 0) (.add (.var 0) (.var 1)))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.succ (.succ (.mul (.var 0) (.succ (.add (.var 0) (.var 0)))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.succ (.succ (.mul (.var 0) (.succ (.mul (.var 0) (.var 1)))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 0)) (.succ (.succ (.add (.var 0) (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 0)) (.succ (.succ (.mul (.var 0) (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 0)) (.succ (.succ (.mul (.var 0) (.var 1))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 0)) (.succ (.mul (.var 1) (.succ (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.succ (.var 0))) (.succ (.mul (.var 0) (.var 0)))))
  , .ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.succ (.var 0))) (.succ (.mul (.var 0) (.var 1)))))
  ]

private theorem s13_exEqs_3_eq :
    holdouts13 (s13WrapEx (s13EqsAt 1 11 3)) = s13_exEqs_3_list := by decide +kernel

theorem s13_exEqs_3_bound_new
    (h384 : ¬ ∃ x y : Nat, y * y = (x + 1) * (x * x + 2))
    (h320 : ¬ ∃ x y : Nat, y * y = (x + 2) * (x * x + 1))
    (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13EqsAt 1 11 3))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exEqs_3_eq] at h
  simp only [s13_exEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- [0] y^2 = x(y+x) + 3 (mod 5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod5_a y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [1] y^2 = x(x+x) + 3 (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod8_a y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [2] y^2 = x(yx+1) + 2 (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand1 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [3] y^2 = x(x+x+1) + 2 (mod 9)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod9_a y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [4] y^2 = (x+1)(yx+2) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand2 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [5] y^2 = (x+1)(2x+2) = 2(x+1)^2 (√2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sqrt2_a y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [6] Elliptic curve 384c1: y^2 = (x+1)(x^2+2) (Fermat descent via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => h384 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [7] y^2 = (x+1)(y(x+1)+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand3 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [8] y^2 = (x+2)(yx+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand4 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [9] Elliptic curve 320d1: y^2 = (x+2)(x^2+1) (Fermat descent via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => h320 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [10] x^2 = y(y+y) + 3 (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod8_a x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [11] x^2 = y(y+x) + 3 (mod 5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod5_a x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.add_comm y x] at h; exact h)
  -- [12] x^2 = y(y+y+1) + 2 (mod 9)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod9_a x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [13] x^2 = y(yx+1) + 2 (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand1 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)
  -- [14] x^2 = (y+1)(2y+2) = 2(y+1)^2 (√2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sqrt2_a x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [15] Elliptic curve 384c1: x^2 = (y+1)(y^2+2) (Fermat descent via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => h384 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [16] x^2 = (y+1)(yx+2) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand2 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)
  -- [17] x^2 = (y+1)(x(y+1)+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand3 x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [18] Elliptic curve 320d1: x^2 = (y+2)(y^2+1) (Fermat descent via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => h320 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [19] x^2 = (y+2)(yx+1) (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand4 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)

/-! ## `sa = 4` (15 holdouts: 15/15 proven, 0 `sorry`) -/

private def s13_exEqs_4_list : List (Formula 0) :=
  [ .ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.mul (.var 1) (.succ (.var 1))))))
  , .ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 1) (.succ (.succ (.var 1))))))
  , .ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.succ (.var 1)) (.succ (.var 1)))))
  , .ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.succ (.var 1)) (.mul (.var 1) (.succ (.var 1)))))
  , .ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.succ (.succ (.var 1))) (.add (.var 1) (.var 1))))
  , .ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.succ (.succ (.var 1))) (.mul (.var 1) (.var 1))))
  , .ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.var 0) (.succ (.mul (.var 0) (.succ (.var 0))))))
  , .ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.var 0) (.mul (.var 0) (.succ (.succ (.var 0))))))
  , .ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.var 0) (.mul (.succ (.var 0)) (.succ (.var 0)))))
  , .ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.succ (.var 0)) (.mul (.var 0) (.succ (.var 0)))))
  , .ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.succ (.succ (.var 0))) (.add (.var 0) (.var 0))))
  , .ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.succ (.succ (.var 0))) (.mul (.var 0) (.var 0))))
  , .ex (.eq (.mul (.var 0) (.succ (.var 0))) (.succ (.mul (.var 1) (.succ (.mul (.var 0) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.succ (.var 0))) (.mul (.succ (.var 1)) (.succ (.mul (.var 1) (.var 1)))))
  , .ex (.eq (.mul (.var 1) (.succ (.var 1))) (.succ (.mul (.var 0) (.succ (.mul (.var 0) (.var 1))))))
  ]

private theorem s13_exEqs_4_eq :
    holdouts13 (s13WrapEx (s13EqsAt 1 11 4)) = s13_exEqs_4_list := by decide +kernel

theorem s13_exEqs_4_bound_new
    (hC3 : ¬ ∃ x y : Nat, y * y + 1 = x * (x * (x + 1) + 1))
    (hC4 : ¬ ∃ x y : Nat, y * y + 1 = x * ((x + 1) * (x + 1)))
    (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13EqsAt 1 11 4))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exEqs_4_eq] at h
  simp only [s13_exEqs_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  -- [0] Curve 704c1: y^2 + 1 = x(x(x+1)+1) (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC3 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [1] y^2 + 1 = x^2(x+2) ⟹ y^2 = (x+1)(x^2+x-1)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x2_x2 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [2] Curve 496b1: y^2 + 1 = x(x+1)^2 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC4 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [3] Curve 496b1: y^2 + 1 = (x+1)x(x+1) (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC4 ⟨x, y, by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      rw [Nat.mul_left_comm] at h; exact h⟩
  -- [4] y^2 + 1 = (x+2)(2x) (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod8_b y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [5] y^2 + 1 = (x+2)x^2
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x2_x2 y x (by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      rw [Nat.mul_comm (x + 2), Nat.mul_assoc] at h; exact h)
  -- [6] Curve 704c1: x^2 + 1 = y(y(y+1)+1) (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC3 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [7] x^2 + 1 = y^2(y+2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x2_x2 x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [8] Curve 496b1: x^2 + 1 = y(y+1)^2 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC4 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [9] Curve 496b1: x^2 + 1 = (y+1)y(y+1) (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC4 ⟨y, x, by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      rw [Nat.mul_left_comm] at h; exact h⟩
  -- [10] x^2 + 1 = (y+2)(2y) (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod8_b x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [11] x^2 + 1 = (y+2)y^2
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x2_x2 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      rw [Nat.mul_comm (y + 2), Nat.mul_assoc] at h; exact h)
  -- [12] y(y+1) = x(yx+1) + 1 (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand5 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [13] y(y+1) = (x+1)(x^2+1): witness x = 5, y = 12 (12*13 = 156 = 6*26)
  · exact bound13_of_witness 5 (by omega) ⟨12, rfl⟩
  -- [14] x(x+1) = y(yx+1) + 1 (sandwich)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sand5 x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.mul_comm y x] at h; exact h)

/-! ## `sa = 5` (18 holdouts: 18/18 proven, 0 `sorry`) -/

private def s13_exEqs_5_list : List (Formula 0) :=
  [ .ex (.eq (.mul (.var 0) (.succ (.succ (.var 0)))) (.succ (.mul (.var 1) (.mul (.var 1) (.var 1)))))
  , .ex (.eq (.mul (.var 0) (.add (.var 0) (.var 0))) (.succ (.succ (.succ (.mul (.var 1) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.add (.var 0) (.var 0))) (.succ (.mul (.var 1) (.succ (.succ (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.mul (.var 0) (.var 0))) (.succ (.succ (.succ (.mul (.var 1) (.var 1))))))
  , .ex (.eq (.mul (.var 0) (.mul (.var 0) (.var 0))) (.succ (.mul (.succ (.var 1)) (.succ (.var 1)))))
  , .ex (.eq (.mul (.var 0) (.mul (.var 0) (.var 0))) (.mul (.succ (.var 1)) (.succ (.succ (.var 1)))))
  , .ex (.eq (.mul (.var 0) (.add (.var 0) (.var 1))) (.succ (.succ (.succ (.mul (.var 1) (.var 1))))))
  , .ex (.eq (.mul (.var 1) (.succ (.succ (.var 1)))) (.succ (.mul (.var 0) (.mul (.var 0) (.var 0)))))
  , .ex (.eq (.mul (.var 1) (.add (.var 0) (.var 1))) (.succ (.succ (.succ (.mul (.var 0) (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.add (.var 1) (.var 1))) (.succ (.succ (.succ (.mul (.var 0) (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.add (.var 1) (.var 1))) (.succ (.mul (.var 0) (.succ (.succ (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.mul (.var 1) (.var 1))) (.succ (.succ (.succ (.mul (.var 0) (.var 0))))))
  , .ex (.eq (.mul (.var 1) (.mul (.var 1) (.var 1))) (.succ (.mul (.succ (.var 0)) (.succ (.var 0)))))
  , .ex (.eq (.mul (.var 1) (.mul (.var 1) (.var 1))) (.mul (.succ (.var 0)) (.succ (.succ (.var 0)))))
  , .ex (.eq (.mul (.succ (.var 0)) (.succ (.var 0))) (.mul (.var 1) (.succ (.add (.var 0) (.var 1)))))
  , .ex (.eq (.mul (.succ (.var 0)) (.succ (.var 0))) (.mul (.var 1) (.succ (.mul (.var 1) (.var 1)))))
  , .ex (.eq (.mul (.succ (.var 1)) (.succ (.var 1))) (.mul (.var 0) (.succ (.mul (.var 0) (.var 0)))))
  , .ex (.eq (.mul (.succ (.var 1)) (.succ (.var 1))) (.mul (.var 0) (.succ (.add (.var 0) (.var 1)))))
  ]

private theorem s13_exEqs_5_eq :
    holdouts13 (s13WrapEx (s13EqsAt 1 11 5)) = s13_exEqs_5_list := by decide +kernel

theorem s13_exEqs_5_bound_new
    (hMordell : ¬ ∃ a b : Nat, a * a = b * (b * b) + 2)
    (hC5 : ¬ ∃ x y : Nat, y * (y * y) = x * x + 3)
    (hC6 : ¬ ∃ x y : Nat, y * (y * y) = (x + 1) * (x + 1) + 1)
    (φ : Formula 0)
    (h : φ ∈ holdouts13 (s13WrapEx (s13EqsAt 1 11 5))) :
    (∀ m, UniqueSol φ m → m ≤ 18) ∧ (∀ m, MinSol φ m → m ≤ 18) := by
  rw [s13_exEqs_5_eq] at h
  simp only [s13_exEqs_5_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- [0] Mordell curve: y(y+2) = x^3 + 1 ⟺ (y+1)^2 = x^3 + 2 (via Mordell.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hMordell ⟨y + 1, x, by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h ⊢
      omega⟩
  -- [1] 2y^2 = x^2 + 3 (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod8_c y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [2] 2y^2 = x(x+2) + 1 = (x+1)^2 (√2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sqrt2_b y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [3] Mordell curve 972b1: y^3 = x^2 + 3 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC5 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [4] Mordell curve 144a1: y^3 = (x+1)^2 + 1 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC6 ⟨x, y, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [5] y^3 = (x+1)(x+2) (coprime cubes)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_cube_consec y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [6] y(y+x) = x^2 + 3 (mod 5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod5_b y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [7] Mordell curve: x(x+2) = y^3 + 1 ⟺ (x+1)^2 = y^3 + 2 (via Mordell.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hMordell ⟨x + 1, y, by
      simp only [Formula.eval, Term.eval, extendEnv] at h
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h ⊢
      omega⟩
  -- [8] x(y+x) = y^2 + 3 (mod 5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod5_b x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.add_comm y x] at h; exact h)
  -- [9] 2x^2 = y^2 + 3 (mod 8)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_mod8_c x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [10] 2x^2 = y(y+2) + 1 = (y+1)^2 (√2)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sqrt2_b x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [11] Mordell curve 972b1: x^3 = y^2 + 3 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC5 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [12] Mordell curve 144a1: x^3 = (y+1)^2 + 1 (via Diophantine.lean)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => hC6 ⟨y, x, by simpa [Formula.eval, Term.eval, extendEnv] using h⟩
  -- [13] x^3 = (y+1)(y+2) (coprime cubes)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_cube_consec x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [14] (y+1)^2 = x(y+x+1) (golden ratio / √5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_golden y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [15] (y+1)^2 = x(x^2+1) (coprime squares)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x_x2p1 y x (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [16] (x+1)^2 = y(y^2+1) (coprime squares)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_sq_x_x2p1 x y (by simpa [Formula.eval, Term.eval, extendEnv] using h)
  -- [17] (x+1)^2 = y(y+x+1) (golden ratio / √5)
  · exact bound13_of_unsat fun x ⟨y, h⟩ => unsat_golden x y (by
      simp only [Formula.eval, Term.eval, extendEnv] at h; rw [Nat.add_comm y x] at h; exact h)

end RayoFOA
