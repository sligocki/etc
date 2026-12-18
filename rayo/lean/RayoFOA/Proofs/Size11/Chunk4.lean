import RayoFOA.PrunedEnum
import RayoFOA.Deciders.Combined
import RayoFOA.Proofs.Size11.Chunk1

/-!
# Size 11 — Chunk 4 (`∃y1. a = b`, `sa = 3` and `sa = 4`)

24 elementary number theory holdouts, each discharged via short divisibility,
modular arithmetic, or consecutive-square bounds.
-/

namespace RayoFOA

private def s11_c4_eq3_list : List (Formula 0) :=
  [ (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.succ (.mul (.var 1) (.succ (.var 0))))))),
    (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.var 0) (.succ (.succ (.var 1))))))),
    (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.add (.var 0) (.mul (.var 0) (.var 1)))))),
    (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.mul (.succ (.var 1)) (.succ (.var 1)))))),
    (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 0)) (.succ (.succ (.var 1)))))),
    (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.succ (.var 1)) (.succ (.succ (.var 1)))))),
    (.ex (.eq (.mul (.var 1) (.var 1)) (.succ (.succ (.mul (.var 0) (.succ (.var 1))))))),
    (.ex (.eq (.mul (.var 1) (.var 1)) (.succ (.mul (.var 1) (.succ (.succ (.var 0))))))),
    (.ex (.eq (.mul (.var 1) (.var 1)) (.succ (.add (.var 1) (.mul (.var 0) (.var 1)))))),
    (.ex (.eq (.mul (.var 1) (.var 1)) (.succ (.mul (.succ (.var 0)) (.succ (.var 0)))))),
    (.ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 0)) (.succ (.succ (.var 0)))))),
    (.ex (.eq (.mul (.var 1) (.var 1)) (.mul (.succ (.var 1)) (.succ (.succ (.var 0)))))) ]

private def s11_c4_eq4_list : List (Formula 0) :=
  [ (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 0) (.mul (.var 1) (.var 1))))),
    (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.succ (.var 1)))))),
    (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 0) (.var 1))))),
    (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.add (.var 1) (.add (.var 1) (.var 1))))),
    (.ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.var 0) (.succ (.succ (.var 0)))))),
    (.ex (.eq (.succ (.mul (.var 1) (.var 1))) (.add (.var 0) (.add (.var 0) (.var 0))))),
    (.ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.var 0) (.mul (.var 0) (.var 1))))),
    (.ex (.eq (.succ (.mul (.var 1) (.var 1))) (.mul (.var 1) (.mul (.var 0) (.var 0))))),
    (.ex (.eq (.mul (.var 0) (.succ (.var 0))) (.succ (.mul (.var 1) (.succ (.var 0)))))),
    (.ex (.eq (.mul (.var 0) (.succ (.var 0))) (.mul (.succ (.var 1)) (.succ (.var 1))))),
    (.ex (.eq (.mul (.var 1) (.succ (.var 1))) (.succ (.mul (.var 0) (.succ (.var 1)))))),
    (.ex (.eq (.mul (.var 1) (.succ (.var 1))) (.mul (.succ (.var 0)) (.succ (.var 0))))) ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem s11_c4_eq3_rfl : holdouts11 (wrapExGen (eqsAt 1 9 3)) = s11_c4_eq3_list := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem s11_c4_eq4_rfl : holdouts11 (wrapExGen (eqsAt 1 9 4)) = s11_c4_eq4_list := rfl

private theorem no_sq_eq_mul_succ_add2 (a b : Nat) (h : a * a = b * (a + 1) + 2) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hd1 : (a' + 2) ∣ (a' + 1) * (a' + 1) + (a' + 1) := by
      refine ⟨a' + 1, ?_⟩
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hd2 : (a' + 2) ∣ b * (a' + 2) := Nat.dvd_mul_left _ _
    have hsum : (a' + 1) * (a' + 1) + (a' + 1) = b * (a' + 2) + (a' + 3) := by
      have he : b * (a' + 1 + 1) = b * (a' + 2) := rfl
      omega
    rw [hsum] at hd1
    have hd3 : (a' + 2) ∣ (a' + 3) := (Nat.dvd_add_right hd2).mp hd1
    have hd4 : (a' + 2) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_refl (a' + 2))).mp (by simpa [show a' + 3 = (a' + 2) + 1 from rfl] using hd3)
    have := Nat.le_of_dvd (by omega) hd4
    omega

private theorem no_sq_eq_mul_add1 (a c : Nat) (h : a * a = a * c + 1) (hc : 1 ≤ c) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hd : (a' + 1) ∣ (a' + 1) * c + 1 := by rw [← h]; exact Nat.dvd_mul_right _ _
    have h1 : (a' + 1) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right (a' + 1) c)).mp hd
    have ha := Nat.eq_one_of_dvd_one h1
    rw [ha] at h; omega

private theorem no_sq_eq_pos_sq_add1 (a b : Nat) (h : a * a = (b + 1) * (b + 1) + 1) : False := by
  have hlt : b + 1 < a := by
    match Nat.lt_or_ge (b + 1) a with
    | Or.inl hlt => exact hlt
    | Or.inr hle =>
      have := Nat.mul_le_mul hle hle
      omega
  have hge : (b + 2) * (b + 2) ≤ a * a := Nat.mul_le_mul hlt hlt
  have hexp : (b + 2) * (b + 2) = (b + 1) * (b + 1) + 2 * (b + 1) + 1 := by
    rw [show b + 2 = (b + 1) + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem no_sq_eq_succ_mul (a c : Nat) (h : a * a = (a + 1) * (c + 1)) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hd1 : (a' + 2) ∣ (a' + 1) * (a' + 1) := ⟨c + 1, h⟩
    have hd2 : (a' + 2) ∣ (a' + 1) * (a' + 1) + (a' + 1) := by
      refine ⟨a' + 1, ?_⟩
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hd : (a' + 2) ∣ (a' + 1) := (Nat.dvd_add_right hd1).mp hd2
    have := Nat.le_of_dvd (Nat.succ_pos a') hd
    omega

private theorem no_sq_eq_consec (a b : Nat) (h : a * a = (b + 1) * (b + 2)) : False := by
  have h1 : (b + 1) * (b + 1) < a * a := by
    rw [h, show (b + 1) * (b + 2) = (b + 1) * (b + 1) + (b + 1) from by
      rw [show b + 2 = (b + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]]; omega
  have h2 : a * a < (b + 2) * (b + 2) := by
    rw [h, show (b + 2) * (b + 2) = (b + 1) * (b + 2) + (b + 2) from by
      rw [show b + 2 = (b + 1) + 1 from rfl, Nat.succ_mul]]; omega
  have hlt1 : b + 1 < a := by
    match Nat.lt_or_ge (b + 1) a with
    | Or.inl hlt => exact hlt
    | Or.inr hle => have := Nat.mul_le_mul hle hle; omega
  have hlt2 : a < b + 2 := by
    match Nat.lt_or_ge a (b + 2) with
    | Or.inl hlt => exact hlt
    | Or.inr hle => have := Nat.mul_le_mul hle hle; omega
  omega

private theorem no_sq_add1_eq_mul_sq (a b : Nat) (h : a * a + 1 = a * (b * b)) : False := by
  cases a with
  | zero => simp at h
  | succ a' =>
    have hd : (a' + 1) ∣ (a' + 1) * (a' + 1) + 1 := ⟨b * b, h⟩
    have h1 : (a' + 1) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_right (a' + 1) (a' + 1))).mp hd
    have ha := Nat.eq_one_of_dvd_one h1
    rw [ha] at h
    match b with
    | 0 | 1 | 2 => simp at h
    | b' + 3 =>
      have h3 : 3 ≤ b' + 3 := by omega
      have := Nat.mul_le_mul h3 h3
      omega

private theorem no_sq_add1_eq_mul_add2 (a b : Nat) (h : a * a + 1 = b * (b + 2)) : False := by
  have hsq : (b + 1) * (b + 1) = b * (b + 2) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
  have heq : (b + 1) * (b + 1) = a * a + 2 := by omega
  have hlt : a < b + 1 := by
    match Nat.lt_or_ge a (b + 1) with
    | Or.inl hlt => exact hlt
    | Or.inr hle => have := Nat.mul_le_mul hle hle; omega
  have hge : (a + 1) * (a + 1) ≤ (b + 1) * (b + 1) := Nat.mul_le_mul hlt hlt
  have hexp : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  cases a with
  | zero =>
    match b with
    | 0 | 1 => simp at heq
    | b' + 2 =>
      have h3 : 3 ≤ b' + 2 + 1 := by omega
      have := Nat.mul_le_mul h3 h3
      omega
  | succ a' => omega

private theorem no_sq_add1_eq_3mul (a b : Nat) (h : a * a + 1 = b + (b + b)) : False := by
  have hmod : (a * a + 1) % 3 = 0 := by rw [h]; omega
  have hmul : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha3 with h0 | h1 | h2
  · rw [h0] at hmul; omega
  · rw [h1] at hmul; omega
  · rw [h2] at hmul; omega

private theorem no_consec_eq_mul_add1 (a b : Nat) (h : a * (a + 1) = b * (a + 1) + 1) : False := by
  have hd : (a + 1) ∣ b * (a + 1) + 1 := ⟨a, by rw [← h, Nat.mul_comm]⟩
  have h1 : (a + 1) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_left (a + 1) b)).mp hd
  have ha := Nat.eq_one_of_dvd_one h1
  have ha0 : a = 0 := by omega
  subst ha0; simp at h

theorem s11_chunk4_eq3_bound :
    ∀ φ ∈ holdouts11 (wrapExGen (eqsAt 1 9 3)), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c4_eq3_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s11_c4_eq3_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_mul_succ_add2 y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_mul_add1 y (m + 2) hy (by omega)
  · exfalso; obtain ⟨y, hy⟩ := hm
    exact no_sq_eq_mul_add1 y (m + 1) (by simp only [Formula.eval, Term.eval, extendEnv] at hy; rw [Nat.mul_add]; omega) (by omega)
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_pos_sq_add1 y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_succ_mul y (m + 1) hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_consec y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_mul_succ_add2 m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_mul_add1 m (y + 2) hy (by omega)
  · exfalso; obtain ⟨y, hy⟩ := hm
    exact no_sq_eq_mul_add1 m (y + 1) (by simp only [Formula.eval, Term.eval, extendEnv] at hy; rw [Nat.mul_add, Nat.mul_comm m y]; omega) (by omega)
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_pos_sq_add1 m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_consec m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_eq_succ_mul m (y + 1) hy

theorem s11_chunk4_eq4_bound :
    ∀ φ ∈ holdouts11 (wrapExGen (eqsAt 1 9 4)), ∀ m : Nat, UniqueSol φ m → m ≤ 9 := by
  rw [s11_c4_eq4_rfl]
  intro φ hφ m ⟨hm, _⟩
  simp only [s11_c4_eq4_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_add1_eq_mul_sq y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_add1_eq_mul_add2 y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm
    exact no_sq_add1_eq_mul_sq y m (by simp only [Formula.eval, Term.eval, extendEnv] at hy; rw [← Nat.mul_assoc, Nat.mul_comm m y, Nat.mul_assoc] at hy; exact hy)
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_add1_eq_3mul y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_add1_eq_mul_add2 m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_add1_eq_3mul m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm
    exact no_sq_add1_eq_mul_sq m y (by simp only [Formula.eval, Term.eval, extendEnv] at hy; rw [← Nat.mul_assoc, Nat.mul_comm (y * y) m] at hy; exact hy)
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_sq_add1_eq_mul_sq m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_consec_eq_mul_add1 y m hy
  · exfalso; obtain ⟨y, hy⟩ := hm
    cases y with
    | zero => simp [Formula.eval, Term.eval, extendEnv] at hy
    | succ y' => exact no_sq_eq_consec (m + 1) y' hy.symm
  · exfalso; obtain ⟨y, hy⟩ := hm; exact no_consec_eq_mul_add1 m y hy
  · exfalso; obtain ⟨y, hy⟩ := hm
    cases m with
    | zero => simp [Formula.eval, Term.eval, extendEnv] at hy
    | succ m' => exact no_sq_eq_consec (y + 1) m' hy.symm

end RayoFOA
