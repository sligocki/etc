import RayoFOA.Proofs.Size12.Common

/-!
# Size 12 Chunk 3: `not(ex(not(...)))` and `not(ex(ex(...)))`

Sub-sliced by inner constructor for fast, low-memory kernel `decide`.
26 holdouts total, all elementary witnesses / mod-3 / mod-4 checks.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- `not(ex(not(...)))` where inner `not` body has size 9 (s' = 8)
theorem s12_notExNotAnds_4 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12AndsAt 1 8 4)))) = [] := by decide

private def s12_notExNotAnds_3_list : List (Formula 0) :=
  [ .not (.ex (.not (.and (.eq .zero (.var 1)) (.ex (.not (.eq (.var 0) (.var 1))))))) ]

theorem s12_notExNotAnds_3_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12AndsAt 1 8 3)))) = s12_notExNotAnds_3_list := by decide

theorem s12_notExNotAnds_3_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12AndsAt 1 8 3)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExNotAnds_3_eq] at h
  simp only [s12_notExNotAnds_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  -- ¬∃y1. ¬(0 = x ∧ ∃y2. y2 ≠ y1) → true iff x = 0
  by_cases hm0 : m = 0
  · omega
  · exfalso; apply hm.1; refine ⟨0, fun h1 => ?_⟩
    simp [Formula.eval, Term.eval, extendEnv] at h1; omega

private def s12_notExNotEx_list : List (Formula 0) :=
  [ .not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.succ (.add (.var 1) (.var 2)))))))
  , .not (.ex (.not (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 2)))))))
  , .not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.succ (.succ (.var 0))))))))
  , .not (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.succ (.mul (.var 0) (.var 0)))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2))))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.add (.var 0) (.var 0))))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 2))))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 2) (.add (.var 1) (.mul (.var 0) (.var 1))))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 2) (.mul (.var 1) (.add (.var 0) (.var 2))))))))
  , .not (.ex (.not (.ex (.not (.eq (.var 2) (.mul (.var 2) (.add (.var 0) (.var 1))))))))
  ]

theorem s12_notExNotEx_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12WrapEx (enumPrunedFormulas 2 8))))) = s12_notExNotEx_list := by decide

theorem s12_notExNotEx_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12WrapEx (enumPrunedFormulas 2 8))))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExNotEx_eq] at h
  simp only [s12_notExNotEx_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ∀y1. ∃y2. y2² = S(y1 + x): false at y1 = 2 (y2² = x + 3? pick y1 = 4*m + 2 → y2² ≡ 3 mod 4? no, pick y1 = 1 + 3*m? pick y1 = 0 at m=1: y2²=2!)
    -- Actually for ANY m, pick y1 = 4 - (m % 4) + 1? Even simpler: pick y1 = (m + 1) * (m + 1) + 1 - m?
    -- Wait: (m+1)² < (m+1)² + 1 < (m+2)², so S(y1 + m) = (m+1)² + 1 has y1 = m*m + m + 1!
    exfalso; apply hm.1; refine ⟨m * m + m + 1, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hlo : (m + 1) * (m + 1) < y2 * y2 := by
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hhi : y2 * y2 < (m + 2) * (m + 2) := by
      have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    by_cases hle : y2 ≤ m + 1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : m + 2 ≤ y2 := by omega
      have := Nat.mul_le_mul hge hge; omega
  · -- ∀y1. ∃y2. y2² = y1 * Sx: false for all m (pick y1 = (m + 1) * 2 → y2² = 2*(m+1)²? or y1 = 2*(m+1)? No, y1 = 1 gives y2² = m + 1; pick y1 = m + 2 → (m+1)² < (m+2)(m+1) < (m+2)²!)
    exfalso; apply hm.1; refine ⟨m + 2, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hlo : (m + 1) * (m + 1) < y2 * y2 := by
      have : (m + 1) * (m + 1) < (m + 2) * (m + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have hhi : y2 * y2 < (m + 2) * (m + 2) := by
      have : (m + 2) * (m + 1) < (m + 2) * (m + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    by_cases hle : y2 ≤ m + 1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : m + 2 ≤ y2 := by omega
      have := Nat.mul_le_mul hge hge; omega
  · -- ∀y1. ∃y2. y1 + x = y2 + 3: true iff x ≥ 3 (so sat at 3 and 4)
    have h3 := hm.2 3 (fun ⟨y1, hnot⟩ => hnot ⟨y1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    have h4 := hm.2 4 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    omega
  · -- ∀y1. ∃y2. y1 + x = S(y2²): false for all m (pick y1 = m*m + m + 2 → y1 + m = (m+1)² + 1 = S(y2²) → y2² = (m+1)²... wait pick y1 = m*m + m + 3 → y2² = (m+1)² + 1!)
    exfalso; apply hm.1; refine ⟨m * m + m + 3, fun ⟨y2, hy2⟩ => ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy2
    have hlo : (m + 1) * (m + 1) < y2 * y2 := by
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hhi : y2 * y2 < (m + 2) * (m + 2) := by
      have : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    by_cases hle : y2 ≤ m + 1
    · have := Nat.mul_le_mul hle hle; omega
    · have hge : m + 2 ≤ y2 := by omega
      have := Nat.mul_le_mul hge hge; omega
  · -- ¬∃y1. ¬∃y2. y1 ≠ y2 * (x * x): true at x = 1, 2 (for any y1, pick y2 = y1 + 1)
    have h1 := hm.2 1 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    have h2 := hm.2 2 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    omega
  · -- ¬∃y1. ¬∃y2. y1 ≠ x * (y2 + y2): true at x = 1, 2 (pick y2 = y1 + 1)
    have h1 := hm.2 1 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    have h2 := hm.2 2 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    omega
  · -- ¬∃y1. ¬∃y2. y1 ≠ x * (y2 * x): true at x = 1, 2 (pick y2 = y1 + 1)
    have h1 := hm.2 1 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]⟩)
    have h2 := hm.2 2 (fun ⟨y1, hnot⟩ => hnot ⟨y1 + 1, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    omega
  · -- ¬∃y1. ¬∃y2. x ≠ y1 + y2 * y1: true at x = 1, 2 (pick y2 = x + 1 when y1 > 0, wait: if y1 = 0 then x ≠ 0 holds for all x ≥ 1!)
    have h1 := hm.2 1 (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    have h2 := hm.2 2 (fun ⟨y1, hnot⟩ => hnot ⟨3, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    omega
  · -- ¬∃y1. ¬∃y2. x ≠ y1 * (y2 + x): true at x = 1, 2 (pick y2 = 2)
    have h1 := hm.2 1 (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    have h2 := hm.2 2 (fun ⟨y1, hnot⟩ => hnot ⟨3, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    omega
  · -- ¬∃y1. ¬∃y2. x ≠ x * (y2 + y1): true at x = 1, 2 (pick y2 = 2)
    have h1 := hm.2 1 (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    have h2 := hm.2 2 (fun ⟨y1, hnot⟩ => hnot ⟨2, by simp [Formula.eval, Term.eval, extendEnv]; omega⟩)
    omega

-- `not(ex(ex(...)))` where inner `ex` body has size 9 (s' = 8)
theorem s12_notExExEqs_2 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 2)))) = [] := by decide
theorem s12_notExExEx :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12WrapEx (enumPrunedFormulas 3 8))))) = [] := by decide

private def s12_notExExEqs_1_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.var 2) (.add (.var 0) (.add (.var 0) (.mul (.var 1) (.var 1)))))))
  , .not (.ex (.ex (.eq (.var 2) (.add (.add (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))))
  ]

theorem s12_notExExEqs_1_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 1)))) = s12_notExExEqs_1_list := by decide

theorem s12_notExExEqs_1_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 1)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExExEqs_1_eq] at h
  simp only [s12_notExExEqs_1_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exfalso; apply hm.1; refine ⟨m % 2, m / 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  · exfalso; apply hm.1; refine ⟨m % 2, m / 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

private def s12_notExExEqs_3_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.add (.var 0) (.var 0)) (.mul (.var 2) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 1) (.add (.var 1) (.var 2))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.mul (.var 2) (.succ (.succ (.var 1)))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.add (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.var 1))))))
  , .not (.ex (.ex (.eq (.mul (.var 1) (.var 1)) (.add (.var 2) (.mul (.var 0) (.var 1))))))
  ]

theorem s12_notExExEqs_3_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 3)))) = s12_notExExEqs_3_list := by decide

private theorem nat_mul_succ_even (n : Nat) : (n + n * n) % 2 = 0 := by
  have : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases this with h0 | h1
  · rw [Nat.add_mod, Nat.mul_mod, h0]
  · rw [Nat.add_mod, Nat.mul_mod, h1]

theorem s12_notExExEqs_3_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 3)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExExEqs_3_eq] at h
  simp only [s12_notExExEqs_3_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ¬∃y1 y2. 2*y2 = x + y1²: always false (y1 = m, y2 = (m + m*m)/2)
    exfalso; apply hm.1; refine ⟨m, (m + m * m) / 2, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have := nat_mul_succ_even m; omega
  · -- ¬∃y1 y2. 2*y2 = x*(y1 + x): always false (y1 = m, y2 = m*m)
    exfalso; apply hm.1; refine ⟨m, m * m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv, Nat.mul_add]
  · -- ¬∃y1 y2. y2² = y1 + (y1 + x): always false (y2 = m, y1 = (m*m - m)/2)
    exfalso; apply hm.1; refine ⟨(m * m - m) / 2, m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have hge : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
    have hev := nat_mul_succ_even m; omega
  · -- ¬∃y1 y2. y2² = x*(y1 + 2): always false (m = 0 → y1=0,y2=0; m ≥ 1 → y2 = 2*m, y1 = 4*m - 2)
    exfalso; apply hm.1
    cases m with
    | zero => exact ⟨0, 0, rfl⟩
    | succ k =>
      refine ⟨4 * k + 2, 2 * (k + 1), ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      have h4 : 4 * k + 2 + 1 + 1 = 4 * (k + 1) := by omega
      rw [h4, Nat.mul_comm (k + 1) (4 * (k + 1)), Nat.mul_assoc, Nat.mul_left_comm (k + 1) 2 (k + 1), ← Nat.mul_assoc 2 2, Nat.mul_assoc 4]
  · -- ¬∃y1 y2. y2² = x + (y1 + y1): always false (same as #3)
    exfalso; apply hm.1; refine ⟨(m * m - m) / 2, m, ?_⟩
    simp only [Formula.eval, Term.eval, extendEnv]
    have hge : m ≤ m * m := by cases m with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
    have hev := nat_mul_succ_even m; omega
  · -- ¬∃y1 y2. y2² = x + y1²: sat at x = 2 (y2² - y1² ≠ 2 mod 4)
    have h2 : Sat (.not (.ex (.ex (.eq (.mul (.var 0) (.var 0)) (.add (.var 2) (.mul (.var 1) (.var 1))))))) 2 := by
      rintro ⟨y1, y2, hy⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy
      have hsq : ∀ n : Nat, (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := fun n => by
        have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases this with h0 | h1 | h2 | h3
        · left; rw [Nat.mul_mod, h0]
        · right; rw [Nat.mul_mod, h1]
        · left; rw [Nat.mul_mod, h2]
        · right; rw [Nat.mul_mod, h3]
      rcases hsq y1 with hy1 | hy1 <;> rcases hsq y2 with hy2 | hy2 <;> omega
    have := hm.2 2 h2; omega
  · -- ¬∃y1 y2. y1² = x + y2*y1: always false (m = 0 → y1=0,y2=0; m ≥ 1 → y1 = m, y2 = m - 1)
    exfalso; apply hm.1
    cases m with
    | zero => exact ⟨0, 0, rfl⟩
    | succ k =>
      refine ⟨k + 1, k, ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv]
      simp [Nat.mul_add, Nat.add_mul]; omega

private def s12_notExExEqs_4_list : List (Formula 0) :=
  [ .not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.var 2)))))) ]

theorem s12_notExExEqs_4_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 4)))) = s12_notExExEqs_4_list := by decide

theorem s12_notExExEqs_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12EqsAt 2 8 4)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExExEqs_4_eq] at h
  simp only [s12_notExExEqs_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  -- ¬∃y1 y2. S(y2²) = y1 * Sx: sat at x = 2 (3 ∤ y2² + 1)
  have h2 : Sat (.not (.ex (.ex (.eq (.succ (.mul (.var 0) (.var 0))) (.mul (.var 1) (.succ (.var 2))))))) 2 := by
    rintro ⟨y1, y2, hy⟩
    simp only [Formula.eval, Term.eval, extendEnv] at hy
    have hmod : (y2 * y2 + 1) % 3 = 0 := by omega
    have : y2 % 3 = 0 ∨ y2 % 3 = 1 ∨ y2 % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · rw [Nat.add_mod, Nat.mul_mod, h0] at hmod; simp at hmod
    · rw [Nat.add_mod, Nat.mul_mod, h1] at hmod; simp at hmod
    · rw [Nat.add_mod, Nat.mul_mod, h2] at hmod; simp at hmod
  have := hm.2 2 h2; omega

private def s12_notExExNot_list : List (Formula 0) :=
  [ .not (.ex (.ex (.not (.ex (.eq (.var 1) (.mul (.var 3) (.add (.var 0) (.var 2))))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 0) (.var 3)) (.add (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
  , .not (.ex (.ex (.not (.ex (.eq (.add (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))))))
  ]

theorem s12_notExExNot_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 8))))) = s12_notExExNot_list := by decide

theorem s12_notExExNot_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12WrapNot (enumPrunedFormulas 2 8))))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExExNot_eq] at h
  simp only [s12_notExExNot_list, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · -- ¬∃y1 y2. ¬∃y3. y2 = x*(y3 + y1): false for m ≥ 1 (take y1 = 1, y2 = 0)
    by_cases hm0 : m = 0
    · omega
    · exfalso; apply hm.1; refine ⟨1, 0, fun ⟨y3, hy3⟩ => ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy3
      have hpos : 0 < m * (y3 + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.succ_pos y3)
      omega
  · -- ¬∃y1 y2. ¬∃y3. y3 + x = y2 + y1: false for m ≥ 1 (take y1 = 0, y2 = 0)
    by_cases hm0 : m = 0
    · omega
    · exfalso; apply hm.1; refine ⟨0, 0, fun ⟨y3, hy3⟩ => ?_⟩
      simp [Formula.eval, Term.eval, extendEnv] at hy3; omega
  · -- ¬∃y1 y2. ¬∃y3. y3 + x = y2 * y1: false for m ≥ 1 (take y1 = 0, y2 = 0)
    by_cases hm0 : m = 0
    · omega
    · exfalso; apply hm.1; refine ⟨0, 0, fun ⟨y3, hy3⟩ => ?_⟩
      simp [Formula.eval, Term.eval, extendEnv] at hy3; omega
  · -- ¬∃y1 y2. ¬∃y3. y3 * x = y2 * y1: false for m ≥ 2 (take y1 = 1, y2 = 1)
    by_cases hle : m ≤ 1
    · omega
    · exfalso; apply hm.1; refine ⟨1, 1, fun ⟨y3, hy3⟩ => ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy3
      cases y3 with
      | zero => simp at hy3
      | succ k => have : (k + 1) * m ≥ m := Nat.le_mul_of_pos_left _ (by omega); omega
  · -- ¬∃y1 y2. ¬∃y3. y2 + y1 = y3 * x: false for m ≥ 2 (take y1 = 1, y2 = 0)
    by_cases hle : m ≤ 1
    · omega
    · exfalso; apply hm.1; refine ⟨1, 0, fun ⟨y3, hy3⟩ => ?_⟩
      simp only [Formula.eval, Term.eval, extendEnv] at hy3
      cases y3 with
      | zero => simp at hy3
      | succ k => have : (k + 1) * m ≥ m := Nat.le_mul_of_pos_left _ (by omega); omega

theorem s12_notExNotEqs_1 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 1)))) = [] := by decide
theorem s12_notExNotEqs_2 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 2)))) = [] := by decide
theorem s12_notExNotEqs_3 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 3)))) = [] := by decide
theorem s12_notExNotEqs_4 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapNot (s12EqsAt 1 8 4)))) = [] := by decide

theorem s12_notExExAnds_3 :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12AndsAt 2 8 3)))) = [] := by decide

private def s12_notExExAnds_4_list : List (Formula 0) :=
  [ .not (.ex (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.not (.eq (.var 0) (.var 2))))))
  ]

theorem s12_notExExAnds_4_eq :
    holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12AndsAt 2 8 4)))) = s12_notExExAnds_4_list := by decide

theorem s12_notExExAnds_4_bound (φ : Formula 0)
    (h : φ ∈ holdoutsSafe12 (s12WrapNot (s12WrapEx (s12WrapEx (s12AndsAt 2 8 4)))))
    (m : Nat) (hm : UniqueSol φ m) : m ≤ 12 := by
  rw [s12_notExExAnds_4_eq] at h
  simp only [s12_notExExAnds_4_list, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exfalso; apply hm.1
  refine ⟨m + 2, m + 1, ?_, ?_⟩
  · simp [Formula.eval, Term.eval, extendEnv]
  · simp [Formula.eval, Term.eval, extendEnv]

end RayoFOA
