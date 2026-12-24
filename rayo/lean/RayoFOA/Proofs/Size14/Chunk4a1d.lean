import RayoFOA.Proofs.Size14.Chunk4a1b

/-!
# Size 14 Chunk 4a1d: `not(ex(ex(eq)))` at `sa = 1`, `a = x`, `tag = 3` (`decide +kernel`, 0 holdouts)

Uses a fast pure-`Nat` positive-bound decider (`notExExPosBoundDecider`) and splits `b = u * v`
by `(size u, size v) ∈ {(1,7), (2,6), (3,5), (4,4)}` so peak RAM stays very low.
-/

namespace RayoFOA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def termGe1X : Term 2 → Bool
  | .var ⟨2, _⟩ => true
  | .succ _ => true
  | .add a b => termGe1X a || termGe1X b
  | .mul a b => termGe1X a && termGe1X b
  | _ => false

private theorem termGe1X_sound (t : Term 2) (h : termGe1X t = true)
    (env : Fin 3 → Nat) (hx : 1 ≤ env 2) : 1 ≤ t.eval env := by
  induction t with
  | zero => simp [termGe1X] at h
  | var i =>
    rcases i with ⟨iv, _⟩
    match iv with
    | 2 => exact hx
    | 0 | 1 => simp [termGe1X] at h
  | succ _ => simp [Term.eval]
  | add a b iha ihb =>
    simp only [termGe1X, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGe1X, Bool.and_eq_true] at h
    simp only [Term.eval]
    have ha := iha h.1
    have hb := ihb h.2
    exact Nat.mul_le_mul ha hb

private def termGeVar2X (i : Fin 3) : Term 2 → Bool
  | .zero => false
  | .var j => j == i
  | .succ t => termGeVar2X i t
  | .add a b => termGeVar2X i a || termGeVar2X i b
  | .mul a b => (termGeVar2X i a && termGe1X b) || (termGeVar2X i b && termGe1X a)

private theorem termGeVar2X_sound (i : Fin 3) (t : Term 2) (h : termGeVar2X i t = true)
    (env : Fin 3 → Nat) (hx : 1 ≤ env 2) : env i ≤ t.eval env := by
  induction t with
  | zero => simp [termGeVar2X] at h
  | var j =>
    simp only [termGeVar2X, beq_iff_eq] at h
    subst h; exact Nat.le_refl _
  | succ u ih =>
    simp only [termGeVar2X] at h
    have := ih h; simp only [Term.eval]; omega
  | add a b iha ihb =>
    simp only [termGeVar2X, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | mul a b iha ihb =>
    simp only [termGeVar2X, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Term.eval]
    rcases h with ⟨ha, hb1⟩ | ⟨hb, ha1⟩
    · have h1 := iha ha
      have h2 := termGe1X_sound b hb1 env hx
      have := Nat.mul_le_mul h1 h2; simp only [Nat.mul_one] at this; exact this
    · have h1 := ihb hb
      have h2 := termGe1X_sound a ha1 env hx
      have := Nat.mul_le_mul h2 h1; simp only [Nat.one_mul] at this; exact this

private def termPosBoundVar2 (i : Fin 3) : Term 2 → Bool
  | .zero => false
  | .var j => j == i
  | .succ t => termGeVar2X i t
  | .add a b => termGeVar2X i a || termGeVar2X i b
  | .mul a b => termPosBoundVar2 i a || termPosBoundVar2 i b

private theorem termPosBoundVar2_sound (i : Fin 3) (t : Term 2) (h : termPosBoundVar2 i t = true)
    (env : Fin 3 → Nat) (hx : 1 ≤ env 2) (hpos : 1 ≤ t.eval env) : env i ≤ t.eval env := by
  induction t with
  | zero => simp [termPosBoundVar2] at h
  | var j =>
    simp only [termPosBoundVar2, beq_iff_eq] at h
    subst h; exact Nat.le_refl _
  | succ u =>
    simp only [termPosBoundVar2] at h
    have := termGeVar2X_sound i u h env hx
    simp only [Term.eval]; omega
  | add a b =>
    simp only [termPosBoundVar2, Bool.or_eq_true] at h
    simp only [Term.eval]
    rcases h with ha | hb
    · have := termGeVar2X_sound i a ha env hx; omega
    · have := termGeVar2X_sound i b hb env hx; omega
  | mul a b iha ihb =>
    simp only [termPosBoundVar2, Bool.or_eq_true] at h
    simp only [Term.eval] at hpos ⊢
    have ha_pos : 1 ≤ a.eval env := by
      cases ha0 : a.eval env with
      | zero => rw [ha0] at hpos; simp at hpos
      | succ _ => omega
    have hb_pos : 1 ≤ b.eval env := by
      cases hb0 : b.eval env with
      | zero => rw [hb0] at hpos; simp at hpos
      | succ _ => omega
    rcases h with ha | hb
    · have h1 := iha ha ha_pos
      have := Nat.mul_le_mul h1 hb_pos; simp only [Nat.mul_one] at this; exact this
    · have h1 := ihb hb hb_pos
      have := Nat.mul_le_mul ha_pos h1; simp only [Nat.one_mul] at this; exact this

private def checkPosBound (b : Term 2) (c : Nat) : Bool :=
  c > 0 && termPosBoundVar2 0 b && termPosBoundVar2 1 b &&
  (List.range (c + 1)).all fun y1 =>
    (List.range (c + 1)).all fun y2 =>
      b.eval (extendEnv y2 (extendEnv y1 (fun _ => c))) != c

private def verdictNotExExPosBound : Formula 0 → Verdict
  | .not (.ex (.ex (.eq (.var ⟨2, _⟩) b))) =>
    if checkPosBound b 1 then .witness 1
    else if checkPosBound b 2 then .witness 2
    else if checkPosBound b 3 then .witness 3
    else if checkPosBound b 4 then .witness 4
    else if checkPosBound b 5 then .witness 5
    else .unknown
  | _ => .unknown

private theorem checkPosBound_sound (b : Term 2) (c : Nat) (h : checkPosBound b c = true) :
    Sat (.not (.ex (.ex (.eq (.var 2) b)))) c := by
  simp only [checkPosBound, Bool.and_eq_true, decide_eq_true_eq,
             List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hc, hb0⟩, hb1⟩, hall⟩
  rintro ⟨y1, y2, heq⟩
  simp only [Formula.eval, Term.eval, extendEnv] at heq
  let env : Fin 3 → Nat := extendEnv y2 (extendEnv y1 (fun _ => c))
  have hpos : 1 ≤ b.eval env := by rw [← heq]; omega
  have hy2 : y2 ≤ c := by
    have := termPosBoundVar2_sound 0 b hb0 env (by simp [env, extendEnv]; omega) hpos
    simp only [env, extendEnv] at this; omega
  have hy1 : y1 ≤ c := by
    have := termPosBoundVar2_sound 1 b hb1 env (by simp [env, extendEnv]; omega) hpos
    simp only [env, extendEnv] at this; omega
  exact hall y1 (by omega) y2 (by omega) heq.symm

private theorem verdictNotExExPosBound_sound (φ : Formula 0) :
    (verdictNotExExPosBound φ).Holds φ := by
  match φ with
  | .not (.ex (.ex (.eq (.var ⟨2, _⟩) b))) =>
    simp only [verdictNotExExPosBound]
    split; · exact checkPosBound_sound b 1 ‹_›
    split; · exact checkPosBound_sound b 2 ‹_›
    split; · exact checkPosBound_sound b 3 ‹_›
    split; · exact checkPosBound_sound b 4 ‹_›
    split; · exact checkPosBound_sound b 5 ‹_›
    trivial
  | .eq _ _ | .and _ _ | .ex _
  | .not (.eq _ _) | .not (.not _) | .not (.and _ _)
  | .not (.ex (.eq _ _)) | .not (.ex (.not _)) | .not (.ex (.and _ _))
  | .not (.ex (.ex (.not _))) | .not (.ex (.ex (.and _ _))) | .not (.ex (.ex (.ex _)))
  | .not (.ex (.ex (.eq .zero _))) | .not (.ex (.ex (.eq (.succ _) _)))
  | .not (.ex (.ex (.eq (.add _ _) _))) | .not (.ex (.ex (.eq (.mul _ _) _)))
  | .not (.ex (.ex (.eq (.var ⟨0, _⟩) _))) | .not (.ex (.ex (.eq (.var ⟨1, _⟩) _))) =>
    trivial

def notExExPosBoundDecider : Decider :=
  ⟨verdictNotExExPosBound, verdictNotExExPosBound_sound⟩

def ds14_notExExEq_tag3 : List Decider :=
  [ pnfDecider, notExExPosBoundDecider, notExParamExtDecider
  , notExExDom2Decider, notExExGridDecider 2 ]

def s14EqsMulSub (d : Nat) (a0 : Term d) (su sv : Nat) : List (Formula d) :=
  (enumPrunedTerms d su).flatMap fun u =>
    if u.isZero || u.isOne then []
    else
      (enumPrunedTerms d sv).flatMap fun v =>
        if v.isZero || v.isOne then []
        else if su < sv || u.cmp v == .lt then [.eq a0 (.mul u v)] else []

theorem s14_notExExEq_1_v2_mul17 :
    holdoutsPipelineSafe ds14_notExExEq_tag3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.var 2) 1 7)))) = [] := by
  decide +kernel

theorem s14_notExExEq_1_v2_mul26 :
    holdoutsPipelineSafe ds14_notExExEq_tag3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.var 2) 2 6)))) = [] := by
  decide +kernel

theorem s14_notExExEq_1_v2_mul35 :
    holdoutsPipelineSafe ds14_notExExEq_tag3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.var 2) 3 5)))) = [] := by
  decide +kernel

theorem s14_notExExEq_1_v2_mul44 :
    holdoutsPipelineSafe ds14_notExExEq_tag3 .both 67
      (s14WrapNot (s14WrapEx (s14WrapEx (s14EqsMulSub 2 (.var 2) 4 4)))) = [] := by
  decide +kernel

end RayoFOA
