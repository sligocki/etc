import RayoFOA.Proofs.Size14.Common

/-!
# Symbolic Proof for `ex(0 = b)` and `ex(ex(0 = b))` (ALL `b`, 0 `decide +kernel`!)

Because `Term.eval` is monotone in `Nat`, `t.eval (fun _ => 0) ≤ t.eval env` for every `env`.
Hence `0 = b` is either satisfied at all-zeros (witness `0`) or UNSAT!
-/

namespace RayoFOA

theorem term_eval_zero_le {d : Nat} (t : Term d) (env : Fin (d + 1) → Nat) :
    t.eval (fun _ => 0) ≤ t.eval env := by
  induction t with
  | zero => exact Nat.le_refl 0
  | var _ => exact Nat.zero_le _
  | succ u ih => exact Nat.succ_le_succ ih
  | add a b iha ihb => exact Nat.add_le_add iha ihb
  | mul a b iha ihb => exact Nat.mul_le_mul iha ihb

theorem s14_exEq_zero_bound (b : Term 1) :
    (∀ m, UniqueSol (.ex (.eq .zero b)) m → m ≤ 67) ∧
    (∀ m, MinSol (.ex (.eq .zero b)) m → m ≤ 77) := by
  by_cases h0 : b.eval (fun _ => 0) = 0
  · exact bound14_of_witness 0 (by omega) ⟨0, by
      have : extendEnv 0 (fun _ : Fin 1 => 0) = (fun _ : Fin 2 => 0) := by
        funext ⟨i, hi⟩; cases i <;> rfl
      simp only [Formula.eval, Term.eval, this, h0]⟩
  · exact bound14_of_unsat fun x ⟨y, heq⟩ => by
      simp only [Formula.eval, Term.eval] at heq
      have hle := term_eval_zero_le b (extendEnv y (fun _ => x))
      omega

theorem s14_exExEq_zero_bound (b : Term 2) :
    (∀ m, UniqueSol (.ex (.ex (.eq .zero b))) m → m ≤ 67) ∧
    (∀ m, MinSol (.ex (.ex (.eq .zero b))) m → m ≤ 77) := by
  by_cases h0 : b.eval (fun _ => 0) = 0
  · exact bound14_of_witness 0 (by omega) ⟨0, 0, by
      have : extendEnv 0 (extendEnv 0 (fun _ : Fin 1 => 0)) = (fun _ : Fin 3 => 0) := by
        funext ⟨i, hi⟩; cases i with | zero => rfl | succ j => cases j <;> rfl
      simp only [Formula.eval, Term.eval, this, h0]⟩
  · exact bound14_of_unsat fun x ⟨y1, y2, heq⟩ => by
      simp only [Formula.eval, Term.eval] at heq
      have hle := term_eval_zero_le b (extendEnv y2 (extendEnv y1 (fun _ => x)))
      omega

end RayoFOA
