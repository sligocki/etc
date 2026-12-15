/-!
# Core Definitions for `Rayo_FOA(n)`

Minimal, dependency-free definitions of first-order Peano arithmetic over
`{0, S, +, *, =}` with logical connectives `{¬, ∧, ∃}`, AST size, semantics
over `Nat`, and the `IsRayoFOA n k` relation.

Variables use de Bruijn indices (`Fin (d + 1)` at binder depth `d`):
- `⟨0, _⟩` is the innermost bound variable (or the free variable `x` when `d = 0`).
- `Fin.last d` (`⟨d, _⟩`) is always the top-level free variable `x`.
-/

namespace RayoFOA

/-- A term in `{0, S, +, *}` at quantifier nesting depth `d`. -/
inductive Term (d : Nat) : Type where
  | zero : Term d
  | var  : Fin (d + 1) → Term d
  | succ : Term d → Term d
  | add  : Term d → Term d → Term d
  | mul  : Term d → Term d → Term d
  deriving DecidableEq, Repr

/-- A first-order formula over `{=}` and `{¬, ∧, ∃}` at binder depth `d`. -/
inductive Formula : Nat → Type where
  | eq  {d : Nat} : Term d → Term d → Formula d
  | not {d : Nat} : Formula d → Formula d
  | and {d : Nat} : Formula d → Formula d → Formula d
  | ex  {d : Nat} : Formula (d + 1) → Formula d
  deriving DecidableEq, Repr

/-- AST node count of a term (every constructor counts as 1). -/
def Term.size {d : Nat} : Term d → Nat
  | .zero     => 1
  | .var _    => 1
  | .succ t   => 1 + t.size
  | .add a b  => 1 + a.size + b.size
  | .mul a b  => 1 + a.size + b.size

/-- AST node count of a formula (`=`, `¬`, `∧`, `∃` each count as 1). -/
def Formula.size {d : Nat} : Formula d → Nat
  | .eq a b  => 1 + a.size + b.size
  | .not f   => 1 + f.size
  | .and a b => 1 + a.size + b.size
  | .ex f    => 1 + f.size

/-- Extend a variable environment with a new innermost bound variable `v`. -/
def extendEnv {d : Nat} (v : Nat) (env : Fin (d + 1) → Nat) : Fin (d + 2) → Nat
  | ⟨0, _⟩     => v
  | ⟨i + 1, h⟩ => env ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Evaluate a term in `Nat` under assignment `env`. -/
def Term.eval {d : Nat} (env : Fin (d + 1) → Nat) : Term d → Nat
  | .zero     => 0
  | .var i    => env i
  | .succ t   => t.eval env + 1
  | .add a b  => a.eval env + b.eval env
  | .mul a b  => a.eval env * b.eval env

/-- Standard truth semantics of a formula in `(Nat, 0, S, +, *, =)`. -/
def Formula.eval {d : Nat} (env : Fin (d + 1) → Nat) : Formula d → Prop
  | .eq a b  => a.eval env = b.eval env
  | .not f   => ¬ f.eval env
  | .and a b => a.eval env ∧ b.eval env
  | .ex f    => ∃ v : Nat, f.eval (extendEnv v env)

/-- Convenience: `Sat φ k` means top-level formula `φ(x)` holds at `x = k`. -/
def Sat (φ : Formula 0) (k : Nat) : Prop :=
  φ.eval (fun _ => k)

/-- `UniqueSol φ k` means `k` is the unique natural number satisfying `φ`. -/
def UniqueSol (φ : Formula 0) (k : Nat) : Prop :=
  Sat φ k ∧ ∀ m : Nat, Sat φ m → m = k

/-- `IsRayoFOA n k` means `k = Rayo_FOA(n)`: some size-`n` formula uniquely
    defines `k`, and no size-`n` formula uniquely defines any `m > k`. -/
def IsRayoFOA (n k : Nat) : Prop :=
  (∃ φ : Formula 0, φ.size = n ∧ UniqueSol φ k) ∧
  (∀ φ : Formula 0, φ.size = n → ∀ m : Nat, UniqueSol φ m → m ≤ k)

end RayoFOA
