import Mathlib

/-!
# Proper initial segments that embed elementarily in a model of arithmetic

Source: https://mathoverflow.net/questions/506403
Problem: https://lefttosolve.com/p/mo-506403
Credit: @nlhoahiep

Does every nonstandard model `M` of Peano arithmetic have a proper initial segment `I` that embeds
elementarily in `M`? By a theorem of Friedman this holds for countable `M`; the open cases are
uncountable models of countable cofinality.

Conventions:
* The language has `0`, the successor, `+` and `*`. `IsPA M` lists the axioms of Peano arithmetic,
  with induction for all first-order formulas with parameters. The order is
  `x ≤ y ↔ ∃ z, x + z = y`.
* An initial segment is a substructure (closed under the operations) that is closed downwards. The
  embedding of `I` in `M` is arbitrary, it need not be the inclusion.
* Nonstandard: some element is not a numeral.
* `main` is the first question of the source, for fully elementary embeddings. The questions on
  `Σ_n`-elementary embeddings and on special classes of models are not included.
-/

namespace OMA.S_mo_506403

open FirstOrder

/-- The function symbols of arithmetic. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | succ : Func 1
  | add : Func 2
  | mul : Func 2

/-- The language of arithmetic. -/
def arith : Language := ⟨Func, fun _ => Empty⟩

variable {M : Type} [arith.Structure M]

/-- The number zero. -/
def zero : M := Language.Structure.funMap (L := arith) Func.zero ![]

/-- The successor. -/
def succ (x : M) : M := Language.Structure.funMap (L := arith) Func.succ ![x]

/-- Addition. -/
def add (x y : M) : M := Language.Structure.funMap (L := arith) Func.add ![x, y]

/-- Multiplication. -/
def mul (x y : M) : M := Language.Structure.funMap (L := arith) Func.mul ![x, y]

variable (M) in
/-- `M` is a model of Peano arithmetic. -/
structure IsPA : Prop where
  succ_ne_zero (x : M) : succ x ≠ zero
  succ_inj (x y : M) : succ x = succ y → x = y
  add_zero (x : M) : add x zero = x
  add_succ (x y : M) : add x (succ y) = succ (add x y)
  mul_zero (x : M) : mul x zero = zero
  mul_succ (x y : M) : mul x (succ y) = add (mul x y) x
  /-- Induction for the formula `φ` in the first variable, with parameters `p`. -/
  induction (k : ℕ) (φ : arith.Formula (Fin (k + 1))) (p : Fin k → M) :
    φ.Realize (Fin.cons zero p : Fin (k + 1) → M) →
    (∀ x, φ.Realize (Fin.cons x p : Fin (k + 1) → M) →
      φ.Realize (Fin.cons (succ x) p : Fin (k + 1) → M)) →
    ∀ x, φ.Realize (Fin.cons x p : Fin (k + 1) → M)

/-- `I` is a proper initial segment. -/
def IsProperInitialSegment (I : arith.Substructure M) : Prop :=
  (∀ x ∈ I, ∀ y z : M, add y z = x → y ∈ I) ∧ ∃ x : M, x ∉ I

/-- Every nonstandard model of Peano arithmetic has a proper initial segment that embeds elementarily
in it. -/
theorem main : ∀ (M : Type) [arith.Structure M], IsPA M →
    (∃ x : M, ∀ n : ℕ, x ≠ succ^[n] zero) →
      ∃ I : arith.Substructure M, IsProperInitialSegment I ∧ Nonempty (I ↪ₑ[arith] M) := by
  sorry

end OMA.S_mo_506403
