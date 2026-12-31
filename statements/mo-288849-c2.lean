-- corrects: mo-288849
import Mathlib

/-!
# An integer identity with exponents that the two-sorted axioms do not prove

Source: user21820, *Unprovable integer identity involving exponentiation*,
https://mathoverflow.net/questions/288849 (2017-12-19).

The theory `T` of the question has two sorts `N` and `Z` (intended interpretation `ℕ` and
`ℤ`), constants `0, 1` and operations `+, ×` on each sort, subtraction on `Z`, and an
exponentiation `x ^ m` with `x` of sort `Z` and `m` of sort `N`. Its axioms say that `Z` is a
commutative ring, that `N` is a commutative semiring, and

  `x^0 = 1`, `x^1 = x`, `1^m = 1`, `x^(m+n) = x^m x^n`, `x^(m n) = (x^m)^n`, `(x y)^m = x^m y^m`.

The question asks: (1) is every identity in the language of `T` that is true in `(ℕ, ℤ)`
provable in `T`? (1*) if so, is every such identity provable from the axioms by substitution
alone? If (1) or (1*) fails, what are explicit counterexamples? The site's text asks for a proof
of completeness or for an explicit true identity that `T` does not prove, with a proof that it
is not provable.

The upstream statement `mo-288849` proves Wilkie's identity in `ℤ`, which the question itself
derives in `T`, and leaves the question open.

What is stated here. The answer to (1) is no, and an explicit counterexample is the identity

  `(0 - 1) ^ (m × m) = (0 - 1) ^ m`   (one variable `m` of sort `N`),

which uses only the operations of `T`. The theorem says that it holds in `(ℕ, ℤ)`, and that
there is a model of `T` (a commutative semiring `N`, a commutative ring `R` and an operation
`E : R → N → R` satisfying the six exponent laws, written `Laws`) in which it fails. By the
soundness of first-order logic, every identity that `T` proves holds in every model of `T`, so
`T` does not prove this identity. Question (1*) was asked only in case (1) holds, so nothing more
is needed. The proof calculus and the soundness theorem are not formalized; only the model is.
-/

namespace OMA.S_mo_288849_c2

/-- The six exponent axioms of `T`, for an exponentiation `E x m` (read `x ^ m`) with base in
the ring sort `R` and exponent in the semiring sort `N`. -/
def Laws (N R : Type) [CommSemiring N] [CommRing R] (E : R → N → R) : Prop :=
  (∀ x, E x 0 = 1) ∧ (∀ x, E x 1 = x) ∧ (∀ m, E 1 m = 1) ∧
  (∀ x m n, E x (m + n) = E x m * E x n) ∧
  (∀ x m n, E x (m * n) = E (E x m) n) ∧
  (∀ x y m, E (x * y) m = E x m * E y m)

/-- The identity `(0 - 1) ^ (m × m) = (0 - 1) ^ m` in a structure for the language of `T`. -/
def Identity (N R : Type) [CommSemiring N] [CommRing R] (E : R → N → R) : Prop :=
  ∀ m : N, E (0 - 1) (m * m) = E (0 - 1) m

theorem main :
    Identity ℕ ℤ (fun x m => x ^ m) ∧
    ∃ (N R : Type) (_ : CommSemiring N) (_ : CommRing R) (E : R → N → R),
      Laws N R E ∧ ¬ Identity N R E := by
  sorry

end OMA.S_mo_288849_c2
