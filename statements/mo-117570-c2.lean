-- corrects: mo-117570
import Mathlib

/-!
# Binary operation on subsets of rings

Source: https://mathoverflow.net/questions/117570
Credit: corrected version by @pankajarm (former edition by @JeremyDevs).

The question. Let R be a non-zero commutative ring with identity. The idempotents of R form
a group under x * y = x + y - 2xy. Now let T be the set of all x in R with x^3 = x. Is there
any general binary operation on T that makes T a (semi)group?

What is stated. A general operation is read as in the question's model x + y - 2xy: one
polynomial f in two variables with integer coefficients, used in every non-zero commutative
ring R. `main` has two parts.
* Semigroup: yes. There is such an f for which, in every R, the set T is closed under
  (x, y) -> f(x, y) and the operation is associative on T (the proof takes f = ab, the
  product of R).
* Group: no. There is no such f for which, in every R, the set T is closed under f, f is
  associative on T, T has a two-sided identity for f and every element of T has a two-sided
  inverse in T.

Reading choices. The polynomial is not required to be symmetric; the negative part is then
stronger than for symmetric polynomials. Closure of T under f is part of both properties. The
identity element may depend on R.

What changed. The former edition stated only that T carries some group structure, which holds
for every nonempty set and says nothing about an operation given by a formula. The site's
review flagged it for that. This edition states the answer for operations given by one
polynomial, which is the reading the answer at the source (Pace Nielsen) turns to after noting
that the literal question is trivial.

Earlier work. The answer at the source (Pace Nielsen) gives the product for the semigroup part
and, for symmetric polynomials, a coefficient computation for the group part. A comment at the
source (Benjamin Steinberg) says that there is no natural operation. The proof here is a
different, shorter argument that needs no symmetry: reduction mod 2 maps T(Z) = {-1, 0, 1}
onto T(Z/2) = {0, 1} and commutes with f, and a group with three elements has no such map onto
a group with two elements.
-/

namespace OMA.S_mo_117570_c2

/-- The set of all x in R with x^3 = x. -/
def T (R : Type) [CommRing R] : Set R := {x | x ^ 3 = x}

/-- The operation given on R by the integer polynomial f in the variables a = X 0, b = X 1. -/
noncomputable def op (f : MvPolynomial (Fin 2) ℤ) (R : Type) [CommRing R] (x y : R) : R :=
  MvPolynomial.aeval ![x, y] f

/-- T is closed under the operation of f, and the operation is associative on T. -/
def IsSemigroupOn (f : MvPolynomial (Fin 2) ℤ) (R : Type) [CommRing R] : Prop :=
  (∀ x ∈ T R, ∀ y ∈ T R, op f R x y ∈ T R) ∧
  ∀ x ∈ T R, ∀ y ∈ T R, ∀ z ∈ T R, op f R (op f R x y) z = op f R x (op f R y z)

/-- The operation of f makes T a group: a semigroup with a two-sided identity in T and
two-sided inverses in T. -/
def IsGroupOn (f : MvPolynomial (Fin 2) ℤ) (R : Type) [CommRing R] : Prop :=
  IsSemigroupOn f R ∧
  ∃ e ∈ T R, (∀ x ∈ T R, op f R e x = x ∧ op f R x e = x) ∧
    ∀ x ∈ T R, ∃ y ∈ T R, op f R x y = e ∧ op f R y x = e

theorem main :
    (∃ f : MvPolynomial (Fin 2) ℤ, ∀ (R : Type) [CommRing R] [Nontrivial R], IsSemigroupOn f R) ∧
    ¬ ∃ f : MvPolynomial (Fin 2) ℤ, ∀ (R : Type) [CommRing R] [Nontrivial R], IsGroupOn f R := by
  sorry

end OMA.S_mo_117570_c2
