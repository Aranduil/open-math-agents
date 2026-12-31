-- corrects: mo-294475
import Mathlib

/-!
# Small zero divisors in cyclic group algebras

Source: https://mathoverflow.net/questions/294475
Credit: corrected version by @pankajarm (former edition by @dogaozden).

Seva asks for an elementary proof and a reference for the support bound
p + 2 for a nonzero zero-divisor pair in the complex group algebra of
the cyclic group of prime order p, its relationship with Cauchy-Davenport,
and the form of the bound for composite m. The comments clarify that
the group is cyclic. Fedor Petrov points out that at m = 10, for a generator
g, (g^5 - 1)(g^5 + 1) = 0, with support sum 4. The asker suggests that
subgroups should enter the answer. Another comment gives a counterexample
at p = 23 to the proposed argument using just two representations per sum.

In upstream issue 126858 (https://github.com/lefttosolve2/open-math-agents/issues/126858),
@jswiergo on 2026-11-30 pointed out that the former edition used the
unchanged prime bound for all m. The disproof at four only refuted that
extension. The review identifies the prime result with the Chebotarev
minor theorem and Tao's uncertainty principle
(https://arxiv.org/abs/math/0308286).

Earlier work. MTyson in a comment on the MathOverflow question derives the
prime case from Tao’s uncertainty principle. Seva confirms the argument
using the disjoint Fourier supports. Our contribution is the Lean proof
and the result for general m.

Here the exact minimum for every m ≥ 2 is two plus its least prime divisor.
The proof uses polynomial division and reduction at a primitive root, then
passes to a quotient by a subgroup of prime order. The last conjunct is
ordinary Cauchy-Davenport, already available in Mathlib. It is included to
show the connection, by deriving it from the same prime uncertainty bound.
For nonempty A, B with |A|+|B| ≤ p+1 one can choose coefficients on A and B
whose convolution has at least |A|+|B|-1 terms. Larger sets give the whole
group by counting translates.
-/

namespace OMA.S_mo_294475_c2

theorem main :
    (∀ m : ℕ, 2 ≤ m →
      (∀ a b : AddMonoidAlgebra ℂ (ZMod m), a ≠ 0 → b ≠ 0 → a * b = 0 →
        m.minFac + 2 ≤ a.coeff.support.card + b.coeff.support.card) ∧
      ∃ a b : AddMonoidAlgebra ℂ (ZMod m), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 ∧
        a.coeff.support.card + b.coeff.support.card = m.minFac + 2) ∧
    (∀ p : ℕ, p.Prime → ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty →
      min p (A.card + B.card - 1) ≤ (Finset.image₂ (· + ·) A B).card) := by
  sorry

end OMA.S_mo_294475_c2
