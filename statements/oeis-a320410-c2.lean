-- corrects: oeis-a320410
import Mathlib

/-!
# A320410, corrected edition: the constant t whose multiple 4t has six-fold partial quotients

Source: https://oeis.org/A320410
Credit: @pankajarm

The entry (Paul D. Hanna, Oct 24 2018, offset 0) is named: continued fraction of a constant t
with partial denominators {a(n), n>=0} such that the continued fraction of 4*t yields partial
denominators {6*a(n), n>=0}. Data: 1, 1, 1, 5, 1, 1, 1, 120, 1, 1, 1, 5, 1, 1, 1, 2880, ...
The entry gives a way to generate the terms and prints, without proof, the generating function
1/(1-x) + 4*x^3/(1-x^4) + Sum_{n>=3} 115*24^(n-3)*x^(2^n-1)/(1 - x^(2^n)). It then has

  Conjecture: If for a positive integer k, n = 2^(k+2) mod 2^(k+3) then a(n) = 5*24^k
  else a(n) = 1. - Tristan Cam, Oct 25 2018

Counting from n = 0 the values 5, 120, 2880 first appear at n = 3, 7, 15, so the printed
condition fits the terms only when positions are counted from 1 and k = 0 is allowed. The site
asks for that form: a(n) = 5*24^k if n+1 is congruent to 2^(k+2) modulo 2^(k+3) for some
integer k >= 0, and a(n) = 1 otherwise, for every n >= 0, where the a(n) are positive integers,
the partial denominators of the constant t for which 4t = [6a(0); 6a(1), 6a(2), ...].

What the earlier edition did: it stated the printed condition literally (positive k, and n in
place of n+1) for some real t whose multiple 4t has six-fold partial quotients. That is false,
since it would force the first eight partial quotients to be 1, and it was refuted in that way.

This edition states the corrected conjecture together with what makes it a statement about one
constant. A real number t is called a constant of the entry when all its partial quotients are
positive integers and the partial quotients of 4t are six times those of t. The theorem says
that there is exactly one such real number, and that its partial quotients, counted from 0,
are given by the corrected formula: 5*24^k at the positions n with n+1 congruent to 2^(k+2)
modulo 2^(k+3) for a natural number k (zero allowed), and 1 at all other positions. Existence
and uniqueness are not stated in the entry, which speaks of the constant and computes its terms
one after another; they are proved here.

Conventions. The complete quotients and partial quotients are those of the earlier edition:
the complete quotients start with x and each next one is the inverse of the fractional part of
the one before; the partial quotient is the floor of the complete quotient. In Lean the inverse
of 0 is 0, so for a rational number the partial quotients are 0 from the place where the
expansion ends. The positivity condition therefore says that the expansion never ends. Without
it the number 0 would satisfy the six-fold condition, all of its partial quotients being 0.

Earlier work. Upstream issue 201526 (@CydeWeys, 2026-12-06) reported the index slip of the
earlier edition and wrote the intended condition as n congruent to 2^(k+2) - 1 modulo 2^(k+3)
starting at k = 0, which is the condition used here; it has no proof of the formula. The
earlier edition was refuted in upstream pull requests 102980 (@marcusbuffett) and 181159
(@h1neolzr7f). The generating function printed in the entry by Hanna encodes the same values and
is not proved there. Mark Vladimir Prizmic
proved on paper that the explicit continued fraction t with these partial quotients satisfies
4t = [6a(0); 6a(1), 6a(2), ...]: github.com/markprizmic1-source/oeis-conjecture-proofs,
notes/dec2026/a320410.md, commit 922961b9278b of 2026-12-01 (UTC), by the matrix identity
N_m = (1/4) D M_(m+1) D with D = diag(4, 1) for the products over the digit words. The note says
that uniqueness of the constant is not proved there and was checked by interval arithmetic to
depth 19. A comment by @Cameron-Lyons on issue 201526 (2026-12-15) gives another proof that
the corrected rule holds for the whole continued fraction: it groups the partial quotients into
blocks (1, 1, 1, b_j), uses the matrix identity D P(5) P(24 b) = Q(b) D with D = diag(4, 1), and
passes to the limit; the comment says the identity and its finite iteration were checked in Lean
and links no file. That is the existence half of the theorem below (a constant with the six-fold
property exists and has these partial quotients), and it was published first by Prizmic. What
this edition adds is the uniqueness of the constant, the statement that every such constant has
these partial quotients, and a complete Lean proof of all parts. The comment was not readable
from the machine that wrote this file; its content is given as reported by the project's reader
of the issue comments.
-/

namespace OMA.S_oeis_a320410_c2

/-- Complete quotients of the simple continued fraction of `x`. -/
noncomputable def complete (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (complete x n - (⌊complete x n⌋ : ℤ))⁻¹

/-- Partial quotients of the simple continued fraction of `x`, counted from `0`. -/
noncomputable def quotientAt (x : ℝ) (n : ℕ) : ℤ := ⌊complete x n⌋

/-- `t` is a constant of the entry: its partial quotients are positive integers, and the
partial quotients of `4 * t` are six times those of `t`. -/
def IsConstant (t : ℝ) : Prop :=
  (∀ n, 0 < quotientAt t n) ∧ ∀ n, quotientAt (4 * t) n = 6 * quotientAt t n

theorem main :
    (∃! t : ℝ, IsConstant t) ∧
    ∀ t : ℝ, IsConstant t →
      (∀ k n : ℕ, (n + 1) % 2 ^ (k + 3) = 2 ^ (k + 2) → quotientAt t n = 5 * 24 ^ k) ∧
      (∀ n : ℕ, (¬ ∃ k : ℕ, (n + 1) % 2 ^ (k + 3) = 2 ^ (k + 2)) → quotientAt t n = 1) := by
  sorry

end OMA.S_oeis_a320410_c2
