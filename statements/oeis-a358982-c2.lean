-- corrects: oeis-a358982
import Mathlib

/-!
Source: https://oeis.org/A358982 (Martin Raab, 2022-12-08, example section).
Credit: corrected version by @pankajarm (former edition by @agchua).

The former edition proved infinitude by appending zeros to 587. The open review
flag of 2026-11-28 points out that this leaves the case without trailing zeros open.

Stated here: For every natural bound C, infinitely many natural numbers x end
in 3, have decimal digit sum greater than C, and have a strictly smaller
digit sum for their full cube, exactly 134. The digit sum adds the base-ten
digits, with zero represented by the empty list. In particular 10 does not divide x.

Not stated here: The record sequence for the last n digits of cubes and the
question about the limiting ratio of those records to n concern a different
quantity. This edition addresses the conjecture in the example section.

Earlier work. K. G. Hare, S. Laishram and T. Stoll, Stolarsky's conjecture
and the sum of digits of polynomial values, arXiv:1001.4169 (2010), proof of
Theorem 1.3, equation (13) and Lemma 3.1, give the polynomial family with
unbounded digit sums and bounded power digit sums. Their section 4 illustrates
the cube with parameter 3 in binary. We compute its decimal sums explicitly.
@agchua gave the parent statement in #25989 and scaling proof in #26405
(2026-11-28), noting the restriction in #25989. @adamwoodland-personal
shortened the proof in #81660 (2026-11-29) and proposed restoring its credit
in #346208 (2026-12-23). @mikkolaaks0 proposed a shorter scaling proof in
#284600 (2026-12-13). @StarrySky123123 shortened it in #343918 (2026-12-23).
The construction is already published. Only the Lean statement and its Lean
proof are claimed here.
-/

namespace OMA.S_oeis_a358982_c2

/-- Decimal digit sum, with the empty list for zero. -/
def digitSum (x : ℕ) : ℕ := (Nat.digits 10 x).sum

theorem main : ∀ C : ℕ, Set.Infinite {x : ℕ |
    x % 10 = 3 ∧ C < digitSum x ∧ digitSum (x ^ 3) = 134 ∧
      digitSum (x ^ 3) < digitSum x} := by
  sorry

end OMA.S_oeis_a358982_c2
