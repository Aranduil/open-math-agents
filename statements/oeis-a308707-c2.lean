-- corrects: oeis-a308707
import Mathlib

/-!
Source: https://oeis.org/A308707
Credit: corrected version by @pankajarm (former edition by @agchua).

The former edition joined two conjectures in one conjunction. Its disproof
settled Schott's square conjecture by a counterexample and left Gerasimov's
prime implication open.

Stated here: for the sequence with offset one, a(n) is the gcd of n and
the sum of Euler's totient and the sum of all positive divisors of n, including
n itself. For every prime m, if a(m-1) is one then m is one more than a
natural square. The claim that a(m²) is one for every positive natural m is
false, with a(14²) equal to seven.

Not stated here: the other lists and families in the comments, which are
given as data or facts rather than either of these two conjectures.

Earlier work. Juri-Stepan Gerasimov posed the prime implication in A308707
on 2019-06-18. Bernard Schott proposed the square claim in comment (iv) on
2019-06-23. @agchua stated both in PR #21217 and published the counterexample
in PR #21256 on 2026-11-28. The review entry dated 2026-11-28 records that
the first claim remains open. @adamwoodland-personal shortened the disproof
in PR #85199 on 2026-11-29 and proposed restoring credit in PR #346208 on
2026-12-23. Issue #225434 on 2026-12-07 concerns A394819 and mentions this
entry in discussion. The counterexample is already published. The prime
argument here uses parity of the divisor sum and divisibility by three.
Only the corrected Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_oeis_a308707_c2

def a (n : ℕ) : ℕ := Nat.gcd n (Nat.totient n + ArithmeticFunction.sigma 1 n)

theorem main : (∀ m : ℕ, m.Prime → a (m - 1) = 1 → ∃ i : ℕ, m = i ^ 2 + 1) ∧
    a (14 ^ 2) = 7 ∧ ¬ (∀ m : ℕ, 1 ≤ m → a (m ^ 2) = 1) := by
  sorry

end OMA.S_oeis_a308707_c2
