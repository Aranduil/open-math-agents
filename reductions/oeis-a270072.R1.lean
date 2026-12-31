import OMAStatements.S_oeis_a270072

/-!
# A270072: a factored range and an open tail

The claim is a primitive-prime-divisor (Zsygmondy-type) statement: every
generation `a(n)` has a prime factor that divides no earlier term.  The file
splits it at `n = 39`:

* `H1`: `n ≤ 39`.  A finite statement, settled by the factorizations below.
* `H2`: `n > 39`.  The open tail.

**Search.**  The generations were computed exactly and factored (trial division,
then Pollard rho with Miller–Rabin).  Every `a(n)` with `n ≤ 39` has a prime
factor absent from all earlier terms.  The terms grow steadily: `a(n)` has
`2n + 4` bits, so `a(39)` has 82.  Some of the primitive primes found:

| `n` | new prime factors |
|---|---|
| 0 | 3, 5 |
| 2 | 7 |
| 3 | 17 |
| 21 | 12282890648267 |
| 29 | 114996115614217757 |
| 39 | 2164813559, 16745518996133 |

At several steps the new factor is the whole cofactor after removing small
primes, so a proof cannot proceed by exhibiting a formula for one factor.

**Why the tail is hard.**  `a(n)` has about `2n` bits, so a counterexample
would need `a(n)` to be built entirely from the primes of `a(0), …, a(n-1)`,
a fixed finite set once `n` is fixed.  That is heuristically very unlikely, but
Zsygmondy-type theorems are known only for sequences with multiplicative
structure (`aⁿ - bⁿ`, Lucas sequences, elliptic divisibility sequences).  Here
the recursion is a cellular automaton — a row is alive next step exactly when
one of the three rows around it is alive — which gives the terms no such
structure, so no existing theorem applies.
-/

namespace OMA.R_oeis_a270072_R1

open OMA.S_oeis_a270072

/-- The factored range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 39 → ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ m < n, ¬ p ∣ a m

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 39 < n → ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ m < n, ¬ p ∣ a m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270072.main := by
  intro h1 h2 n
  rcases le_or_gt n 39 with hle | hgt
  · exact h1 n hle
  · exact h2 n hgt

end OMA.R_oeis_a270072_R1
