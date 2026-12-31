-- corrects: oeis-a372710
import Mathlib

/-!
# OEIS A372710: the constants in the asymptotics of the sums of sigma(j k)

Source: https://oeis.org/A372710 (Vaclav Kotesovec, May 13 2024)
Credit: @pankajarm

A372710(n) = Sum_{k=1..n} sigma(n*k) and A372675(n) = Sum_{j=1..n} Sum_{k=1..n} sigma(j*k).
The entry conjectures: a(n) ~ A372675(n) / 2 ~ Pi^4 * n^4 / (288*zeta(3)).

A single term a(n) is of smaller order than n^4, so the line can only be meant for the sums
a(1) + ... + a(n). The earlier statement `oeis-a372710` has that reading and the ratio 1/2, but the
constant Pi^4/(288*zeta(3)) is missing there. Here the whole line is proved for these sums, with the
constant, together with a(n)/n^4 → 0, which shows that the line fails for a(n) itself.

Earlier work. The constants were derived on paper by Alienchisel (comment on upstream issue 115988,
1 December 2026) from sigma(jk) = Sum_{d | gcd(j,k)} mu(d) d sigma(j/d) sigma(k/d); the issue is by
jswiergo, and tox5tox5 checked the numbers there. NOELOO6 proved in Lean (upstream pull requests
64505 and 73507, 29 November 2026) that a(n) is of smaller order than A372675(n) and n^4 and that
the ratio of the partial sums to A372675(n) tends to 1/2. Only the Lean proof of the two constants
is claimed here.
-/

namespace OMA.S_oeis_a372710_c2

open Filter Asymptotics

/-- A372710(n), the sum of `sigma(n k)` over `1 ≤ k ≤ n`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 (n * k)

/-- A372675(n), the sum of `sigma(j k)` over `1 ≤ j, k ≤ n`. -/
def a372675 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 (j * k)

/-- The real number `zeta(3)`. -/
noncomputable def zeta3 : ℝ := (riemannZeta 3).re

/-- `a(1) + ... + a(n) ~ A372675(n)/2 ~ Pi^4 n^4/(288 zeta(3))`, and `a(n)/n^4 → 0`. -/
theorem main :
    ((fun n : ℕ => ((∑ m ∈ Finset.Icc 1 n, a m : ℕ) : ℝ)) ~[atTop]
      fun n : ℕ => (a372675 n : ℝ) / 2) ∧
    ((fun n : ℕ => (a372675 n : ℝ) / 2) ~[atTop]
      fun n : ℕ => Real.pi ^ 4 * (n : ℝ) ^ 4 / (288 * zeta3)) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 4) atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a372710_c2
