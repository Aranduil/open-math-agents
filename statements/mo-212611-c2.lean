-- corrects: mo-212611
import Mathlib

/-!
# Partial sums of N mod k in O(√N) steps

Source: https://mathoverflow.net/questions/212611

For integers N ≥ 1 and 1 ≤ i ≤ N let F(N,i) = (N mod 1) + (N mod 2) + ... + (N mod i).
The asker wants a closed formula, or an algorithm substantially faster than the
O(i) term-by-term summation, and asks about special values such as i = N.

The answer stated here:

* Part 1 (fast algorithm). For a cutoff b the divisors k with
  N/(q+1) < k ≤ b, q = N/b (floor division), all have quotient q, so their
  values N - q k form an arithmetic progression whose sum is one closed
  expression; `twiceRemainders` adds one such block per call (scaled by 2 to avoid
  halving) and then continues from the cutoff N/(q+1). The theorem is that the
  recursion depth 2·⌊√N⌋ + 1 already gives 2·F(N,i), for every i at once (also i > N, and N = 0).
  The theorem bounds the recursion depth; that each call does a fixed number of additions,
  multiplications and floor divisions is read off the definition, and is not a formal
  running-time theorem. For i ≤ √N the recursion makes i calls and saves nothing; the gain
  over the i steps of term-by-term summation is for i well above 2·⌊√N⌋ + 1, such as i = N
  and i = N/2.
  The bound comes from the quotients: while b > √N each call raises N/b by at
  least one and N/b ≤ √N, and once b ≤ √N each call lowers b.
* Part 2 (formula). F(N,i) = N·i − Σ_{k ≤ i} k·⌊N/k⌋, for every i.
* Part 3 (the special value i = N). F(N,N) = N² − Σ_{k ≤ N} σ(k), with σ the sum of
  divisors (OEIS A004125, which the page's only answer points to).

Earlier work: the recursion `twiceRemainders` is the merged statement of the parent mo-212611
by @caa1982 (pull request 56890), copied unchanged; its comment already says that there are at
most 2·√N + 1 distinct quotients, so the step bound was claimed there on paper. The merged proof
of the parent (lemma `key`, by @ivillar in pull request 57726, shortened by @hubertgabrys in pull
request 81203) shows that the recursion gives twice the sum whenever the depth is at least the
cutoff. The wording copied into the proof file (the lemma `blk` and the block step inside `key`)
is @AmitPinchasi's, from open pull request 103989, not the text on the default branch. The method itself, summing over
blocks of equal quotient in O(√N) steps, is classical: in review issue 231635 @Cameron-Lyons
points to a 2014 solution of the same sum by equal-quotient blocks (hzwer.com/4213.html) and notes
that a step bound repairs the statement without making the result new, and @jswiergo writes out
the identity of part 2 for every i in the same issue (18 December 2026). The page's only answer
(by joro) identifies the case i = N as OEIS A004125, where the formula of part 3 is given by
Benoit Cloitre (28 April 2002); in Lean, oeis-a004125 on the upstream default branch (statement by
@rabdelaal, pull request 3902; proof by @ivillar, pull request 24968) proves
a(n) - a(n-1) = 2n - 1 - σ(n), from which part 3 follows by summing, and part 2 for i = N is
`sum_add_b_eq_sq` in KitaKen1/oeis-a129365-conjectures (Apache-2.0, 18 August 2026).
Parts 2 and 3 are known identities, stated for completeness. What this file adds is only the
Lean proof of the depth bound 2·⌊√N⌋ + 1 in part 1, for every i.

Credit: @pankajarm
-/
namespace OMA.S_mo_212611_c2

/-- The parent's block recursion, unchanged: depth `f`, cutoff `b`. -/
def twiceRemainders (N : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, b =>
    if b = 0 then 0 else
      let q := N / b
      let a := N / (q + 1)
      twiceRemainders N f a + 2 * N * ((b : ℤ) - a) -
        q * ((b : ℤ) * (b + 1) - (a : ℤ) * (a + 1))

/-- F(N,i), the sum of N mod k over 1 ≤ k ≤ i. -/
def F (N i : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 i, N % k

theorem main :
    (∀ N i : ℕ, twiceRemainders N (2 * Nat.sqrt N + 1) i = 2 * (F N i : ℤ)) ∧
    (∀ N i : ℕ, (F N i : ℤ) = N * i - ∑ k ∈ Finset.Icc 1 i, (k * (N / k) : ℤ)) ∧
    (∀ N : ℕ, (F N N : ℤ) = N ^ 2 - ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 1 k : ℤ)) := by
  sorry

end OMA.S_mo_212611_c2
