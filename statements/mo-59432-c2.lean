-- corrects: mo-59432
import Mathlib

/-!
# Asymptotic growth exponent of sumsets of p-th powers

MathOverflow question 59432 recalls the elementary sumset bounds
`2 |A| - 1 <= |A + A| <= |A| (|A| + 1) / 2` for a finite nonempty set `A` of integers,
defines `A_p(n) = {1^p, 2^p, ..., n^p}` and the asymptotic growth exponent
`ge_p = lim_{n -> infinity} log |A_p(n) + A_p(n)| / log n`, and asks for the value of
`ge_p` for `p = 2` and in general.

The parent statement `mo-59432` (flagged on 2026-11-30 during evening patrol) only
formalized the elementary opening bounds `2 |A| - 1 <= |A + A| <= |A| (|A| + 1) / 2`,
omitting the growth exponent asked about in the question.

This corrected edition states:
1. The exact parent bounds for every nonempty `A : Finset Int`.
2. For `p = 0`: `|A_0(n) + A_0(n)| = 1` for all `n >= 1`, and `ge_0 = 0`.
3. For `p = 1`: `|A_1(n) + A_1(n)| = 2n - 1` for all `n >= 1`, and `ge_1 = 1`.
4. For every integer `p >= 2`:
   - quantitative lower bound: for every `eps > 0`, there exists `C > 0` such that
     `C * n^(2 - eps) <= |A_p(n) + A_p(n)|` for all `n >= 1` (via Cauchy-Schwarz and
     the additive energy bound `E(A_p(n)) = O_{p, eps}(n^(2 + eps))`, using difference
     of squares for even `p` and `c + d | c^p + d^p` with strict convexity for odd `p`);
   - exact limit: `log |A_p(n) + A_p(n)| / log n -> 2` as `n -> infinity`.

Not covered: non-integer real exponents `p` (a comment asks whether `p` is an integer),
and removing the `n^{-o(1)}` factor to get `Omega_p(n^2)`.

Source: https://mathoverflow.net/questions/59432
Parent: statements/mo-59432.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

open Pointwise Filter Topology

namespace OMA.S_mo_59432_c2

/-- The set `A_p(n) = {1^p, 2^p, ..., n^p}` viewed as a finite set of integers. -/
def powSet (p n : ℕ) : Finset ℤ :=
  (Finset.Icc 1 n).image fun k : ℕ => ((k ^ p : ℕ) : ℤ)

theorem main :
    (∀ A : Finset ℤ, A.Nonempty →
      2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → (powSet 0 n + powSet 0 n).card = 1) ∧
    Tendsto (fun n : ℕ => Real.log ((powSet 0 n + powSet 0 n).card : ℝ) / Real.log (n : ℝ))
      atTop (nhds 0) ∧
    (∀ n : ℕ, 1 ≤ n → (powSet 1 n + powSet 1 n).card = 2 * n - 1) ∧
    Tendsto (fun n : ℕ => Real.log ((powSet 1 n + powSet 1 n).card : ℝ) / Real.log (n : ℝ))
      atTop (nhds 1) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ (2 - ε) ≤ ((powSet p n + powSet p n).card : ℝ)) ∧
      Tendsto (fun n : ℕ => Real.log ((powSet p n + powSet p n).card : ℝ) / Real.log (n : ℝ))
        atTop (nhds 2)) := by
  sorry

end OMA.S_mo_59432_c2
