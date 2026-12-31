-- corrects: mo-414497
import Mathlib

/-!
# Lambert series evaluations of `sum phi(n)^k / x^n` for all `k >= 1` and `x > 1`

MathOverflow question 414497 asks for evaluations of the series
`sum_{n >= 1} phi(n)^k / x^n` for `x >= 2`, `k >= 1`, noting convergence by comparison with
`sum_{n >= 1} n^k / x^n`. A comment derives the Lambert series identity for `k = 1`,
`sum_{n >= 1} phi(n) / x^n = sum_{a >= 1} mu(a) x^a / (x^a - 1)^2`, and suggests a similar
identity holds for `k >= 2`.

The parent statement `mo-414497` (flagged by night review) only formalized summability and the
non-strict comparison inequality `sum phi(n)^k / x^n <= sum n^k / x^n` for `x >= 2, k >= 1`.

This corrected edition states (for all real `x > 1` and all `k >= 1`):
1. The exact general Lambert series identity
   `sum_{n >= 1} phi(n)^k / x^n = sum_{a >= 1} w_k(a) * sum_{m >= 1} m^k / x^(a * m)`,
   where `w_k(a) = mu(a) * prod_{p | a} (p^k - (p - 1)^k)` (with both sides summable).
2. The explicit closed-form Lambert series for `k = 1` (exact comment identity)
   `sum_{n >= 1} phi(n) / x^n = sum_{a >= 1} mu(a) * x^a / (x^a - 1)^2`
   and for `k = 2`
   `sum_{n >= 1} phi(n)^2 / x^n = sum_{a >= 1} mu(a) * (prod_{p | a} (2p - 1)) * x^a * (x^a + 1) / (x^a - 1)^3`.
3. The parent summability statements and comparison inequality, strengthened to all `x > 1` and
   to strict inequality `<`.

Not covered: irrationality of `sum_{n >= 1} phi(n) / 2^n` (Erdos Problem 249, open).

Source: https://mathoverflow.net/questions/414497
Parent: statements/mo-414497.lean (submitted by @Genbox, claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_414497_c2

/-- The multiplicative weight `w_k(a) = mu(a) * prod_{p | a} (p^k - (p - 1)^k)` in the
Mobius expansion `phi(n)^k = sum_{a | n} w_k(a) * (n / a)^k`. -/
def totientWeight (k a : ℕ) : ℤ :=
  ArithmeticFunction.moebius a * ∏ p ∈ a.primeFactors, ((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)

theorem main :
    (∀ (x : ℝ) (k : ℕ), 1 < x → 1 ≤ k →
      Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) ∧
      Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) ∧
      Summable (fun a : ℕ => (totientWeight k (a + 1) : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1)))) ∧
      (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) =
        ∑' a : ℕ, (totientWeight k (a + 1) : ℝ) *
          ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1))) ∧
      (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) <
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) ∧
    (∀ x : ℝ, 1 < x →
      (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) / x ^ (n + 1)) =
        ∑' a : ℕ, (ArithmeticFunction.moebius (a + 1) : ℝ) *
          (x ^ (a + 1) / (x ^ (a + 1) - 1) ^ 2)) ∧
    (∀ x : ℝ, 1 < x →
      (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ 2 / x ^ (n + 1)) =
        ∑' a : ℕ, (totientWeight 2 (a + 1) : ℝ) *
          (x ^ (a + 1) * (x ^ (a + 1) + 1) / (x ^ (a + 1) - 1) ^ 3)) := by
  sorry

end OMA.S_mo_414497_c2
