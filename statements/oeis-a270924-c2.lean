-- corrects: oeis-a270924
import Mathlib

/-!
# A270924: Bala's supercongruence modulo p^(2k), for every prime p ≥ 3

Source: https://oeis.org/A270924
Credit: @pankajarm

A270924 (Vaclav Kotesovec, 2016; offset 0; data 1, 2, 16, 128, 1056, 8952, 77200, 673948, ...): Coefficient of
x^n in Product_{k>=1} ((1 + x^k) / (1 - x^k))^(k*n). The entry says (Peter Bala, Apr 18 2023):

  The Gauss congruences a(n*p^k) == a(n*p^(k-1)) (mod p^k) hold for all primes p and all positive integers n and k.
  Conjecture: the stronger supercongruences a(n*p^k) == a(n*p^(k-1)) (mod p^(2*k)) hold for all primes p >= 3 and
  all positive integers n and k.

Earlier edition. The edition oeis-a270924 (statement and proof by @Volkopat, pull request 41285, 2026-11-28)
states the first sentence, the Gauss congruences modulo p^k, which the entry records as known, and not the
conjecture; the site flagged it for that (review issue 184919 of lefttosolve2/open-math-agents, by @crapimge).
This edition states the conjecture. The definitions `invOneSubPow`, `prodFactor`, `prodTrunc`, `prodSeries` and
`a270924` are those of the earlier edition, unchanged.

Reading. The infinite product F is the formal power series over the natural numbers whose coefficient of X^m is
that of the finite product over k ≤ m, since the factors with k > m do not change it; a(n) is the coefficient of
X^n in F^n. The congruence is between integers.

Earlier work.
* The result itself is not new on paper. The public notes of rbajaj5 (github.com/rbajaj5/a183068-supercongruence)
  have a written proof, which they call a proof candidate: EulerProductGaussianTower.md (first committed 29 Jul
  2026) treats all integral colored Euler products, and ModularProductPrimeCoefficientPacket.md (first committed
  30 Jul 2026) names this entry and derives this congruence for every odd prime. No Lean file for this entry was
  found there on 2026-12-29.
* The same conjecture for the two sibling products, with factors (1 + x^k)^(k*n) and 1/(1 - x^k)^(k*n), is proved
  in Lean in the editions oeis-a270922 (@Volkopat, pull request 34354, shortened by @eltociear, 57869) and
  oeis-a255672 (@Volkopat, pull request 27433, shortened by @hafidh561, 170564).
* What this edition adds is the statement of the conjecture for this entry and its Lean proof; none was located
  before (issues and pull requests of lefttosolve2/open-math-agents searched on 2026-12-29). The Lean proof was
  written for this edition and takes no text from those files. Like the note it splits F^(pL) into F(x^p)^L and an
  exponential.
-/

namespace OMA.S_oeis_a270924_c2

open PowerSeries BigOperators

/-- Formal power series `1 / (1 - X^k) = ∑_{j ≥ 0} X^(k*j)` in `ℕ[[X]]` for `k ≥ 1`. -/
noncomputable def invOneSubPow (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun m => if k ∣ m then 1 else 0

/-- The `k`-th factor `((1 + X^k) / (1 - X^k))^k` in `ℕ[[X]]`. -/
noncomputable def prodFactor (k : ℕ) : PowerSeries ℕ :=
  ((1 + PowerSeries.X ^ k) * invOneSubPow k) ^ k

/-- Truncated product `∏_{k=1}^N ((1 + X^k) / (1 - X^k))^k` in `ℕ[[X]]`,
which agrees with `∏_{k ≥ 1} ((1 + X^k) / (1 - X^k))^k` through degree `N`. -/
noncomputable def prodTrunc (N : ℕ) : PowerSeries ℕ :=
  ∏ k ∈ Finset.Icc 1 N, prodFactor k

/-- The infinite product `F(X) = ∏_{k ≥ 1} ((1 + X^k) / (1 - X^k))^k` in `ℕ[[X]]`. -/
noncomputable def prodSeries : PowerSeries ℕ :=
  PowerSeries.mk fun m => PowerSeries.coeff m (prodTrunc m)

/-- Sequence OEIS A270924: `a(n) = [x^n] ∏_{k ≥ 1} ((1 + x^k) / (1 - x^k))^(k * n)`. -/
noncomputable def a270924 (n : ℕ) : ℕ :=
  PowerSeries.coeff n (prodSeries ^ n)

/-- Bala's conjecture: a(n p^k) ≡ a(n p^(k-1)) (mod p^(2k)) for all primes p ≥ 3 and all n, k ≥ 1. -/
theorem main : ∀ p n k : ℕ, p.Prime → 3 ≤ p → 1 ≤ n → 1 ≤ k →
    (a270924 (n * p ^ k) : ℤ) ≡ (a270924 (n * p ^ (k - 1)) : ℤ) [ZMOD (p : ℤ) ^ (2 * k)] := by
  sorry

end OMA.S_oeis_a270924_c2
