-- corrects: mo-240253
import Mathlib

/-!
# Generating function of natural numbers divisible by at least one prime in a finite set

The MathOverflow question (https://mathoverflow.net/questions/240253) considers a finite set of
primes `p_1, ..., p_k` (specifically the first `k` primes), defines `A_k` to be the set of natural
numbers divisible by at least one `p_i`, and asks for representations of the generating function
`G_k(x) = ∑_{t ∈ A_k} x^t` more compact than the `2^k - 1`-term inclusion-exclusion formula.

The earlier edition `mo-240253` was flagged because it only formalized the single `k = 2` example
`G_2(x) = (1 - x^2)⁻¹ + (1 - x^3)⁻¹ - (1 - x^6)⁻¹` from the question body. This correction
formalizes both general results for an arbitrary finite set `S` of pairwise coprime integers `≥ 2`
(in particular, any finite set of primes):
1. Fedor Petrov's compact single-product Chinese Remainder Theorem representation from the
   MathOverflow answer: with `N = ∏_{p ∈ S} p` and
   `q(x) = ∏_{p ∈ S} ∑_{r = 1}^{p - 1} x^{r (N / p)}`,
   `G_S(x) = (1 - x)⁻¹ - (q(x) mod (x^N - 1)) * (1 - x^N)⁻¹`;
2. The general inclusion-exclusion identity over all nonempty subsets `T ⊆ S`:
   `G_S(x) = ∑_{∅ ≠ T ⊆ S} (-1)^{|T| + 1} (1 - x^{∏_{p ∈ T} p})⁻¹`.

Source: https://mathoverflow.net/questions/240253
-/

namespace OMA.S_mo_240253_c2

open scoped BigOperators

theorem main : ∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) →
    (S : Set ℕ).Pairwise Nat.Coprime →
    let N : ℕ := ∏ p ∈ S, p
    let q : Polynomial ℚ := ∏ p ∈ S, ∑ r ∈ Finset.Ico 1 p, Polynomial.X ^ (r * (N / p))
    let G : PowerSeries ℚ := PowerSeries.mk fun t : ℕ => if ∃ p ∈ S, p ∣ t then (1 : ℚ) else 0
    G = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ -
          ((q %ₘ (Polynomial.X ^ N - 1 : Polynomial ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
            (1 - PowerSeries.X ^ N : PowerSeries ℚ)⁻¹ ∧
    G = ∑ T ∈ S.powerset.erase ∅,
          ((-1 : ℚ) ^ (T.card + 1)) • (1 - PowerSeries.X ^ (∏ p ∈ T, p) : PowerSeries ℚ)⁻¹ := by
  sorry

end OMA.S_mo_240253_c2
