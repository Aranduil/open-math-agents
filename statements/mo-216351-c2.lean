-- corrects: mo-216351
import Mathlib

/-!
# GCD of middle binomial coefficients and effective integer realizations (corrected edition)

Source: https://mathoverflow.net/questions/216351
Credit: @yhay81

Correction of `mo-216351` (originally submitted by @Genbox): the original statement checked only
`gcd (binom m k | 1 <= k < m) = exp(Lambda(m))` for the finite range `2 <= m <= 40` and omitted
the question's request for effective integer-combination realizations of these gcds.

This corrected edition formalizes:
1. The full identity `gcd {m.choose k | 1 <= k < m} = exp(Lambda(m))` for all `m >= 2`.
2. The explicit integer-combination realization given in the score-2 answer on MathOverflow:
   - For every prime power `m = p ^ k` (`p` prime, `k >= 1`), there exist integers `a, b` with
     `a * (p ^ k).choose (p ^ (k - 1)) ≡ p [ZMOD p ^ k]` and
     `a * (p ^ k).choose (p ^ (k - 1)) + b * (p ^ k).choose 1 = p`.
   - For every composite `m >= 2` that is not a prime power, writing
     `S = {p ^ m.factorization p | p ∈ m.primeFactors}`, for distinct `p, q ∈ m.primeFactors` we
     have `q ^ m.factorization q ∣ m.choose (p ^ m.factorization p)`, and there exist
     `lam : ℕ → ℤ` and `lam1 : ℤ` with
     `lam d * m.choose d ≡ 1 [ZMOD d]` for every `d ∈ S` and
     `(∑ d ∈ S, lam d * m.choose d) + lam1 * m.choose 1 = 1`.
-/

namespace OMA.S_mo_216351_c2

theorem main :
    (∀ m : ℕ, 2 ≤ m →
      (((Finset.Ico 1 m).gcd (fun k => m.choose k) : ℕ) : ℝ)
        = Real.exp (ArithmeticFunction.vonMangoldt m)) ∧
    (∀ p k : ℕ, Nat.Prime p → 1 ≤ k →
      ∃ a b : ℤ,
        a * ((p ^ k).choose (p ^ (k - 1)) : ℤ) ≡ (p : ℤ) [ZMOD (p ^ k : ℤ)] ∧
        a * ((p ^ k).choose (p ^ (k - 1)) : ℤ) + b * ((p ^ k).choose 1 : ℤ) = (p : ℤ)) ∧
    (∀ m : ℕ, 2 ≤ m → ¬ IsPrimePow m →
      let S := m.primeFactors.image (fun p => p ^ m.factorization p)
      (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q →
        q ^ m.factorization q ∣ m.choose (p ^ m.factorization p)) ∧
      ∃ (lam : ℕ → ℤ) (lam1 : ℤ),
        (∀ d ∈ S, lam d * (m.choose d : ℤ) ≡ 1 [ZMOD (d : ℤ)]) ∧
        (∑ d ∈ S, lam d * (m.choose d : ℤ)) + lam1 * (m.choose 1 : ℤ) = 1) := by sorry

end OMA.S_mo_216351_c2
