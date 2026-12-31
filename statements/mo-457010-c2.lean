-- corrects: mo-457010
import Mathlib

/-!
# Reduction and vanishing of the quadratic-exponent sum q(x) = sum_{k<p} x^{k^2}

Source: https://mathoverflow.net/questions/457010
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

Corrected edition of `mo-457010`, which checked only the explicit formula
`q(x) = 1 + 2x + 2x^4` for the single prime `p = 5` by kernel evaluation. This edition
states the general results established in the thread:

1. For every prime `p`, `q(0) = 1` (with `0^0 = 1`).
2. For every prime `p` and every nonzero `x : ZMod p`, letting `a = orderOf x`, we have
   `a ∣ p - 1` and `sum_{k=0}^{p-1} x^{k^2} = 1 + ((p - 1) / a) * sum_{k=0}^{a-1} x^{k^2}`
   (the reduction in the score-2 answer relating `q(x)` to a quadratic Gauss sum of period `a`).
3. For every `m ≡ 2 (mod 4)` and every primitive `m`-th root of unity `ζ : ℂ`,
   `sum_{k=0}^{m-1} ζ^{k^2} = 0` (the comment's vanishing theorem).
4. The parent's explicit formula for `p = 5`: `q(x) = 1 + 2x + 2x^4` for all `x : ZMod 5`.

Not formalized: whether `q(x) mod p` can be evaluated in polynomial time in `log p`, or which
sign of the square roots arises in the quadratic Gauss sum evaluation in `GF(p)` / `GF(p^2)`.
-/

namespace OMA.S_mo_457010_c2

theorem main :
    (∀ p : ℕ, p.Prime → (∑ k ∈ Finset.range p, (0 : ZMod p) ^ (k ^ 2)) = 1) ∧
    (∀ p : ℕ, p.Prime → ∀ x : ZMod p, x ≠ 0 →
      orderOf x ∣ p - 1 ∧
      (∑ k ∈ Finset.range p, x ^ (k ^ 2)) =
        1 + (((p - 1) / orderOf x : ℕ) : ZMod p) *
          (∑ k ∈ Finset.range (orderOf x), x ^ (k ^ 2))) ∧
    (∀ m : ℕ, m % 4 = 2 → ∀ ζ : ℂ, IsPrimitiveRoot ζ m →
      (∑ k ∈ Finset.range m, ζ ^ (k ^ 2)) = 0) ∧
    (∀ x : ZMod 5, (∑ k ∈ Finset.range 5, x ^ (k ^ 2)) = 1 + 2 * x + 2 * x ^ 4) := by
  sorry

end OMA.S_mo_457010_c2
