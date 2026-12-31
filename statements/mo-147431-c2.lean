-- corrects: mo-147431
import Mathlib

/-!
# A set of positive density with at most N integers of the form α β^n + r

Source: https://mathoverflow.net/questions/147431
Credit: @yhay81

For a fixed rational number `r`, the question asks whether there exist a subset `Q` of the
positive integers with positive asymptotic density and a fixed constant `N > 0` such that for
rationals `α, β`, the number `α β^n + r` lies in `Q` for at most `N` positive integers `n`.

What changed: the original edition `mo-147431` formalized and refuted the unshifted side lemma
(`α * β^n = k`) via the degenerate case `β = 1` (which lets `α = k ∈ Q` hit `Q` for every `n`),
leaving the actual `r`-shifted question unstated. The answer on MathOverflow #147431 (score 2)
explicitly notes that `β = ±1` should be excluded (and similarly `α = 0`, `β = 0`). This
corrected edition states the affirmative answer to the `r`-shifted question with `α ≠ 0` and
`β ∉ {0, 1, -1}`.

Conventions:
* Positive asymptotic density is written in its lower-density form without requiring decidability
  of `Q`: there exist `δ > 0` and `M₀` such that for every `M ≥ M₀`, there is a finite subset
  `s ⊆ Q ∩ {1, …, M}` with `δ M ≤ s.card`. (In fact the set `Q` of positive integers `k` with
  `t k - s` positive and squarefree, where `r = s / t` in lowest terms with `t > 0`, has positive
  natural density, and `N = 2` suffices.)
* Every element of `Q` is required to be a positive integer (`∀ k ∈ Q, 0 < k`).

Not covered: the cases `α = 0` or `β ∈ {0, 1, -1}`, where `α β^n + r` takes at most two values.
-/

namespace OMA.S_mo_147431_c2

/-- For every fixed `r : ℚ`, there exist a set `Q` of positive integers with positive lower
asymptotic density and a positive bound `N` such that for all `α ≠ 0` and `β ∉ {0, 1, -1}`,
at most `N` positive integers `n` satisfy `α * β ^ n + r ∈ Q`. -/
theorem main :
    ∀ r : ℚ, ∃ Q : Set ℕ, (∀ k ∈ Q, 0 < k) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        ∃ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k ∧ k ≤ M ∧ k ∈ Q) ∧
          δ * (M : ℝ) ≤ (s.card : ℝ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ α β : ℚ, α ≠ 0 → β ≠ 0 → β ≠ 1 → β ≠ -1 →
        ∀ ns : Finset ℕ, (∀ n ∈ ns, 0 < n ∧ ∃ k ∈ Q, α * β ^ n + r = (k : ℚ)) →
          ns.card ≤ N := by
  sorry

end OMA.S_mo_147431_c2
