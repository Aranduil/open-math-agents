-- corrects: mo-230382
import Mathlib

/-!
# Optimization on Binomial coefficients (corrected edition)

Source: https://mathoverflow.net/questions/230382
Credit: @yhay81

Correction of `mo-230382` (originally submitted by @ivillar): the original statement allowed the
boundary value `r = N`, where the guessed maximum `C(N - 1, r)` vanishes (`C(4999, 5000) = 0`),
and was refuted there as a degenerate case. This corrected edition restricts the parameter to the
non-degenerate interior range `1 ≤ r < N`, where `C(N - 1, r) ≥ 1`.

The question asks, for integers `1 ≤ r ≤ N` and large `N` (such as `N ≥ 5000`), to study
`max_{m₀ + m₁ = N, m₀, m₁ ≥ 1} max_j C(m₀, j) * C(m₁, r - j)`, and guesses that it equals
`C(N - 1, r)`. As the comment addressed as `@Brendan` by the asker notes, the guess is false even
for `1 ≤ r < N` because `C(N - 1, r - 1)` exceeds `C(N - 1, r)` when `r > N / 2`. For example,
at `N = 5000`, `r = 4999`, choosing `m₀ = 1`, `m₁ = 4999`, `j = 1` gives
`C(1, 1) * C(4999, 4998) = 4999 > 1 = C(4999, 4999)`.

Conventions:
* `main` states the guess on the non-degenerate range `5000 ≤ N`, `1 ≤ r < N`; it is false
  (prove `OMA.disproof`).
* Not stated: the question's broader request for an upper bound on the maximum value (e.g. after
  the comment citing `@MaxAlekseyev`).
-/

namespace OMA.S_mo_230382_c2

theorem main : ∀ N r : ℕ, 5000 ≤ N → 1 ≤ r → r < N →
    IsGreatest {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧
      x = m₀.choose j * m₁.choose (r - j)} ((N - 1).choose r) := by
  sorry

end OMA.S_mo_230382_c2
