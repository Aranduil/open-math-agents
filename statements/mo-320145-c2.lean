-- corrects: mo-320145
import Mathlib

/-!
# Bounds on the least d such that a degree-n integer polynomial takes n + 1 integer values in [0, d]

The MathOverflow question (https://mathoverflow.net/questions/320145) asks, for general degree
`n > 1`, for the minimum natural number `d` such that there exists an integer polynomial `P ∈ ℤ[X]`
of degree `n` taking values in `[0, d]` at `n + 1` distinct integer points.

The earlier edition `mo-320145` was flagged because it only formalized the single special case
`n = 2` (`d = 1`). This correction formalizes the general two-sided bounds established in the
MathOverflow answers for all degrees `n ≥ 1` (in particular all `n > 1`):
1. General Lagrange-interpolation lower bound (Fedor Petrov's answer): for every `n ≥ 1`, every
   `P ∈ ℤ[X]` of degree `n`, every `d : ℕ`, and every `(n + 1)`-element set `S ⊂ ℤ` on which
   `0 ≤ P(x) ≤ d`, we have `n! ≤ 2^(n - 1) * d` (i.e. `d ≥ n! / 2^(n - 1)`).
2. General explicit upper bound (Wolfgang's construction): for every `n ≥ 1`, taking
   `P(x) = (-1)^(n - ⌊n/2⌋) ∏_{j ∈ {0, ..., n} \ {⌊n/2⌋}} (x - j)` on `S = {0, ..., n}` shows
   that `d = ⌊n/2⌋! * (n - ⌊n/2⌋)!` is always achievable (matching the lower bound within a factor
   `Θ(√n)` and exact for `n = 1, 2, 3`).

Source: https://mathoverflow.net/questions/320145
-/

namespace OMA.S_mo_320145_c2

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ (d : ℕ) (P : Polynomial ℤ), P.natDegree = n →
      (∃ S : Finset ℤ, S.card = n + 1 ∧ ∀ x ∈ S, 0 ≤ P.eval x ∧ P.eval x ≤ (d : ℤ)) →
      Nat.factorial n ≤ 2 ^ (n - 1) * d) ∧
    (∃ P : Polynomial ℤ, P.natDegree = n ∧
      ∃ S : Finset ℤ, S.card = n + 1 ∧
        ∀ x ∈ S, 0 ≤ P.eval x ∧
          P.eval x ≤ ((Nat.factorial (n / 2) * Nat.factorial (n - n / 2) : ℕ) : ℤ)) := by
  sorry

end OMA.S_mo_320145_c2
