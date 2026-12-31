-- corrects: mo-479120
import Mathlib.Data.Nat.GCD.Basic

/-!
# Eventual bounds on the generalized Rowland sequence (corrected edition)

Source: https://mathoverflow.net/questions/479120
Crosspost: https://math.stackexchange.com/questions/4973119
Credit: @yhay81

Correction of `mo-479120`: the original statement asserted `3(n + 1)/2 ≤ a_n ≤ 3n` for every
`n > h` (`0 < t`), and was refuted by the transient initial-value loophole `h = 1, a_1 = 10`,
where `a_2 = 12 > 3 * 2`. This corrected edition replaces the pointwise quantifier with the
eventual form `∃ T, ∀ t ≥ T, 3 * (h + t + 1) ≤ 2 * a h x t ∧ a h x t ≤ 3 * (h + t)`.

The eventual claim is still false (prove `OMA.disproof`): for `h = 1` and `x = 2` (so
`0 < h` and `h < x`), we have `a 1 2 1 = 2 + gcd(2, 2) = 4`, and by induction
`a 1 2 t = t + 3 = (h + t) + 2` for every `t ≥ 1` (since `gcd(t + 3, t + 2) = 1`). Thus
`2 * a 1 2 t = 2 * t + 6 < 3 * t + 6 = 3 * (h + t + 1)` for all `t ≥ 1`, violating the lower
bound for every sufficiently large index (in fact `a_n / n → 1 < 3/2`).

Conventions:
* `a h x t` is the term at source index `n = h + t` for the recurrence
  `a_n = a_{n-1} + gcd(a_{n-1}, n)` starting from `a_h = x`.
* `main` states the eventual bounds `3(n + 1)/2 ≤ a_n ≤ 3n` (cleared of denominators as
  `3 * (h + t + 1) ≤ 2 * a h x t ∧ a h x t ≤ 3 * (h + t)`) for every `h > 0` and `x > h`.
-/

namespace OMA.S_mo_479120_c2

def a (h x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 =>
    let previous := a h x t
    previous + Nat.gcd previous (h + t + 1)

theorem main :
    ∀ h x : ℕ, 0 < h → h < x → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      3 * (h + t + 1) ≤ 2 * a h x t ∧ a h x t ≤ 3 * (h + t) := by
  sorry

end OMA.S_mo_479120_c2
