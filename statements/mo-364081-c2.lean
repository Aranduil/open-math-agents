-- corrects: mo-364081
import Mathlib

/-!
# Tamari interval numbers `T_{2^h - 1}` are odd for all `h ≥ 1` (corrected edition)

Source: https://mathoverflow.net/questions/364081
Credit: @yhay81

Correction of `mo-364081` (originally submitted by @Genbox): the original statement checked the
oddness of the Tamari interval numbers
`T_n = 2 / (n * (n + 1)) * binom(4n + 1, n - 1)` for `n = 2^h - 1` only for the finite range
`h ∈ {1, ..., 7}`. This corrected edition generalizes the exact same statement to every integer
`h ≥ 1`, keeping the exact expression from `mo-364081`.

Conventions:
* `T_n` is written as `2 * (4 * n + 1).choose (n - 1) / (n * (n + 1))` in `ℕ`; the division is
  exact for all `n ≥ 1`.
* Not stated: the question's request for a combinatorial justification of the oddness.
-/

namespace OMA.S_mo_364081_c2

theorem main : ∀ h : ℕ, 1 ≤ h → Odd
    (2 * (4 * (2 ^ h - 1) + 1).choose (2 ^ h - 1 - 1) / ((2 ^ h - 1) * (2 ^ h - 1 + 1))) := by
  sorry

end OMA.S_mo_364081_c2
