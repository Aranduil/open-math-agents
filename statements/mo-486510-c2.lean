-- corrects: mo-486510
import Mathlib

/-!
# Sign pattern in a weighted sum of bounded-partition counts

Source: https://mathoverflow.net/questions/486510 (question body, 0 answers).
Credit: @yhay81 (correcting `mo-486510`).

For nonnegative integers `n, m` and `s : ℤ`, let `η(s, n, m)` be the number of partitions of `s`
into at most `n` parts, each of size at most `m`. The question asks whether, for integers
`0 < uc < s` and `0 < nL, nR ≤ s - uc`, the weighted convolution
`D = ∑_{i + j = s - uc} (i - j) * η(i, nL, uc) * η(j, nR, uc)`
satisfies `sgn(D) = sgn(nL - nR)`.

What changed relative to `mo-486510`:
- Added the nonempty-support hypothesis `s - uc ≤ uc * (nL + nR)`. Whenever `s - uc > uc * (nL + nR)`,
  every term `η(i, nL, uc) * η(j, nR, uc)` with `i + j = s - uc` vanishes identically because
  `η(i, nL, uc) = 0` for `i > nL * uc` and `η(j, nR, uc) = 0` for `j > nR * uc`, so `D = 0`
  even when `nL ≠ nR`.

Conventions:
- `eta` and `weightedSum` are kept verbatim from `mo-486510`.
- `Int.sign` returns `-1`, `0`, or `1` according to the sign of an integer.

Not covered: nothing; the sign identity is stated for all `s, uc, nL, nR` in the nonempty-support
domain.
-/

namespace OMA.S_mo_486510_c2

open scoped BigOperators

def eta : ℕ → ℕ → ℤ → ℕ
  | 0, _, s => if s = 0 then 1 else 0
  | _, 0, s => if s = 0 then 1 else 0
  | n + 1, m + 1, s =>
    let capacity : ℤ := ((n + 1) * (m + 1) : ℕ)
    if s < 0 ∨ capacity < s then 0
    else if s = capacity then 1
    else eta (n + 1) m s + eta n (m + 1) (s - ((m + 1 : ℕ) : ℤ))
termination_by n m _ => n + m
decreasing_by all_goals omega

def weightedSum (s uc nL nR : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (s - uc + 1),
    let j := s - uc - i
    ((i : ℤ) - j) * (eta nL uc i : ℤ) * eta nR uc j

theorem main :
    ∀ s uc nL nR : ℕ, 0 < uc → uc < s →
      0 < nL → nL ≤ s - uc → 0 < nR → nR ≤ s - uc →
      s - uc ≤ uc * (nL + nR) →
      (weightedSum s uc nL nR).sign = ((nL : ℤ) - nR).sign := by
  sorry

end OMA.S_mo_486510_c2
