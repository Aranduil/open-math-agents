-- corrects: mo-71234
import Mathlib

/-!
# Generating-function simplifications of two combinatorial binomial/Stirling sums

Source: https://mathoverflow.net/questions/71234
Credit: @SultanovIlnur

The question asks for simplifications or known generating functions for two parameterized sums,
for integers `n, m, l` and real `0 < α < 1`:
1. `m! * ∑_{k=0}^n C(n, k) * C(α k, m) * x^k`, and
2. `∑_{k=1}^n k! * C(α l, k) * S(n, k) * x^k`, where `S(n, k)` are the Stirling numbers of the
   second kind.

The former edition (`mo-71234`) formalized only the fixed special case `n = 3, m = 2` of the first
sum and omitted both general parameters `(n, m)` and the second sum completely.

Conventions: Since `m! * C(r, m) = r (r - 1) ⋯ (r - m + 1) = ∏_{j < m} (r - j)` is the falling
factorial `(r)_m`, we express both sums using this falling factorial and Mathlib's
`Nat.stirlingSecond`. Both sums admit exact exponential/ordinary generating-function derivative
forms for all `n, m, l, α, x`:
1. `∑_{k=0}^n C(n, k) * (α k)_m * x^k = (d^m / dz^m)|_{z=0} (1 + x (1 + z)^α)^n`,
2. for `n ≥ 1`, `∑_{k=1}^n (α l)_k * S(n, k) * x^k = (d^n / dt^n)|_{t=0} (1 + x (exp t - 1))^(α l)`.
-/

namespace OMA.S_mo_71234_c2

open scoped BigOperators

/-- The real falling factorial `∏_{j < m} (r - j) = m! * C(r, m)`. -/
def fallingFact (r : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (r - (j : ℝ))

theorem main :
    (∀ (n m : ℕ) (α x : ℝ), 0 < α → α < 1 →
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * fallingFact (α * (k : ℝ)) m * x ^ k =
        iteratedDeriv m (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) 0) ∧
    (∀ (n : ℕ) (l : ℤ) (α x : ℝ), 1 ≤ n → 0 < α → α < 1 →
      ∑ k ∈ Finset.Icc 1 n, fallingFact (α * (l : ℝ)) k * (Nat.stirlingSecond n k : ℝ) * x ^ k =
        iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ (α * (l : ℝ))) 0) := by
  sorry

end OMA.S_mo_71234_c2
