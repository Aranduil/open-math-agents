-- corrects: oeis-a234359
import Mathlib

/-!
# A234359: 5^phi(k) + 5^(phi(n-k)/2) - 1 is prime for some k

Source: https://oeis.org/A234359
Credit: @jarrettbranch (original statement)

`a(n) = |{2 < k < n-2 : 5^{phi(k)} + 5^{phi(n-k)/2} - 1 is prime}|`. The question of the page is the
case of base 5: `a(n) > 0` for every `n > 5`. The original statement also asked for the general
conjecture on every base `a > 1` and for the values of `N(a)` for `a = 2, ..., 8`; they are not part
of the question and are left out here.

`phi(n-k)/2` is natural division: `phi(m)` is even for `m > 2`, and `n - k > 2` here.
-/

namespace OMA.S_oeis_a234359_c2

theorem main : ∀ n : ℕ, 5 < n →
    ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧
      (5 ^ Nat.totient k + 5 ^ (Nat.totient (n - k) / 2) - 1).Prime := by
  sorry

end OMA.S_oeis_a234359_c2
