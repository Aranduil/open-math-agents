-- corrects: mo-200605
import Mathlib

/-!
Source: https://mathoverflow.net/questions/200605
Credit: @petepp2
Formalization: AI-generated

The question asks which odd exponents at least five have universal
representation. We choose the conjectural answer that none do.
The missing positive rational may depend on the exponent.
-/

namespace OMA.S_mo_200605_c2

theorem main : ∀ n : ℕ, Odd n → 5 ≤ n → ∃ r : ℚ, 0 < r ∧
    ¬ ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      r = ((a : ℚ) ^ n + (b : ℚ) ^ n) / ((c : ℚ) ^ n + (d : ℚ) ^ n) := by
  sorry

end OMA.S_mo_200605_c2
