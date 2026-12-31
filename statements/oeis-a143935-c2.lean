-- corrects: oeis-a143935
import Mathlib

/-!
OEIS A143935, the least threshold for intervals between consecutive powers.
Source: https://oeis.org/A143935
Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a143935_c2

/-- Every real exponent at least t works for every positive integer base. -/
def WorksFrom (t : ℝ) : Prop :=
  ∀ k : ℝ, t ≤ k → ∀ n : ℕ, 1 ≤ n →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧
      (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k

/-- Both interval endpoints count, including 127 at base 15 and the threshold. -/
theorem main :
    IsLeast {t : ℝ | WorksFrom t} (Real.log 127 / Real.log 16) := by
  sorry

end OMA.S_oeis_a143935_c2
