-- corrects: oeis-a005574
import Mathlib

/-!
Source: https://oeis.org/A005574
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Formalization: AI-generated

Count inputs k ≤ n, so the intended Hardy–Littlewood scale is n / log n.
The printed square-root scale instead fits a cutoff on the prime values.
The positive constant is left unspecified.
-/

namespace OMA.S_oeis_a005574_c2

/-- The number of `1 ≤ k ≤ n` with `k² + 1` prime. -/
def count (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1).Prime)).card

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (count n : ℝ))
        (fun n : ℕ => c * (n : ℝ) / Real.log n) := by
  sorry

end OMA.S_oeis_a005574_c2
