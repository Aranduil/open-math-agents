import OMAStatements.S_oeis_a244059

-- Reduction oeis-a244059.R1 of A244059: Initial digit of the decimal expansion of n^(n^(n^n)) or n^^4 (in Don Knuth's up-arrow notation).
-- Credit: @adavidzh

namespace OMA.R_oeis_a244059_R1
open OMA.S_oeis_a244059

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 1 ≤ d → d ≤ 9 →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter fun n => leadingDigit n = d).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.logb 10 (1 + 1 / (d : ℝ))))

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 1 ≤ d → d ≤ 9 →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter fun n => leadingDigit n = d).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.logb 10 (1 + 1 / (d : ℝ))))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a244059.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_oeis_a244059_R1
