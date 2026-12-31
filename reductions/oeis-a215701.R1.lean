import OMAStatements.S_oeis_a215701

-- Reduction oeis-a215701.R1 of A215701: Number of primes of the form 1 + b^2048 for 1 < b < 10^n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a215701_R1
open OMA.S_oeis_a215701

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ Filter.Tendsto scaledPartialProduct Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun n : ℕ =>
        (primeCount n : ℝ) / (c * logarithmicIntegral ((10 : ℝ) ^ n)))
        Filter.atTop (nhds 1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ Filter.Tendsto scaledPartialProduct Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun n : ℕ =>
        (primeCount n : ℝ) / (c * logarithmicIntegral ((10 : ℝ) ^ n)))
        Filter.atTop (nhds 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a215701.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a215701_R1
