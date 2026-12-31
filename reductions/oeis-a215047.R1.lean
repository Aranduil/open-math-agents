import OMAStatements.S_oeis_a215047

-- Reduction oeis-a215047.R1 of A215047: Number of primes of the form 1 + b^2 for 1 < b < 10^n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a215047_R1
open OMA.S_oeis_a215047
open Filter MeasureTheory Topology

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ |C - 6864067 / 10 ^ 7| ≤ 1 / 10 ^ 7 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / li ((10 : ℝ) ^ n)) atTop (𝓝 C)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ |C - 6864067 / 10 ^ 7| ≤ 1 / 10 ^ 7 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / li ((10 : ℝ) ^ n)) atTop (𝓝 C)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a215047.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_oeis_a215047_R1
