import OMAStatements.S_oeis_a118955

-- Reduction oeis-a118955.R1 of A118955: Numbers of the form 2^k + prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a118955_R1
open OMA.S_oeis_a118955

/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℝ), d ≤ 1 ∧ Filter.Tendsto (fun N : ℕ => (count N : ℝ) / N) Filter.atTop (nhds d)

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℝ), ¬ d ≤ 1 ∧ Filter.Tendsto (fun N : ℕ => (count N : ℝ) / N) Filter.atTop (nhds d)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a118955.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_oeis_a118955_R1
