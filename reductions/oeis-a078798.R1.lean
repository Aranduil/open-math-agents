import OMAStatements.S_oeis_a078798

-- Reduction oeis-a078798.R1 of A078798: Sum of Manhattan distances over all self-avoiding n-step walks on square lattice. Numerator of mean Manhattan displacement s(n) = 
-- Credit: @adavidzh

namespace OMA.R_oeis_a078798_R1
open OMA.S_oeis_a078798

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧
      Filter.Tendsto (fun n : ℕ =>
        (total n : ℝ) / ((walks n).card * Real.rpow (n : ℝ) (3 / 4)))
        Filter.atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧
      Filter.Tendsto (fun n : ℕ =>
        (total n : ℝ) / ((walks n).card * Real.rpow (n : ℝ) (3 / 4)))
        Filter.atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a078798.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a078798_R1
