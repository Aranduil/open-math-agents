import OMAStatements.S_oeis_a066812_c2

-- Reduction oeis-a066812-c2.R1 of A066812: Numbers k such that phi(k+1) = phi(k-1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a066812_c2_R1
open OMA.S_oeis_a066812_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 2 < c ∧ c < 21 / 10 ∧
      Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 2 < c ∧ c < 21 / 10 ∧
      Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a066812_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a066812_c2_R1
