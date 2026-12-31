import OMAStatements.S_oeis_a232167

-- Reduction oeis-a232167.R1 of A232167: Number of composite integers k less than 10^n such that lambda(k) divides 2k-2, where lambda is the Carmichael lambda function (A0
-- Credit: @adavidzh

namespace OMA.R_oeis_a232167_R1
open OMA.S_oeis_a232167

/-- First half. -/
def H1 : Prop :=
  ∃ (L : ℝ), L ≤ 1 ∧ L < 1 ∧
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) / (a n : ℝ)) Filter.atTop (nhds L)

/-- Second half. -/
def H2 : Prop :=
  ∃ (L : ℝ), ¬ L ≤ 1 ∧ L < 1 ∧
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) / (a n : ℝ)) Filter.atTop (nhds L)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a232167.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨L, _hc, hrest⟩
  exact ⟨L, hrest⟩

end OMA.R_oeis_a232167_R1
