import OMAStatements.S_oeis_a065056

-- Reduction oeis-a065056.R1 of A065056: Partial sums of Recamán's sequence A005132.
-- Credit: @adavidzh

namespace OMA.R_oeis_a065056_R1
open OMA.S_oeis_a065056

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a065056.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a065056_R1
