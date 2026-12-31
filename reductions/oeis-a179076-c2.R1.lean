import OMAStatements.S_oeis_a179076_c2

-- Reduction oeis-a179076-c2.R1 of A179076: Number of primes of the form k^2 + 1 less than n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a179076_c2_R1
open OMA.S_oeis_a179076_c2
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ Tendsto partialConst atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (Real.sqrt n / Real.log n)) atTop (𝓝 c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ Tendsto partialConst atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (Real.sqrt n / Real.log n)) atTop (𝓝 c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a179076_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a179076_c2_R1
