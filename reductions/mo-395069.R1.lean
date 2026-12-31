import OMAStatements.S_mo_395069

-- Reduction mo-395069.R1 of Conjecture: The sequence {$π(2n+1)!$} is equidistributed in the interval (0,1)
-- Credit: @adavidzh

namespace OMA.R_mo_395069_R1
open OMA.S_mo_395069
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℝ), a < 0 → 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun n : ℕ => (count a b n : ℝ) / n) atTop (𝓝 (b - a))

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℝ), ¬ (a < 0) → 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun n : ℕ => (count a b n : ℝ) / n) atTop (𝓝 (b - a))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_395069.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a < 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_mo_395069_R1
