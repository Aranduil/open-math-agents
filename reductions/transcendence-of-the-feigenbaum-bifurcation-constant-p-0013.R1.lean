import OMAStatements.S_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013

-- Reduction transcendence-of-the-feigenbaum-bifurcation-constant-p-0013.R1 of Transcendence of the Feigenbaum bifurcation constant δ
-- Credit: @adavidzh

namespace OMA.R_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013_R1
open OMA.S_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → Tendsto (fun n : ℕ => (crit (n + 1) - crit n) / (crit (n + 2) - crit (n + 1))) atTop (𝓝 δ) →
      Transcendental ℚ δ

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → Tendsto (fun n : ℕ => (crit (n + 1) - crit n) / (crit (n + 2) - crit (n + 1))) atTop (𝓝 δ) →
      Transcendental ℚ δ

theorem main : H1 → H2 →
    type_of% @OMA.S_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_transcendence_of_the_feigenbaum_bifurcation_constant_p_0013_R1
