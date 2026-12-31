import OMAStatements.S_wp_do_the_ulam_numbers_have_a_positive_density_c2

-- Reduction wp-do-the-ulam-numbers-have-a-positive-density-c2.R1 of Do the Ulam numbers have a positive density?
-- Credit: @adavidzh

namespace OMA.R_wp_do_the_ulam_numbers_have_a_positive_density_c2_R1
open OMA.S_wp_do_the_ulam_numbers_have_a_positive_density_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℕ), Function.Injective u → IsUlamSeq u →
      0 < Filter.liminf (fun N : ℕ => ({n : ℕ | u n ≤ N}.ncard : ℝ) / N) Filter.atTop

/-- Second half. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℕ), ¬ Function.Injective u → IsUlamSeq u →
      0 < Filter.liminf (fun N : ℕ => ({n : ℕ | u n ≤ N}.ncard : ℝ) / N) Filter.atTop

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_do_the_ulam_numbers_have_a_positive_density_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u
  by_cases hc : Function.Injective u
  · exact @h1 u hc
  · exact @h2 u hc

end OMA.R_wp_do_the_ulam_numbers_have_a_positive_density_c2_R1
