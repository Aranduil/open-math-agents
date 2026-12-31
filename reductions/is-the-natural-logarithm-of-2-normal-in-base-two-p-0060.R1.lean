import OMAStatements.S_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060

-- Reduction is-the-natural-logarithm-of-2-normal-in-base-two-p-0060.R1 of Is the natural logarithm of 2 normal in base two?
-- Credit: @adavidzh

namespace OMA.R_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060_R1
open OMA.S_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → 1 ≤ r → ∀ w : Fin r → Fin 2,
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter
              (fun n => ∀ i : Fin r, Real.digits (Real.log 2) 2 (n + (i : ℕ)) = w i)).card : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds ((1 : ℝ) / 2 ^ r))

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → 1 ≤ r → ∀ w : Fin r → Fin 2,
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter
              (fun n => ∀ i : Fin r, Real.digits (Real.log 2) 2 (n + (i : ℕ)) = w i)).card : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds ((1 : ℝ) / 2 ^ r))

theorem main : H1 → H2 →
    type_of% @OMA.S_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_is_the_natural_logarithm_of_2_normal_in_base_two_p_0060_R1
