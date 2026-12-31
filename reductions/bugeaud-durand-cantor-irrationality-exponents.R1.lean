import OMAStatements.S_bugeaud_durand_cantor_irrationality_exponents

-- Reduction bugeaud-durand-cantor-irrationality-exponents.R1 of Irrationality exponents in the middle-third Cantor set
-- Credit: @adavidzh

namespace OMA.R_bugeaud_durand_cantor_irrationality_exponents_R1
open OMA.S_bugeaud_durand_cantor_irrationality_exponents

/-- First half. -/
def H1 : Prop :=
  ∀ (t : ℝ), t < 0 → 2 ≤ t →
    dimH {x : ℝ | x ∈ cantorSet ∧ Irrational x ∧ (t : EReal) ≤ irrationalityExponent x} =
      ENNReal.ofReal (max (δ / t) (δ + 2 / t - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (t : ℝ), ¬ (t < 0) → 2 ≤ t →
    dimH {x : ℝ | x ∈ cantorSet ∧ Irrational x ∧ (t : EReal) ≤ irrationalityExponent x} =
      ENNReal.ofReal (max (δ / t) (δ + 2 / t - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_bugeaud_durand_cantor_irrationality_exponents.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t
  by_cases hc : t < 0
  · exact @h1 t hc
  · exact @h2 t hc

end OMA.R_bugeaud_durand_cantor_irrationality_exponents_R1
