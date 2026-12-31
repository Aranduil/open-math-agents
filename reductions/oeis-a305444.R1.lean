import OMAStatements.S_oeis_a305444

-- Reduction oeis-a305444.R1 of A305444: a(n) = Product_{p is odd and prime and divisor of n} (p - 2).
-- Credit: @adavidzh

namespace OMA.R_oeis_a305444_R1
open OMA.S_oeis_a305444
open Filter
open scoped BigOperators Interval

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m →
      Tendsto
        (fun n : ℕ =>
          (primePairCount m n : ℝ) / logarithmicIntegralTwo (n : ℝ))
        atTop (nhds (2 * twinPrimeConstant * oddPrimeRatio m))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m →
      Tendsto
        (fun n : ℕ =>
          (primePairCount m n : ℝ) / logarithmicIntegralTwo (n : ℝ))
        atTop (nhds (2 * twinPrimeConstant * oddPrimeRatio m))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a305444.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a305444_R1
