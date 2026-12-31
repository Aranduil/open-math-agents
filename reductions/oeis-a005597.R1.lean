import OMAStatements.S_oeis_a005597

-- Reduction oeis-a005597.R1 of A005597: Decimal expansion of the twin prime constant C2 = Product{ p prime >= 3 } (1-1/(p-1)^2).
-- Credit: @adavidzh

namespace OMA.R_oeis_a005597_R1
open OMA.S_oeis_a005597
open Filter MeasureTheory
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m →
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (pairCount m n : ℝ))
      (fun n : ℕ => (2 * twinPrimeConstant * gapCorrection m) * liTwo n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m →
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (pairCount m n : ℝ))
      (fun n : ℕ => (2 * twinPrimeConstant * gapCorrection m) * liTwo n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a005597.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a005597_R1
