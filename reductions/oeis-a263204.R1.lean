import OMAStatements.S_oeis_a263204

-- Reduction oeis-a263204.R1 of A263204: Number of twin prime pairs between n^2 and (n+2)^2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a263204_R1
open OMA.S_oeis_a263204

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → (HasTwinPairBetween n ↔ n ≠ 26)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → (HasTwinPairBetween n ↔ n ≠ 26)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a263204.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a263204_R1
