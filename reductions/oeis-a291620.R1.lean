import OMAStatements.S_oeis_a291620

-- Reduction oeis-a291620.R1 of A291620: Branch term sn(b), b > 1 of equivalence classes of prime sequences {sn(k)} for k > 0 derived by records of first differences of Ro
-- Credit: @adavidzh

namespace OMA.R_oeis_a291620_R1
open OMA.S_oeis_a291620

/-- First half. -/
def H1 : Prop :=
  ∀ (i p : ℕ), i % 2 = 0 → 2 < i → IsLeaf i p →
    ∃ b ∈ records (2 * i), p < b ∧ b ∈ used i

/-- Second half. -/
def H2 : Prop :=
  ∀ (i p : ℕ), i % 2 ≠ 0 → 2 < i → IsLeaf i p →
    ∃ b ∈ records (2 * i), p < b ∧ b ∈ used i

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a291620.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i p
  by_cases hc : i % 2 = 0
  · exact @h1 i p hc
  · exact @h2 i p hc

end OMA.R_oeis_a291620_R1
