import OMAStatements.S_oeis_a084826

-- Reduction oeis-a084826.R1 of A084826: Best packing of m>1 equal spheres in a cube setting a new density record.
-- Credit: @adavidzh

namespace OMA.R_oeis_a084826_R1
open OMA.S_oeis_a084826

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → m ≤ 63 →
    (IsRecord m ↔ m ∈ ({2, 3, 4, 6, 7, 8, 31, 32, 48, 60, 61, 62, 63} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → m ≤ 63 →
    (IsRecord m ↔ m ∈ ({2, 3, 4, 6, 7, 8, 31, 32, 48, 60, 61, 62, 63} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a084826.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a084826_R1
