import OMAStatements.S_oeis_a401165_c2

-- Reduction oeis-a401165-c2.R1 of A401165: Largest possible gap between adjacent elements of cyclic planar difference sets over Z_(m^2+m+1), m = A000961(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a401165_c2_R1
open OMA.S_oeis_a401165_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ) (D : Finset (CyclicGroup q)), q % 2 = 0 → IsPrimePow q → IsPlanarDifferenceSet D → IsSingerType D

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ) (D : Finset (CyclicGroup q)), q % 2 ≠ 0 → IsPrimePow q → IsPlanarDifferenceSet D → IsSingerType D

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a401165_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q D
  by_cases hc : q % 2 = 0
  · exact @h1 q D hc
  · exact @h2 q D hc

end OMA.R_oeis_a401165_c2_R1
