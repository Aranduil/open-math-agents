import OMAStatements.S_oeis_a186144

-- Reduction oeis-a186144.R1 of A186144: Number of elements in the symmetric group S_n whose distance from a fixed element is the group diameter under compositions of (1,2
-- Credit: @adavidzh

namespace OMA.R_oeis_a186144_R1
open OMA.S_oeis_a186144
open Equiv

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n → a n = if Even n then 1 else 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n → a n = if Even n then 1 else 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a186144.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a186144_R1
