import OMAStatements.S_oeis_a322155

-- Reduction oeis-a322155.R1 of A322155: Consecutive terms that appear more than once in A014237.
-- Credit: @adavidzh

namespace OMA.R_oeis_a322155_R1
open OMA.S_oeis_a322155

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → (a322155 n).isSome

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → (a322155 n).isSome

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a322155.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a322155_R1
