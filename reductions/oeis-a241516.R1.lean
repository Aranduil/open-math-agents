import OMAStatements.S_oeis_a241516

-- Reduction oeis-a241516.R1 of A241516: Least positive primitive root g < prime(n) modulo prime(n) which is also a partition number given by A000041, or 0 if such a numbe
-- Credit: @adavidzh

namespace OMA.R_oeis_a241516_R1
open OMA.S_oeis_a241516

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∃ k : ℕ, partNum k < p ∧ orderOf ((partNum k : ℕ) : ZMod p) = p - 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∃ k : ℕ, partNum k < p ∧ orderOf ((partNum k : ℕ) : ZMod p) = p - 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a241516.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a241516_R1
