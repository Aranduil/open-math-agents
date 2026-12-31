import OMAStatements.S_oeis_a272242

-- Reduction oeis-a272242.R1 of A272242: a(n) is the least number c such that there are exactly n abc-hits with third member c, or 0 if no such c exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a272242_R1
open OMA.S_oeis_a272242

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    ∃ c : ℕ, Nat.card { a : ℕ | ∃ b, IsAbcHit a b c } = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∃ c : ℕ, Nat.card { a : ℕ | ∃ b, IsAbcHit a b c } = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a272242.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a272242_R1
