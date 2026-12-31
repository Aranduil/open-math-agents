import OMAStatements.S_oeis_a397209

-- Reduction oeis-a397209.R1 of A397209: a(n) is the smallest index k such that A397208(k) = n, or -1 if no such k exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a397209_R1
open OMA.S_oeis_a397209

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ k : ℕ, 1 ≤ k ∧ A397208 k = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ A397208 k = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a397209.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a397209_R1
