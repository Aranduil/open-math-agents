import OMAStatements.S_oeis_a238266

-- Reduction oeis-a238266.R1 of A238266: a(n) is the largest number that can be written in the form a(n) = 2^k1 * p1^k2 + 2^k3 * p2^k4 in n distinct ways, where p1 and p2 
-- Credit: @adavidzh

namespace OMA.R_oeis_a238266_R1
open OMA.S_oeis_a238266

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → {m : ℕ | ways m = n}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → {m : ℕ | ways m = n}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238266.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a238266_R1
