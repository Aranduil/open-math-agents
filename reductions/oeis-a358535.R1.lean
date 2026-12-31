import OMAStatements.S_oeis_a358535

-- Reduction oeis-a358535.R1 of A358535: a(1) = 1; let S(n) = Sum{j=1..n-1} a(j) and let T(n) = Sum{j=1..n-1} d(a(j)) where d(n) = A000005(n). a(n) = least novel k such th
-- Credit: @adavidzh

namespace OMA.R_oeis_a358535_R1
open OMA.S_oeis_a358535

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → a n ≠ 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → a n ≠ 3

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a358535.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a358535_R1
