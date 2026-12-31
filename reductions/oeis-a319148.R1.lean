import OMAStatements.S_oeis_a319148

-- Reduction oeis-a319148.R1 of A319148: Irregular triangle T(n,m) where row n lists differences m = j*p - r - 1, with iterator 1 <= j <= A002110(n), p = prime(n+1), and r
-- Credit: @adavidzh

namespace OMA.R_oeis_a319148_R1
open OMA.S_oeis_a319148

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    Nat.gcd (jacobsthal (primorialN n)) (Nat.nth Nat.Prime n) = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    Nat.gcd (jacobsthal (primorialN n)) (Nat.nth Nat.Prime n) = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a319148.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a319148_R1
