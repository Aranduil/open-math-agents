import OMAStatements.S_oeis_a226525

-- Reduction oeis-a226525.R1 of A226525: Fortunate semiprimes: least m > 1 such that m + sp(n)# is semiprime, where sp# denotes the product of the semiprimes <= sp.
-- Credit: @adavidzh

namespace OMA.R_oeis_a226525_R1
open OMA.S_oeis_a226525

/-- First half. -/
def H1 : Prop :=
  ∀ (n m : ℕ), n % 2 = 0 → 1 ≤ n →
    IsLeast {j : ℕ | 1 < j ∧ ArithmeticFunction.cardFactors (j + spr n) = 2} m → m.Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n m : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    IsLeast {j : ℕ | 1 < j ∧ ArithmeticFunction.cardFactors (j + spr n) = 2} m → m.Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a226525.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n m
  by_cases hc : n % 2 = 0
  · exact @h1 n m hc
  · exact @h2 n m hc

end OMA.R_oeis_a226525_R1
