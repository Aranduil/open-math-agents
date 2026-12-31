import OMAStatements.S_oeis_a161623_c2

-- Reduction oeis-a161623-c2.R1 of A161623: Greatest k for which the Andrica-like conjectural inequalities, prime(k+1)-prime(k)-(1/n)*sqrt(prime(k)) < 0, appear to fail, base
-- Credit: @adavidzh

namespace OMA.R_oeis_a161623_c2_R1
open OMA.S_oeis_a161623_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 30 < k → (prime (k + 1) : ℝ) - prime k < Real.sqrt (prime k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 30 < k → (prime (k + 1) : ℝ) - prime k < Real.sqrt (prime k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a161623_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a161623_c2_R1
