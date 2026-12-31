import OMAReductions.R_PartitionParity_ono_polynomial_R2_H2_R1_H2_R1

-- Reduction PartitionParity.ono.polynomial.R2.H2.R1.H2.R1.H2.R1 of step PartitionParity.ono.polynomial.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H2_R1_H2_R1

open Filter Polynomial Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (b d : ℕ), b % 2 = 0 → 600 < b → 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      partitionNumber b % 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (b d : ℕ), b % 2 ≠ 0 → 600 < b → 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      partitionNumber b % 2

theorem main : H1 → H2 →
    OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b d
  by_cases hc : b % 2 = 0
  · exact @h1 b d hc
  · exact @h2 b d hc

end OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H2_R1_H2_R1
