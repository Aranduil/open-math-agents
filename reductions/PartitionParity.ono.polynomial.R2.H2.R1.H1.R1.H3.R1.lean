import OMAReductions.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1

/-!
Bisect H3 at b = 150.
-/

namespace OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1_H3_R1

open Filter Polynomial Nat

def H1 : Prop :=
  ∀ b d : ℕ, b ≤ 150 → 0 < b → 2 ≤ d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      Nat.partitionNumber b % 2

def H2 : Prop :=
  ∀ b d : ℕ, 150 < b → b ≤ 300 → 0 < b → 2 ≤ d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      Nat.partitionNumber b % 2

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 b d hhi
  by_cases h : b ≤ 150
  · exact h1 b d h
  · exact h2 b d (Nat.lt_of_not_ge h) hhi

end OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1_H3_R1
