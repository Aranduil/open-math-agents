import OMAReductions.R_PartitionParity_ono_polynomial_R1_H1_R1

-- Reduction PartitionParity.ono.polynomial.R1.H1.R1.H2.R1 of step PartitionParity.ono.polynomial.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_PartitionParity_ono_polynomial_R1_H1_R1_H2_R1

open Polynomial Filter Nat
open scoped Topology
open OMA.R_PartitionParity_ono_polynomial_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (P : ℕ[X]), Nonempty (ℕ[X]) → 2 ≤ P.natDegree → {n : ℕ | Even (partitionNumber (P.eval n))}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (P : ℕ[X]), ¬ Nonempty (ℕ[X]) → 2 ≤ P.natDegree → {n : ℕ | Even (partitionNumber (P.eval n))}.Infinite

theorem main : H1 → H2 →
    OMA.R_PartitionParity_ono_polynomial_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P
  by_cases hc : Nonempty (ℕ[X])
  · exact @h1 P hc
  · exact @h2 P hc

end OMA.R_PartitionParity_ono_polynomial_R1_H1_R1_H2_R1
