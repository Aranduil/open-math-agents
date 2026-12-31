import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 1212.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1_H2_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

def H1 : Prop :=
  ∀ r : ℕ, 606 < r → r ≤ 1212 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

def H2 : Prop :=
  ∀ r : ℕ, 1212 < r → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1212
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1_H2_R1
