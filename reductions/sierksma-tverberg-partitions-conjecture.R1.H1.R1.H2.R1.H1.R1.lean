import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at r = 454.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1_H1_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

def H1 : Prop :=
  ∀ r : ℕ, 303 < r → r ≤ 454 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

def H2 : Prop :=
  ∀ r : ℕ, 454 < r → r ≤ 606 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 454
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H2_R1_H1_R1
