import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

/-- The planar count for three and four parts. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 4 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

/-- The planar count for five to 303 parts. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 < r → r ≤ 303 → ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

/-- A split of the step by the number of parts. It proves nothing by itself. -/
theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1.H1 := by
  intro ha hb r h hr
  by_cases h' : r ≤ 4
  · exact ha r h h'
  · exact hb r (by omega) hr

end OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1
