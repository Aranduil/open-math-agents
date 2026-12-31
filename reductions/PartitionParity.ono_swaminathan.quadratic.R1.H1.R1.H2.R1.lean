import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R1_H1_R1

/-!
Split tail 23999 < D at D = 24999.
-/

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H1_R1_H2_R1

open Finset PowerSeries PowerSeries.WithPiTopology
open scoped BigOperators PowerSeries.WithPiTopology
open Finset
open scoped BigOperators
open Finset PowerSeries
open scoped BigOperators
open Finset PowerSeries
open scoped BigOperators
open Nat Finset
open Nat Finset

def H1 : Prop :=
  ∀ D : ℕ, 23999 < D → D ≤ 24999 → Squarefree D → D%24=23 →
    Even (partitionNumber ((D+1)/24)) →
    ∃ n : ℕ, (∑ m ∈ n.divisors,
      if m.Coprime 6 ∧ (n/m).Coprime D then
        (partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0) ≠ 0

def H2 : Prop :=
  ∀ D : ℕ, 24999 < D → Squarefree D → D%24=23 →
    Even (partitionNumber ((D+1)/24)) →
    ∃ n : ℕ, (∑ m ∈ n.divisors,
      if m.Coprime 6 ∧ (n/m).Coprime D then
        (partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H1_R1.H2 := by
  intro h1 h2 D hlo
  by_cases hle : D ≤ 24999
  · exact h1 D hlo hle
  · exact h2 D (by omega)

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H1_R1_H2_R1
