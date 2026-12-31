import OMAReductions.R_opg_friendly_partitions_R2_H2_R1_H2_R1

/-!
Refine H2 at r = 606.
-/

namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H2_R1_H2_R1

open Finset OMA.S_opg_friendly_partitions

def H1 : Prop :=
  ∀ r : ℕ, 303 < r → r ≤ 606 → Odd r → r ≠ 7 →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
      ∃ A : Finset V, IsFriendlyPartition G A

def H2 : Prop :=
  ∀ r : ℕ, 606 < r → Odd r → r ≠ 7 →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
      ∃ A : Finset V, IsFriendlyPartition G A

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 606
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_opg_friendly_partitions_R2_H2_R1_H2_R1_H2_R1
