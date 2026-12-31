import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R1_H3_R1

/-!
Bisect H1 band (1, 301] at D = 151.
-/

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H3_R1_H1_R1

open Nat PartitionParity

def H1 : Prop :=
  ∀ D : ℕ, 1 < D → D ≤ 151 → Squarefree D → D % 24 = 23 →
    ∀ P : ℕ → Prop, (P = Even ∨ P = Odd) →
      (∃ m : ℕ, m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))) →
      {m : ℕ | m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))}.Infinite

def H2 : Prop :=
  ∀ D : ℕ, 151 < D → D ≤ 301 → Squarefree D → D % 24 = 23 →
    ∀ P : ℕ → Prop, (P = Even ∨ P = Odd) →
      (∃ m : ℕ, m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))) →
      {m : ℕ | m.Coprime 6 ∧ P (partitionNumber ((D * m ^ 2 + 1) / 24))}.Infinite

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H3_R1.H1 := by
  intro h1 h2 D hlo hhi
  by_cases h : D ≤ 151
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h) hhi

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H3_R1_H1_R1
