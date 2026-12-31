import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ D : ℕ, ∀ n m : ℕ, 2 ≤ m → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = m) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → 0 < (A ∩ B).card ∧ 4 * (A ∩ B).card < m) →
    D ^ m < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ D : ℕ, ∀ n m : ℕ, 2 ≤ m → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = m) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → 0 < (A ∩ B).card ∧ 4 * (A ∩ B).card < m) →
    D ^ m < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
