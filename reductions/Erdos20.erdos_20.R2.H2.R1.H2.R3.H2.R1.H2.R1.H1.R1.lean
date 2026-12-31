import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ D : ℕ, ∀ n m : ℕ, 2 ≤ m → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = m) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → 0 < (A ∩ B).card ∧ 4 * (A ∩ B).card < m) →
    D ^ m < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ D : ℕ, ∀ n m : ℕ, 2 ≤ m → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = m) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → 0 < (A ∩ B).card ∧ 4 * (A ∩ B).card < m) →
    D ^ m < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
