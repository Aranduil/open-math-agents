import OMAReductions.R_Erdos19_erdos_19_R1_H2_R2

-- Reduction Erdos19.erdos_19.R1.H2.R2.H2.R1 of step Erdos19.erdos_19.R1.H2.R2.H2
-- Credit: @adavidzh

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H2_R2_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))), n % 2 = 0 → 9 < n →
    (∀ A ∈ L, 3 ≤ A.card) →
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T : Finset (Fin n), T.card = 3 → ∃ B ∈ L, 1 < (T ∩ B).card) →
    (∀ A ∈ L, ∀ x : Fin n, x ∉ A → ∃ B ∈ L, x ∈ B ∧ (A ∩ B).Nonempty) →
    n * (n - 2) ≤ 2 * ∑ A ∈ L, A.card * (A.card - 1) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))), n % 2 ≠ 0 → 9 < n →
    (∀ A ∈ L, 3 ≤ A.card) →
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T : Finset (Fin n), T.card = 3 → ∃ B ∈ L, 1 < (T ∩ B).card) →
    (∀ A ∈ L, ∀ x : Fin n, x ∉ A → ∃ B ∈ L, x ∈ B ∧ (A ∩ B).Nonempty) →
    n * (n - 2) ≤ 2 * ∑ A ∈ L, A.card * (A.card - 1) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L
  by_cases hc : n % 2 = 0
  · exact @h1 n L hc
  · exact @h2 n L hc

end OMA.R_Erdos19_erdos_19_R1_H2_R2_H2_R1
