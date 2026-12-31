import OMAReductions.R_Erdos19_erdos_19_R1_H1_R3

-- Reduction Erdos19.erdos_19.R1.H1.R3.H2.R1 of step Erdos19.erdos_19.R1.H1.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos19_erdos_19_R1_H1_R3_H2_R1

open Finset
open OMA.R_Erdos19_erdos_19_R1_H1_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))), n % 2 = 0 → 4 < n → 2*n+1 ≤ K.card →
    (∃ T ∈ K, T.card = 2) → (∀ A ∈ K, 2 ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (K.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    (∀ T ∈ K, ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ K.erase T, ∀ B ∈ K.erase T,
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
    (∀ T ∈ K, T.card = 2 → ∀ c : Finset (Fin n) → Fin n,
      (∀ A ∈ K.erase T, ∀ B ∈ K.erase T, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
      (∀ i, 2 ≤ ((K.erase T).filter fun A => c A = i).card) ∧
      (∀ A ∈ K.erase T, ((K.erase T).filter fun B => c B = c A).card = 2 →
        ∀ i, i ≠ c A → ∃ B ∈ K.erase T, c B = i ∧ (A ∩ B).Nonempty)) →
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))), n % 2 ≠ 0 → 4 < n → 2*n+1 ≤ K.card →
    (∃ T ∈ K, T.card = 2) → (∀ A ∈ K, 2 ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (K.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    (∀ T ∈ K, ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ K.erase T, ∀ B ∈ K.erase T,
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
    (∀ T ∈ K, T.card = 2 → ∀ c : Finset (Fin n) → Fin n,
      (∀ A ∈ K.erase T, ∀ B ∈ K.erase T, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) →
      (∀ i, 2 ≤ ((K.erase T).filter fun A => c A = i).card) ∧
      (∀ A ∈ K.erase T, ((K.erase T).filter fun B => c B = c A).card = 2 →
        ∀ i, i ≠ c A → ∃ B ∈ K.erase T, c B = i ∧ (A ∩ B).Nonempty)) →
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n K
  by_cases hc : n % 2 = 0
  · exact @h1 n K hc
  · exact @h2 n K hc

end OMA.R_Erdos19_erdos_19_R1_H1_R3_H2_R1
