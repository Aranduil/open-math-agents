import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1 of step Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), n % 2 = 0 → 4 ≤ r → 2 * r * r - r ≤ n →
  (r = 4 → 34 ≤ n) → (r = 5 → 53 ≤ n) → (r = 6 → 76 ≤ n) →
  (5 ≤ r → (3 * r * r - 4 * r + 1) * n < n * n + r * r * (r - 1) * (r - 2)) →
  (8 ≤ r → 3 * r * r - 7 * r - 1 ≤ n) →
  (8 ≤ r → (4 * r * r - 8 * r + 1) * n + 10 * r * r * r + 9 * r < n * n + 3 * r * r * r * r + 12 * r * r) →
  (∀ A ∈ K, A.card = r) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  2 * n + 2 ≤ K.card →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → 2 * n + M.card ≤ K.card + 1) →
  (2 * r * r ≤ n → (3 * r - 5) * n < (r - 1) * K.card + (r - 1) * (r * r - r + 1)) →
  2 * n * n ≤ r * r * (K.card - 1) + r * (n - r) * ((n - r) / (r - 1)) →
  (∃ D m : ℕ, 1 ≤ m ∧ m ≤ (n - 1) / (r - 1) ∧ D ≤ r * ((n - r) / (r - 1)) ∧ D + r ≤ r * m ∧
    m * (D + r + 1) ≤ m * m + r * K.card ∧ 2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D) →
  (∀ T : ℕ, T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n →
    T + r * ((n - r) / (r - 1)) + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * n →
    (T + r * r < n ∨ T + r * ((n - r) / (r - 1)) + r * r < 2 * n) →
    T + r * ((n - r) / (r - 1)) + (r * r) / 2 + 2 < 2 * n →
    T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n →
    2 * n + T < K.card) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), n % 2 ≠ 0 → 4 ≤ r → 2 * r * r - r ≤ n →
  (r = 4 → 34 ≤ n) → (r = 5 → 53 ≤ n) → (r = 6 → 76 ≤ n) →
  (5 ≤ r → (3 * r * r - 4 * r + 1) * n < n * n + r * r * (r - 1) * (r - 2)) →
  (8 ≤ r → 3 * r * r - 7 * r - 1 ≤ n) →
  (8 ≤ r → (4 * r * r - 8 * r + 1) * n + 10 * r * r * r + 9 * r < n * n + 3 * r * r * r * r + 12 * r * r) →
  (∀ A ∈ K, A.card = r) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  2 * n + 2 ≤ K.card →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → 2 * n + M.card ≤ K.card + 1) →
  (2 * r * r ≤ n → (3 * r - 5) * n < (r - 1) * K.card + (r - 1) * (r * r - r + 1)) →
  2 * n * n ≤ r * r * (K.card - 1) + r * (n - r) * ((n - r) / (r - 1)) →
  (∃ D m : ℕ, 1 ≤ m ∧ m ≤ (n - 1) / (r - 1) ∧ D ≤ r * ((n - r) / (r - 1)) ∧ D + r ≤ r * m ∧
    m * (D + r + 1) ≤ m * m + r * K.card ∧ 2 * n * n ≤ r * r * (K.card - 1) + (n - r) * D) →
  (∀ T : ℕ, T + max ((n - 1) / (r - 1)) (r * r - r + 1) < n →
    T + r * ((n - r) / (r - 1)) + (r * r + 2 * ((r - 1) * (r - 1))) / 3 < 2 * n →
    (T + r * r < n ∨ T + r * ((n - r) / (r - 1)) + r * r < 2 * n) →
    T + r * ((n - r) / (r - 1)) + (r * r) / 2 + 2 < 2 * n →
    T + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) ≤ 2 * n →
    2 * n + T < K.card) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n r K
  by_cases hc : n % 2 = 0
  · exact @h1 n r K hc
  · exact @h2 n r K hc

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
