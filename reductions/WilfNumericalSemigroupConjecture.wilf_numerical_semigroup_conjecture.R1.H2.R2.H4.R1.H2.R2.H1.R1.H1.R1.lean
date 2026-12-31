import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R2_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R2_H1_R1_H1_R1

open AddSubmonoid WilfNumericalSemigroupConjecture
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → 1 ≤ m →
  ∀ (L : Finset (Fin 3 → ℕ)) (a : Fin 3 → ℕ),
  (∀ i, m < a i) →
  L.card = m →
  (∀ x ∈ L, ∀ y : Fin 3 → ℕ, (∀ i, y i ≤ x i) → y ∈ L) →
  (∀ x ∈ L, ∀ y ∈ L,
    (∑ i : Fin 3, x i * a i) % m = (∑ i : Fin 3, y i * a i) % m → x = y) →
  ∀ (N : ℕ), (∀ x ∈ L, (∑ i : Fin 3, x i * a i) ≤ N) →
  (∃ x ∈ L, N ≤ ∑ i : Fin 3, x i * a i) →
  2 * (3 + 1) * (∑ x ∈ L, ∑ i : Fin 3, x i * a i) ≤
    2 * m * 3 * (N + 1 - m) + (3 + 1) * m * (m - 1)

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → 1 ≤ m →
  ∀ (L : Finset (Fin 3 → ℕ)) (a : Fin 3 → ℕ),
  (∀ i, m < a i) →
  L.card = m →
  (∀ x ∈ L, ∀ y : Fin 3 → ℕ, (∀ i, y i ≤ x i) → y ∈ L) →
  (∀ x ∈ L, ∀ y ∈ L,
    (∑ i : Fin 3, x i * a i) % m = (∑ i : Fin 3, y i * a i) % m → x = y) →
  ∀ (N : ℕ), (∀ x ∈ L, (∑ i : Fin 3, x i * a i) ≤ N) →
  (∃ x ∈ L, N ≤ ∑ i : Fin 3, x i * a i) →
  2 * (3 + 1) * (∑ x ∈ L, ∑ i : Fin 3, x i * a i) ≤
    2 * m * 3 * (N + 1 - m) + (3 + 1) * m * (m - 1)

theorem main : H1 → H2 → OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R2_H1_R1_H1_R1
