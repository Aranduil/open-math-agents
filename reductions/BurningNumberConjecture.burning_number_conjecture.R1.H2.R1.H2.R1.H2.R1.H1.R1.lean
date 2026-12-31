import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph BurningNumberConjecture Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∀ (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = k ^ 2 → 3 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard) →
    (∀ c d : V, k - 1 ≤ {v | k ≤ T.dist c v ∧ k ≤ T.dist d v + 1}.ncard) →
    2 * k < T.diam →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ (v = s j ∨ T.Adj (s j) v)) →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ T.dist (s j) v ≤ 2) →
    burningNumber T ≤ k

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree →
    Fintype.card V = k ^ 2 → 3 ≤ k →
    (∃ u v, u ≠ v ∧ 3 ≤ (T.neighborSet u).ncard ∧ 3 ≤ (T.neighborSet v).ncard) →
    (∀ c d : V, k - 1 ≤ {v | k ≤ T.dist c v ∧ k ≤ T.dist d v + 1}.ncard) →
    2 * k < T.diam →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ (v = s j ∨ T.Adj (s j) v)) →
    (¬ ∃ (m : ℕ) (s : ℕ → V), (∀ j, j + 1 < m → T.Adj (s j) (s (j + 1))) ∧
      (∀ i j, i < m → j < m → s i = s j → i = j) ∧
      ∀ v, ∃ j, j < m ∧ T.dist (s j) v ≤ 2) →
    burningNumber T ≤ k

theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
