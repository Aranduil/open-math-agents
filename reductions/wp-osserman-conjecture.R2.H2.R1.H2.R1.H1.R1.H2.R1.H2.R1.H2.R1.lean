import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1224.
-/

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 612 < n → n ≤ 1224 → n % 4 = 2 → ∀ r : ℕ, 2 ≤ r → 2 * r + 2 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r

def H2 : Prop :=
  ∀ n : ℕ, 1224 < n → n % 4 = 2 → ∀ r : ℕ, 2 ≤ r → 2 * r + 2 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1224
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
