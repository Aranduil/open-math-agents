import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H2_R1

/-!
Refine H2 at n = 1224.
-/

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H2_R1_H2_R1

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences Filter Finset

def H1 : Prop :=
  ∀ n : ℕ, 612 < n → n ≤ 1224 → (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 1224 < n → (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1224
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H2_R1_H2_R1
