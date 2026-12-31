import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1

/-!
Bisect H1 band [6, 306] at n = 156.
-/

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences Filter Finset

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 156 → (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 156 < n → n ≤ 306 → (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) →
    (∀ t : ℕ, ¬ IsPrimePow (aliquot^[t] n)) →
    (∀ t : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → aliquot^[t] n ≠ p * q) →
    (∀ t : ℕ, Odd (aliquot^[t] n) → 3 ≤ (aliquot^[t] n).primeFactors.card) →
    False

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 156
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1
