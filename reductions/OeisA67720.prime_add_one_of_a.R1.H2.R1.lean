import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1

/-!
Split tail 1 < k at k = 301.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 301 → Even k →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →
    ¬ (k ^ 2 + 1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →
    (Squarefree (k ^ 2 + 1) → 64 ∣ k * (k + 1).totient) →
    (∀ a : ℕ, k + 1 ≠ 3 ^ a ∧ k + 1 ≠ 5 ^ a) → (k + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → Even k →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →
    ¬ (k ^ 2 + 1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →
    (Squarefree (k ^ 2 + 1) → 64 ∣ k * (k + 1).totient) →
    (∀ a : ℕ, k + 1 ≠ 3 ^ a ∧ k + 1 ≠ 5 ^ a) → (k + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1
