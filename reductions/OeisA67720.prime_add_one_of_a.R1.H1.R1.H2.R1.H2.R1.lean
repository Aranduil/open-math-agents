import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1204.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 602 < k → k ≤ 1204 → Odd k →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →
    ¬ (k ^ 2 + 1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →
    16 ∣ (k + 1).totient →
    (∀ p : ℕ, p.Prime → k + 1 ≠ 2 * p ∧ k + 1 ≠ 4 * p ∧ k + 1 ≠ 8 * p) → False

def H2 : Prop :=
  ∀ k : ℕ, 1204 < k → Odd k →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →
    ¬ (k ^ 2 + 1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →
    16 ∣ (k + 1).totient →
    (∀ p : ℕ, p.Prime → k + 1 ≠ 2 * p ∧ k + 1 ≠ 4 * p ∧ k + 1 ≠ 8 * p) → False

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1204
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1_H2_R1_H2_R1
