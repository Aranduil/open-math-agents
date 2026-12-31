import OMAReductions.R_OeisA76495_conjecture_R2_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 10≤n.primeFactors.card → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n % n ≠ 5

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 10≤n.primeFactors.card → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1_H2_R1
