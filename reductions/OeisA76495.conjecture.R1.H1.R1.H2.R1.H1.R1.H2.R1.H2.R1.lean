import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset SigmaFive

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → ¬ IsSquare n → 9 ≤ n.primeFactors.card → 3 ∣ n →
    (n.primeFactors.card ≤ 15 → 5 ∣ n) →
    (n.primeFactors.card ≤ 11 → 7 ∣ n) →
    (n.primeFactors.card ≤ 9 → 11 ∣ n) →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ 3*n+5

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n → ¬ IsSquare n → 9 ≤ n.primeFactors.card → 3 ∣ n →
    (n.primeFactors.card ≤ 15 → 5 ∣ n) →
    (n.primeFactors.card ≤ 11 → 7 ∣ n) →
    (n.primeFactors.card ≤ 9 → 11 ∣ n) →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ 3*n+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
