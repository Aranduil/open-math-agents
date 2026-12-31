import OMAReductions.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a237588

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Odd n → 1 < n → IsSquare n → 3 ∣ n → (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p % 6 ≠ 2) →
    3 ≤ (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card → Odd (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card → a n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Odd n → 1 < n → IsSquare n → 3 ∣ n → (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p % 6 ≠ 2) →
    3 ≤ (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card → Odd (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1
