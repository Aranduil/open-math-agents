import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open ArithmeticFunction Finset
open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card → Even (n.factorization 2) → sigma 1 n % n ≠ 5

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card → Even (n.factorization 2) → sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1_H2_R1_H2_R1
