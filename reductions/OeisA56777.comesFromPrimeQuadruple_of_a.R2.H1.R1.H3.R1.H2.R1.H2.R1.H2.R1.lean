import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

def H1 : Prop :=
  ∀ n p q a : ℕ, 600 < n → n ≤ 1200 → Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n = p ^ a * q →
    False

def H2 : Prop :=
  ∀ n p q a : ℕ, 1200 < n → Odd n → A n →
    3 ≤ (n + 12).primeFactors.card →
    4 ≤ (n + 12).primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ (n + 12).totient →
    n.totient % 8 = 4 →
    1 ≤ ((n + 12).primeFactors.filter fun r => Odd ((n + 12).factorization r)).card →
    p.Prime → q.Prime → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n = p ^ a * q →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p q a hlo
  by_cases h : n ≤ 1200
  · exact h1 n p q a hlo h
  · exact h2 n p q a (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
