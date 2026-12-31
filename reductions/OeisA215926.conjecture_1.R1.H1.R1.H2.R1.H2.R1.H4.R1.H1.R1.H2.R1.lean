import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k n : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 7 ≤ k → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → k ≤ 300 → 7 ≤ k → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 k n hlo
  by_cases h : k ≤ 300
  · exact h1 k n hlo h
  · exact h2 k n (Nat.lt_of_not_ge h)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
