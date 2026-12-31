import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k n : ℕ, 300 < k → k ≤ 450 → 5 ≤ k → k ≤ 6 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

def H2 : Prop :=
  ∀ k n : ℕ, 450 < k → k ≤ 600 → 5 ≤ k → k ≤ 6 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 k n hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k n hlo h
  · exact h2 k n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
