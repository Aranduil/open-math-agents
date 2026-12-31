import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 9 = 5 → ¬5 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = 3*n →
    7 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 23 ≤ p) → 14872858 ≤ n → False

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n % 9 = 5 → ¬5 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = 3*n →
    7 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 23 ≤ p) → 14872858 ≤ n → False

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
