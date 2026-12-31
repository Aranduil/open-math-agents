import OMAReductions.R_oeis_a213653_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_oeis_a213653_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction
open ArithmeticFunction OMA.T66Decimal
open ArithmeticFunction
open ArithmeticFunction
open ArithmeticFunction

def H1 : Prop :=
  ∀ k c : ℕ, 300 < k → k ≤ 450 → 29 ≤ k → (c = 5 ∨ c = 8) →
    (((c+1) * 10^k - 3) / 3).Prime →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors ((c+1) * 10^k - 1 - 10^i - 10^j) = 2

def H2 : Prop :=
  ∀ k c : ℕ, 450 < k → k ≤ 600 → 29 ≤ k → (c = 5 ∨ c = 8) →
    (((c+1) * 10^k - 3) / 3).Prime →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors ((c+1) * 10^k - 1 - 10^i - 10^j) = 2

theorem main : H1 → H2 → OMA.R_oeis_a213653_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k c hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k c hlo h
  · exact h2 k c (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a213653_R1_H2_R1_H2_R1_H1_R1
