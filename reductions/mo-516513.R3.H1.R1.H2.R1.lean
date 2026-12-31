import OMAReductions.R_mo_516513_R3_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mo_516513_R3_H1_R1_H2_R1

open Finset Nat ArithmeticFunction
open OddAbundantHalf ArithmeticFunction Finset OMA.S_mo_516513

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∃ d ∈ n.properDivisors, sigma 1 d = 2 * d) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∃ d ∈ n.properDivisors, sigma 1 d = 2 * d) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → OMA.R_mo_516513_R3_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_516513_R3_H1_R1_H2_R1
