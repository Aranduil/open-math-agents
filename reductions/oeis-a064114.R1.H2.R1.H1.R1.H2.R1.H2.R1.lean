import OMAReductions.R_oeis_a064114_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a064114_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators
open OMA.S_oeis_a064114
open OMA.S_oeis_a064114 UnitaryWeirdBounds

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064114_R1_H2_R1_H1_R1_H2_R1_H2_R1
