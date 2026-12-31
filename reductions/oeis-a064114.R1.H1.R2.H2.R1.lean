import OMAReductions.R_oeis_a064114_R1_H1_R2

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a064114_R1_H1_R2_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators
open OMA.S_oeis_a064114
open OMA.S_oeis_a064114 UnitaryWeirdBounds

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    (∀ p ∈ n.primeFactors, 7 ≤ p) →
    18 ≤ n.primeFactors.card → 1357656019974967471687377449 ≤ n →
    ((∀ p ∈ n.primeFactors, 11 ≤ p) →
      31 ≤ n.primeFactors.card ∧
        7105630242567996762185122555313528897845637444413640621 ≤ n) →
    IsUnitaryPseudoperfect n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    (∀ p ∈ n.primeFactors, 7 ≤ p) →
    18 ≤ n.primeFactors.card → 1357656019974967471687377449 ≤ n →
    ((∀ p ∈ n.primeFactors, 11 ≤ p) →
      31 ≤ n.primeFactors.card ∧
        7105630242567996762185122555313528897845637444413640621 ≤ n) →
    IsUnitaryPseudoperfect n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1_H1_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a064114_R1_H1_R2_H2_R1
