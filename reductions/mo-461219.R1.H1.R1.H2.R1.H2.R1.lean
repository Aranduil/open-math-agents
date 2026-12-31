import OMAReductions.R_mo_461219_R1_H1_R1_H2_R1
import Mathlib

open Finset Nat

/-! Split at the least admissible value. -/

namespace OMA.R_mo_461219_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → (∀ p k : ℕ, p.Prime → n = k * p → p < 8 * k + 4) → (2 * n * Nat.totient n ∣ (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d)) → n = 6 → (2 * n - 1).Prime
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → (∀ p k : ℕ, p.Prime → n = k * p → p < 8 * k + 4) → (2 * n * Nat.totient n ∣ (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d)) → n ≠ 6 → (2 * n - 1).Prime
theorem main : H1 → H2 → OMA.R_mo_461219_R1_H1_R1_H2_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  intro h4
  by_cases h : n = 6
  · exact hA n h1 h2 h3 h4 h
  · exact hB n h1 h2 h3 h4 h
end OMA.R_mo_461219_R1_H1_R1_H2_R1_H2_R1
