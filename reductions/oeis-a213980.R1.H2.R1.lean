import OMAReductions.R_oeis_a213980_R1
import Mathlib

open ArithmeticFunction OMA.S_oeis_a213980

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a213980_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 → ∃ K : ℕ, ∀ i : ℕ, cardFactors (f^[i] n) ≤ K
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 → ∃ K : ℕ, ∀ i : ℕ, cardFactors (f^[i] n) ≤ K
theorem main : H1 → H2 → OMA.R_oeis_a213980_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 2
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a213980_R1_H2_R1
