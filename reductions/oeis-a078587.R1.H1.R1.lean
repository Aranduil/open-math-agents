import OMAReductions.R_oeis_a078587_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a078587_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n
theorem main : H1 → H2 → OMA.R_oeis_a078587_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 4
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a078587_R1_H1_R1
