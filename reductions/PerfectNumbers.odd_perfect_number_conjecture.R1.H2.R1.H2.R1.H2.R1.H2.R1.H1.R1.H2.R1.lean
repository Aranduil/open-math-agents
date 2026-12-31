import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card → Nat.minFac n ≠ 5

def H2 : Prop := ∀ n : ℕ, 325 < n → Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card → Nat.minFac n ≠ 5

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
