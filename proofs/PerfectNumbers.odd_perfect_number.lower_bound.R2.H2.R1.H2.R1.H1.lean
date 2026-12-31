import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1
import Mathlib
-- Step PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1.H2.R1
-- Credit: @yidakra
-- No odd n ≤ 300 equals the sum of its proper divisors (kernel computation), so Perfect n is impossible.
lemma OMA.key : ∀ n : ℕ, n < 301 → n % 2 = 1 → ¬ (∑ i ∈ Nat.properDivisors n, i = n) := by decide +kernel
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1.H1 := by
  intro n q k m h1 h2 h3
  exact absurd h3.1 (OMA.key n (by omega) (Nat.odd_iff.1 h2))
