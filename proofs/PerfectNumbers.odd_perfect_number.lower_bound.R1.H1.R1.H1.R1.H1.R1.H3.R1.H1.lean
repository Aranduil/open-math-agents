import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1: no odd n <= 300 is perfect: the kernel checks that the proper divisor sum of each odd n < 301 differs from n.

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1
  intro n e m hn hodd hp _ _ _ _ _ _
  have key : ∀ n < 301, Odd n → ∑ i ∈ Nat.properDivisors n, i ≠ n := by decide +kernel
  exact key n (by omega) hodd hp.1
