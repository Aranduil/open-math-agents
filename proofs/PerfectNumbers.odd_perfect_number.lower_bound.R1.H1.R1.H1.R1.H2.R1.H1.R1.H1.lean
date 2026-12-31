import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @s618392
-- Vacuous: no odd n ≤ 150 is perfect (sum of proper divisors ≠ n), checked by the kernel.

set_option maxHeartbeats 0 in
theorem OMA.OPNLower150.check :
    ∀ n : ℕ, n < 151 → n % 2 = 1 → ∑ d ∈ n.properDivisors, d ≠ n := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n h1 ho hp
  exact absurd hp.1 (OMA.OPNLower150.check n (by omega) (Nat.odd_iff.mp ho))
