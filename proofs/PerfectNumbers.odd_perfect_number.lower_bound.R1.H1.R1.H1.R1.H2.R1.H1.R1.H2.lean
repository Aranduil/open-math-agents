import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @s618392
-- Vacuous: no odd n in (150, 300] is perfect (sum of proper divisors ≠ n), checked by the kernel.

set_option maxHeartbeats 0 in
theorem OMA.OPNLower300.check :
    ∀ n : ℕ, n < 301 → 150 < n → n % 2 = 1 → ∑ d ∈ n.properDivisors, d ≠ n := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n h1 h2 ho hp
  exact absurd hp.1 (OMA.OPNLower300.check n (by omega) h1 (Nat.odd_iff.mp ho))
