import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a057368.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @s618392

-- n < x < (n + 1) ^ 2 coprime to n! is prime; the kernel finds b < 71 for each n.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b _ _
  have H : ∀ i < 300, ∃ b < 71, 1 ≤ b ∧ b * b < 2 * (i + 5151) + 1 ∧
      ((i + 5151) ^ 2 + b ^ 2).Coprime (i + 5151).factorial := by
    decide +kernel
  obtain ⟨b, l, c, d, e⟩ := H (n - 5151) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at d e
  refine ⟨b, c, by omega, by_contra fun g => ?_⟩
  have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (by nlinarith)).1 e) 2
  have := Nat.minFac_sq_le_self (by positivity) g
  nlinarith
