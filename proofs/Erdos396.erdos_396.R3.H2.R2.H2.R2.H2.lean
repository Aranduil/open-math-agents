import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos396.erdos_396.R1.H2.R2.H2.R3.H1.

/-! Previous proof credited @harrisonsmoove; shortened by @P46V using Codex.
Nat.add_div identifies each carry with the correction to the quotient. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  simp [two_mul, Nat.add_div (pow_pos hp.pos j)]
