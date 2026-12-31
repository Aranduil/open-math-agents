import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R2_H1_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H1.R2.H1.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro V _ G hempty _ _ _ hsmall
  have hp := hsmall ∅ (by simp)
  exact (hempty (Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hp))).elim
