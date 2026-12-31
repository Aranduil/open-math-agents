import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @doncan-orozco

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro V _ G hV h10
  exfalso
  rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)] at h10
  omega
