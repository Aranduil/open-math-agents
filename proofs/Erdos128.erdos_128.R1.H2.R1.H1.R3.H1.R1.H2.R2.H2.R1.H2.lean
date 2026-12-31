import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H2_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H2_R1.H2 := by
  intro V _ G empty _ lo hi
  have zero : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp empty)
  simp [zero] at lo hi
  omega
