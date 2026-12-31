import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @doncan-orozco

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro V _ G c w hV
  exact (hV ⟨w 0⟩).elim
