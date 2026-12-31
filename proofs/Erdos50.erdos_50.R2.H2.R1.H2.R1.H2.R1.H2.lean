import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos50.erdos_50.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos50.erdos_50.R2.H2.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro q h
  exact absurd ⟨q⟩ h
