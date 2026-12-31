import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos238.erdos_238.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos238.erdos_238.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A b heven hne
  exact False.elim (hne heven)
