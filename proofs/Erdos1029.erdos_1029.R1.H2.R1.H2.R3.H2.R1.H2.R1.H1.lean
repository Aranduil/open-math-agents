import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos1029.erdos_1029.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R3.H2.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro a heven hne
  exact False.elim (hne heven)
