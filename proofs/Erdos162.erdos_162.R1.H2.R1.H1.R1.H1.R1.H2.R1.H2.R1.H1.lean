import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro b h0 h1
  exact absurd h0 h1
