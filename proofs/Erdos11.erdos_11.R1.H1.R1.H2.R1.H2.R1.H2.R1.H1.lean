import OMAReductions.R_Erdos11_erdos_11_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos11.erdos_11.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- The two parity hypotheses contradict each other.

theorem OMA.solution : OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ h1 h2 => absurd h1 h2
