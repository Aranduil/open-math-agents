import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R3.H2.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R3.H2.R1.H2.R2.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- The hypotheses ε < 0 and 0 < ε contradict each other.

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1_H2_R1.H1 :=
  fun _ h1 h2 => absurd h2 (not_lt.mpr h1.le)
