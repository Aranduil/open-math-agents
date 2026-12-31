import OMAReductions.R_Erdos120_erdos_120_R1_H2_R2_H1_R1_H2_R1

-- Step Erdos120.erdos_120.R1.H2.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos120.erdos_120.R1.H2.R2.H1.R1.H2.R1
-- Credit: @doncan-orozco
-- A strictly antitone sequence is injective, contradicting the hypothesis.

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1_H2_R1.H2 :=
  fun _ hni hsa => absurd hsa.injective hni
