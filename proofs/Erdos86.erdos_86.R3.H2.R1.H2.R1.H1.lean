import OMAReductions.R_Erdos86_erdos_86_R3_H2_R1_H2_R1

-- Step Erdos86.erdos_86.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos86.erdos_86.R3.H2.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R1.H1 := by
  intro δ hneg hpos
  exact False.elim (lt_asymm hneg hpos)
