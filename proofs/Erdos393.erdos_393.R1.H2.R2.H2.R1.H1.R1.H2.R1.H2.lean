import OMAReductions.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos393.erdos_393.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
