import OMAReductions.R_Catalan_pillais_conjecture_R3_H1_R1_H1_R1_H1_R1_H2_R1

-- Step Catalan.pillais_conjecture.R3.H1.R1.H1.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 h0 h1
  exfalso
  omega
