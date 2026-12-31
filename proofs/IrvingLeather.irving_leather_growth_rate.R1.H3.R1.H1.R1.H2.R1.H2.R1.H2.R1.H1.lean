import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  exact absurd h1 h2
