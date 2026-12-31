import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1_H2_R1

-- Step BingBorsuk.bing_borsuk_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/BingBorsuk.bing_borsuk_conjecture.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
