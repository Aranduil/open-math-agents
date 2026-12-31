import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/408802

theorem OMA.solution : OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro w X p hinj _ hp hperiod
  have he := hinj (hperiod 0)
  omega
