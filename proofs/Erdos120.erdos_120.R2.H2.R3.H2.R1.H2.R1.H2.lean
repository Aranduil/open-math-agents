import OMAReductions.R_Erdos120_erdos_120_R2_H2_R3_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dfa14247d4b96a7467ebcdba35d075d1e8b244/reductions/Erdos120.erdos_120.R2.H2.R3.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro b hbad hanti
  exact (hbad hanti.injective).elim
