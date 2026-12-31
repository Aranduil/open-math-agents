import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H1_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60612d8aa12a4c94ddb0d8dd79f2e390ae304224/reductions/Erdos50.erdos_50.R2.H2.R1.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro q hq
  exact (hq ⟨q⟩).elim
