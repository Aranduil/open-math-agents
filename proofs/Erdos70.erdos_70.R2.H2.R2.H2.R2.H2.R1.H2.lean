import OMAReductions.R_Erdos70_erdos_70_R2_H2_R2_H2_R2_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ff8c5650fddc97d5133663d4a56c103a149b02/reductions/Erdos70.erdos_70.R2.H2.R2.H2.R2.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro β _ h
  exact False.elim (h ⟨β⟩)
