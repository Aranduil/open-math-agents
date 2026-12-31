import OMAReductions.R_Erdos70_erdos_70_R2_H2_R2_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12d01f9d527b8eb39b9e3f4009b32ad028fa5b06/reductions/Erdos70.erdos_70.R2.H2.R2.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro β _ h
  exact False.elim (h ⟨β⟩)
