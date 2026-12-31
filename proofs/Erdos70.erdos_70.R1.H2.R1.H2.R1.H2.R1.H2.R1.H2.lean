import OMAReductions.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a705e252a8b89df0d319939622936b58c0fbb169/reductions/Erdos70.erdos_70.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro β k empty
  exact (empty ⟨β⟩).elim
