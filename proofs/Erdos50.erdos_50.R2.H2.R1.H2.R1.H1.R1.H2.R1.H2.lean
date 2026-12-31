import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @charlesbreeze
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405757
-- Credit: @adavidzh (parent reduction)
namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1
theorem leaf : H2 := by
  intro q h
  exact (h ⟨0⟩).elim
end OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1
theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1_H2_R1.leaf
