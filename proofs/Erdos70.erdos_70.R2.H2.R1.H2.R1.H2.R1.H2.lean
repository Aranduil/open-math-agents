import OMAReductions.R_Erdos70_erdos_70_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos70.erdos_70.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos70.erdos_70.R2.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro β n empty
  exact (empty ⟨β⟩).elim
