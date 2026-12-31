import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H1_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/531ea99f639e268c5f6303278346cc9773c1d5a7/reductions/Erdos128.erdos_128.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2_H1_R1.H2 := by
  intro V _ G H hempty _ hshort _ _ _
  exact (hshort fun v => (hempty ⟨v⟩).elim).elim
