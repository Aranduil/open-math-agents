import OMAReductions.R_Erdos128_erdos_128_R3_H1_R2_H2_R1

-- Step Erdos128.erdos_128.R3.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R3.H1.R2.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R2_H2_R1.H2 := by
  intro V _ _ G _ c empty _ _ _ _ _ _ _ _ small
  obtain ⟨z, _⟩ := small
  exact (empty ⟨z⟩).elim
