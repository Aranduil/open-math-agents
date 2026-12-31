import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H2.R2.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d61d4bfd1fc8a19c24c26d0e51f23126732d81a0/reductions/Erdos128.erdos_128.R1.H2.R1.H2.R2.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro V _ G hV _ _ _ hcycle
  obtain ⟨a, _⟩ := hcycle
  exact (hV ⟨a⟩).elim
