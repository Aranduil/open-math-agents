import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro V _ G empty n _ _ _ noCycle
  exact (noCycle ⟨fun _ => 0, fun u => (empty ⟨u⟩).elim⟩).elim
