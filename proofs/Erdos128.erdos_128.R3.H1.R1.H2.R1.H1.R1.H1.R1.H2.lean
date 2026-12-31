import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0df3116b49f21a82d3c6fcce1b9788663abe5086/reductions/Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R1.H1.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro V _ G empty n _ _ _ noCycle
  exact (noCycle ⟨fun _ => 0, fun u => (empty ⟨u⟩).elim⟩).elim
