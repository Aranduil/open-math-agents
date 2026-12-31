import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2_H3_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R2.H3.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R2.H3.R1
-- Credit: @doncan-orozco
-- An empty vertex type has 0 vertices, which contradicts 11 ≤ Fintype.card V.

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2_H3_R1.H2 := by
  intro V _ G hV _ h11
  have : IsEmpty V := not_nonempty_iff.mp hV
  rw [Fintype.card_eq_zero] at h11
  omega
