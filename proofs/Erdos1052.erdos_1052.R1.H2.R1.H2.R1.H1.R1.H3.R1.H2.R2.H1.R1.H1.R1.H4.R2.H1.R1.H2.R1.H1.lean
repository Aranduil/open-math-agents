import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2_H1_R1_H2_R1.H1 := by
  intro r s _ hr
  refine ⟨0, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6000
  exact absurd (Nat.le_trans h6000 hr) (by decide)
