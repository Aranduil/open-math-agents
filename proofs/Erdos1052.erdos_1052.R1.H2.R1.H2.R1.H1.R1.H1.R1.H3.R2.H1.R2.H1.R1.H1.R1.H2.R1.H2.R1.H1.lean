import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-! Contradiction proof for Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1: s ≤ 600 vs 2626 ≤ s. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro s _ hhi _ _ hlo _
  refine ⟨0, ?_⟩
  exact absurd (Nat.le_trans hlo hhi) (by decide)
