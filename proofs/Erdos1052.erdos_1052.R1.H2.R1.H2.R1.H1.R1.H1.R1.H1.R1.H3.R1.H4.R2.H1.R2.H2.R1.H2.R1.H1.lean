import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R2_H2_R1_H2_R1

/-! Contradiction proof for Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R2.H2.R1.H2.R1.H1: ['IN_S_BND(w≤600<2626)']. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro w _ hhi
  refine ⟨0, ?_⟩
  intro _ _ _ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlb _ _ _ _ _ _ _ _ _ _ _ _ hmemS _ _ _
  exact absurd (Nat.le_trans (hlb w hmemS) hhi) (by decide)
