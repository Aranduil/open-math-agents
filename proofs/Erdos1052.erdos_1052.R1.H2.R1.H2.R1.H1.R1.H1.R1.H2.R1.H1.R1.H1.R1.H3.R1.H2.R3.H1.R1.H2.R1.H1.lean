import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro b r _ hb
  refine ⟨0, ?_⟩
  intro n _ _ S
  intro _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ h25000
  intro _ _ _ _ _ _ _ _ _ _ hbS
  have impossible : ¬ 25000 ≤ 600 := by decide
  exact (impossible (Nat.le_trans (h25000 b hbS) hb)).elim
