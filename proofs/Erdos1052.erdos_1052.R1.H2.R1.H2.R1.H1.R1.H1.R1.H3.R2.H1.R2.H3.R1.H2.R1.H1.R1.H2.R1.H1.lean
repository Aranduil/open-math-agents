import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H3.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou

private lemma not_le_600_of_2626_le {r : ℕ} (h1 : r ≤ 600) (h2 : 2626 ≤ r) : False := by
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r _ hr _
  refine ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrS _ _ _ _ _ _ _ _ _ _ _ hz _ => ?_⟩
  exact False.elim (not_le_600_of_2626_le hr (hz r hrS))
