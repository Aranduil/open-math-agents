import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1

private lemma contra5 {r : ℕ} (h1 : r ≤ 1200) (h2 : 6000 ≤ r) : False := by omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1.H1 :=
  fun _ _ _ hr =>
    ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr6000 =>
      False.elim (contra5 hr hr6000)⟩
