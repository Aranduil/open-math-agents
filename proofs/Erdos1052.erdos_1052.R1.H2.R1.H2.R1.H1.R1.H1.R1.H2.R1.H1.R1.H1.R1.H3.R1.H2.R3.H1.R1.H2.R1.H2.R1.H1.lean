import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1_H2_R1

private lemma contra4 {b : ℕ} (h1 : b ≤ 1200) (h2 : 25000 ≤ b) : False := by omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 :=
  fun b _ _ hb =>
    ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h25000 _ _ _ _ _ _ _ _ _ _ hbS =>
      False.elim (contra4 hb (h25000 b hbS))⟩
