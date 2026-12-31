import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro V _ _ T _ K hne htree
  exact False.elim (hne htree.isConnected.nonempty)
