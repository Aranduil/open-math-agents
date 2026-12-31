import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1.H1
  intros
  exfalso
  first | omega | linarith
