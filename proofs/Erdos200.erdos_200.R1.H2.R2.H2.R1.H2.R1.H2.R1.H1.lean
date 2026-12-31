import OMAReductions.R_Erdos200_erdos_200_R1_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ h0 h1 => False.elim (h1 h0)
