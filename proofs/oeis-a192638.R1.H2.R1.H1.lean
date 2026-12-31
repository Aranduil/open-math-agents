import OMAReductions.R_oeis_a192638_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a192638_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a192638_R1_H2_R1.H1
  intro N _ hN
  exact ⟨319, by omega, by norm_num, by norm_num⟩
