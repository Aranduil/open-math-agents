import OMAReductions.R_OeisA230241_conjecture_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA230241_conjecture_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA230241_conjecture_R1_H2_R1_H2_R1.H1
  intro n _ _ hn
  subst hn
  unfold OeisA230241.a
  apply Finset.sum_pos'
  · intro i _
    exact Nat.zero_le _
  · refine ⟨7, Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    have : Nat.Prime 35963 := by norm_num
    rw [if_pos ⟨by norm_num, by norm_num, by norm_num⟩]
    norm_num
