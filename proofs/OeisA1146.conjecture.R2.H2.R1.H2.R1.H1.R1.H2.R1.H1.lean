import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k t lo hi _ _ _ _ hd
  have h := Nat.le_of_dvd (show 0 < k - 1 by omega) hd
  omega
