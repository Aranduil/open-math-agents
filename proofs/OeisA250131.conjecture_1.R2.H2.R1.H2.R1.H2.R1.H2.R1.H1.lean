import OMAReductions.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi _ hfac _
  have hle := Nat.minFac_le (show 0 < x by omega)
  omega
