import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m hm hodd _ _ _ hfac _
  have hm0 : 0 < m := by rcases hodd with ⟨k, rfl⟩; omega
  have hle : 7 ^ 4 ≤ m := Nat.le_of_dvd hm0 ((Nat.pow_dvd_pow 7 hfac).trans (Nat.ordProj_dvd m 7))
  omega
