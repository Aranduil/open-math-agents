import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro m _ hm hodd _ _ _ h12 _
  have hpos : 0 < m := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hle : 5 ^ 12 ≤ m :=
    Nat.le_of_dvd hpos (dvd_trans (Nat.pow_dvd_pow 5 h12) (Nat.ordProj_dvd m 5))
  have hbig : 300 < 5 ^ 12 := by decide
  omega
