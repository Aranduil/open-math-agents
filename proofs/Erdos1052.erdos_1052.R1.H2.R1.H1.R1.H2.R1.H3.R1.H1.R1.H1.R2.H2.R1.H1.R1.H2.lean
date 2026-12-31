import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro E _ hE
  refine ⟨0, fun n t _ _ hgt _ hd _ _ _ _ _ _ hle => ?_⟩
  exfalso
  have he1 : n.factorization 5 % 6 = 1 := hd _ dvd_rfl
  have hcases : n.factorization 5 = 289 ∨ n.factorization 5 = 295 := by omega
  rcases hcases with h | h
  · have h17 := hd 17 (h ▸ ⟨17, rfl⟩)
    omega
  · have h5 := hd 5 (h ▸ ⟨59, rfl⟩)
    omega
