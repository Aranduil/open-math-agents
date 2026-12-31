import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H3 := by
  intro a ha
  have h : Odd (2 ^ a + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (add_comm 1 (2 ^ a) ▸ h.not_two_dvd_nat), h⟩
