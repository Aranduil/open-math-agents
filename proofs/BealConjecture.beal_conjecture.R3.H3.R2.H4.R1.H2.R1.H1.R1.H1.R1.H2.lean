import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro u v r s t _ hu _ hvu _ _ hr _ _ _ hpow hs
  have h1 : 3 ^ 11 ≤ s ^ 11 := Nat.pow_le_pow_left hs 11
  have h2 : s ^ 11 ≤ s ^ r := Nat.pow_le_pow_right (by omega) hr
  omega
