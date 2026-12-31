import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro n k _ hn _ hk hkn
  have h2 : 2 ≤ k := le_trans (Nat.le_self_pow (by decide : 38 ≠ 0) 2) hk
  have hpow : 2 ^ 12 ≤ k ^ 12 := Nat.pow_le_pow_left h2 12
  exact False.elim ((by decide : ¬ 2 ^ 12 < 300) (lt_of_le_of_lt hpow (lt_of_lt_of_le hkn hn)))
