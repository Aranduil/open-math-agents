import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod fun _ _ => by positivity, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_le_sum fun p _ => by split_ifs with h; exacts [Nat.prime_three.factorization_pos_of_dvd (by positivity) ((by omega : 3 ∣ 1 + p).trans (by simpa using h.2.nat_add_dvd_pow_add_pow 1 p)), bot_le]
