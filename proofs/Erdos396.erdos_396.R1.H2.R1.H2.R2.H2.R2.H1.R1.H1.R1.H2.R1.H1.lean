import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro p n j hp hj hc
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj, by omega⟩, by omega⟩⟩
