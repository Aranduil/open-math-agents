import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H1 := by
  intro n p j hp hj hc
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj, by omega⟩, by
    linarith [Nat.div_add_mod n (p ^ j), (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).1 hc]⟩⟩
