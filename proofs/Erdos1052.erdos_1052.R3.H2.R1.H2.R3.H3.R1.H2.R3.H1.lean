import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R3

-- Credit: @AaronAugust2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p e hp h2 h
  have := hp.eq_one_or_self_of_dvd 2
  have : (1 + p ^ e) % 4 = 2 := by
    obtain h' | h' : p % 4 = 1 ∨ p % 4 = 3 := by omega
    all_goals obtain ⟨k, rfl⟩ | h := h <;> simp [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod, h'] at *
  have := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (n := 1 + p ^ e) (by omega)
  have := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) (n := 1 + p ^ e) (by omega)
  omega
