import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2.H1 := by
  intro p hp h3 h a hd
  have e := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  rw [h, mul_one] at e
  rcases Nat.even_or_odd ((1 + p).factorization 2) with ⟨m, hm⟩ | ho
  · have := Nat.pow_mod 4 m 3
    rw [hm, ← two_mul, pow_mul] at e
    norm_num at this e
    omega
  have := Fact.mk (by have := hp.two_le; omega : 2 < p)
  have h1 : (2 : ZMod p) ^ (1 + p).factorization 2 = 1 := by simpa using congrArg (Nat.cast : ℕ → ZMod p) e
  have h2 : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hd)
  exact ZMod.neg_one_ne_one (by rw [← ho.neg_one_pow (α := ZMod p), ← h2, ← pow_mul, mul_comm, pow_mul, h1, one_pow])
