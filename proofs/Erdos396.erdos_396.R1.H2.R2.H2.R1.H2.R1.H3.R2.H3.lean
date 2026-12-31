import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2

-- Credit (first proof): @mattdorman
-- p^j divides n + 1, so n % p^j = p^j - 1 (Nat.mod_eq_sub_iff) and p^j >= 2.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2.H3 := by
  intro n p L hp _ h j hj
  simp at hj
  have := hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
  rw [(Nat.mod_eq_sub_iff one_pos (by omega)).2 ((pow_dvd_pow p hj.2).trans h)]
  omega
