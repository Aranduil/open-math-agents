import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos396.erdos_396.R3.H2.R1.H1.

-- Credit: @DPS0340 for the original proof.
-- Since n + 1 divides the central binomial coefficient, Kummer counts at least L carries.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3.H2 := by
  intro p n L hp _ hd
  have h := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (hd.trans (Nat.succ_dvd_centralBinom n))
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_of_le (Nat.log_le_self p (n+n)))] using h
