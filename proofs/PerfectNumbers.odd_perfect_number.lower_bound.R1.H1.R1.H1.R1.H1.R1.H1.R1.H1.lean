import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n e m hn ho _ _ he hpos _ hsum _
  have hodd := Nat.odd_iff.mp ho
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, mul_zero] at he
    omega
  have hpow : 3 ^ e ≤ n := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ hm
  have hbound : e ≤ 5 := by
    by_contra! h
    have h6 := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ e by omega)
    omega
  -- Odd exponents force 4 ∣ 2*n, and e = 4 leaves only 1 ≤ m ≤ 3.
  rw [he, ← mul_assoc] at hsum
  interval_cases e <;> norm_num [Finset.sum_range_succ] at he hsum <;> try omega
  -- Only e = 2 remains. Then 13 ∣ 18*m and m is odd with m ≤ 33.
  have hd : 13 ∣ m := by
    apply (show Nat.Coprime 13 18 by decide).dvd_of_dvd_mul_left
    rw [← hsum]
    exact dvd_mul_right _ _
  have hm13 : m = 13 := by omega
  subst m
  rw [(show Nat.Prime 13 by decide).sum_divisors] at hsum
  omega
