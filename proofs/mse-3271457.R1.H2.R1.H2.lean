import OMAReductions.R_mse_3271457_R1_H2_R1

open OMA.S_mse_3271457

private theorem target_h2 :
    ∀ n : ℕ, 0 < n → (n = 2 ∨ n = 4) → (alternatingPrimePowerSum n).toNat.Prime := by
  intro n _ hn
  rcases hn with rfl | rfl
  · have hval : alternatingPrimePowerSum 2 = 23 := by
      simp [alternatingPrimePowerSum, Finset.sum_range_succ,
        Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    rw [hval]
    rw [show Int.toNat 23 = 23 by decide]
    norm_num
  · have hval : alternatingPrimePowerSum 4 = 820441 := by
      simp [alternatingPrimePowerSum, Finset.sum_range_succ,
        Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    rw [hval]
    rw [show Int.toNat 820441 = 820441 by decide]
    norm_num

theorem OMA.solution : OMA.R_mse_3271457_R1_H2_R1.H2 := target_h2
