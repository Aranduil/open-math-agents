import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @s618392
-- Adapted from the merged proof of the band 300 < n ≤ 600 (PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1.H2.R1.H2.R1.H1):
-- with n ≤ 1200 the exponent k is still 1, and now m ≤ 15.

open ArithmeticFunction in
private lemma no_odd_perfect_euler (n q k m : ℕ) (hlo : 600 < n) (hhi : n ≤ 1200)
    (hodd : Odd n) (hperf : Nat.Perfect n) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hk4 : k % 4 = 1) (hndvd : ¬ q ∣ m) (hn : n = q ^ k * m ^ 2) : False := by
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hn; omega
    · exact hm
  have hk1 : k = 1 := by
    by_contra hk
    have hk5 : 5 ≤ k := by omega
    have hpow : 5 ^ 5 ≤ q ^ k :=
      le_trans (Nat.pow_le_pow_right (by omega) hk5) (Nat.pow_le_pow_left hq5 k)
    have hle : q ^ k ≤ q ^ k * m ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  subst hk1
  simp only [pow_one] at hn
  have hm_odd : m % 2 = 1 := by
    obtain ⟨t, ht⟩ := hodd
    have h2 : m % 2 ≠ 0 := by
      intro h0
      have hd : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
      have hd2 : 2 ∣ q * m ^ 2 := dvd_mul_of_dvd_right (dvd_pow hd (by omega)) q
      omega
    omega
  have hm_le : m ≤ 15 := by
    by_contra h
    have hm16 : 16 ≤ m := by omega
    have : 5 * 16 ^ 2 ≤ q * m ^ 2 := Nat.mul_le_mul hq5 (Nat.pow_le_pow_left hm16 2)
    omega
  have hcop : Nat.Coprime q (m ^ 2) := (hq.coprime_iff_not_dvd.mpr hndvd).pow_right 2
  have hsig_n : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega : 0 < n)).mp hperf
  have hsig_q : sigma 1 q = q + 1 := by
    rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm]
    omega
  have hsig_mul : sigma 1 n = (q + 1) * sigma 1 (m ^ 2) := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_q]
  have h_eq : (q + 1) * sigma 1 (m ^ 2) = 2 * (q * m ^ 2) := by
    rw [← hsig_mul, hsig_n, hn]
  have hm_cases : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hs : sigma 1 (1 ^ 2) = 1 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (3 ^ 2) = 13 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (5 ^ 2) = 31 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (7 ^ 2) = 57 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (9 ^ 2) = 121 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (11 ^ 2) = 133 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (13 ^ 2) = 183 := by decide
    rw [hs] at h_eq; omega
  · have hs : sigma 1 (15 ^ 2) = 403 := by decide
    rw [hs] at h_eq; omega

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n q k m hlo hhi hodd hperf _ hq hq4 hk4 hndvd hn
  exact False.elim (no_odd_perfect_euler n q k m hlo hhi hodd hperf hq hq4 hk4 hndvd hn)
