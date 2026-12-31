import OMAReductions.R_mo_370047_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_mo_370047_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x q α s hlo hhi hodd _ hsquare hq _ _ _ hfactor _ heq
  -- A prime occurring exactly once in the divisor sum must equal q.
  have unique {n : ℕ} (hn : sigma 1 (x ^ 2) = n) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : p = q := by
    rw [← hn, hfactor] at hd hs
    rcases hp.dvd_mul.mp hd with h | h
    · exact Nat.prime_eq_prime_of_dvd_pow hp hq h
    · exact (hs (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _)).elim
  -- For a prime divisor sum n, the next sum is only 1 + n.
  have small {n : ℕ} (hn : sigma 1 (x ^ 2) = n) (hp : n.Prime)
      (hlt : 1 + n < 2 * x * x) : False := by
    have hx : x ≤ sigma 1 x := by
      rw [sigma_one_apply]
      exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl x, by omega⟩)
    have hn' : sigma 1 n = 1 + n := by
      simpa [sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hp)
    rw [hn, hn'] at heq
    exact (hlt.trans_le (Nat.mul_le_mul_left (2 * x) hx)).ne heq
  obtain ⟨k, rfl⟩ := hsquare
  have hklo : 25 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul (show k ≤ 24 by omega) (show k ≤ 24 by omega)
    omega
  have hkhi : k ≤ 34 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hodd).1
  have cases : k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · have hn : sigma 1 ((25 * 25) ^ 2) = 488281 := by
      rw [show (25 * 25 : ℕ) ^ 2 = 5 ^ 8 by decide,
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
      norm_num [sum_range_succ]
    have h19 := unique hn 19 (by norm_num) (by decide) (by decide)
    have h31 := unique hn 31 (by norm_num) (by decide) (by decide)
    omega
  · have hn : sigma 1 ((27 * 27) ^ 2) = 797161 := by
      rw [show (27 * 27 : ℕ) ^ 2 = 3 ^ 12 by decide,
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
      norm_num [sum_range_succ]
    exact small hn (by norm_num) (by decide)
  · have hn : sigma 1 ((29 * 29) ^ 2) = 732541 := by
      rw [show (29 * 29 : ℕ) ^ 2 = 29 ^ 4 by decide,
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
      norm_num [sum_range_succ]
    exact small hn (by norm_num) (by decide)
  · have hn : sigma 1 ((31 * 31) ^ 2) = 954305 := by
      rw [show (31 * 31 : ℕ) ^ 2 = 31 ^ 4 by decide,
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
      norm_num [sum_range_succ]
    have h5 := unique hn 5 (by norm_num) (by decide) (by decide)
    have h11 := unique hn 11 (by norm_num) (by decide) (by decide)
    omega
  · have hn : sigma 1 ((33 * 33) ^ 2) = 1948705 := by
      rw [show (33 * 33 : ℕ) ^ 2 = 3 ^ 4 * 11 ^ 4 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (11 ^ 4)),
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3),
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
      norm_num [sum_range_succ]
    have h5 := unique hn 5 (by norm_num) (by decide) (by decide)
    have h3221 := unique hn 3221 (by norm_num) (by decide) (by decide)
    omega
