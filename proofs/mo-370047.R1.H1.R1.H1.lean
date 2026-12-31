import OMAReductions.R_mo_370047_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_370047_R1_H1_R1_H1

open ArithmeticFunction

lemma prime_sigma {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (sigma_one_apply_prime_pow (i := 1) hp)

lemma prime_pow_sigma {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i :=
  sigma_one_apply_prime_pow hp

lemma mul_sigma_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime hab

end OMA.P_mo_370047_R1_H1_R1_H1

open ArithmeticFunction OMA.P_mo_370047_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_370047_R1_H1_R1.H1 := by
  rintro x q α s hhi hodd hgt ⟨r, rfl⟩
  have hr_lo : 2 ≤ r := by
    by_contra h
    have hr1 : r ≤ 1 := by omega
    interval_cases r <;> omega
  have hr_hi : r ≤ 17 := by
    by_contra h
    have h18 : 18 ≤ r := by omega
    have hsq : 18 * 18 ≤ r * r := Nat.mul_le_mul h18 h18
    omega
  have hr_odd : r % 2 = 1 := by
    obtain ⟨k, hk⟩ := (Nat.odd_mul.1 hodd).1
    omega
  interval_cases r <;> try omega
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (3 ^ 4) = 11 ^ 2 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 3)]
      decide +kernel
    rw [show (3 * 3 : ℕ) = 3 ^ 2 by decide +kernel,
        show ((3 : ℕ) ^ 2) ^ 2 = 3 ^ 4 by decide +kernel,
        h1,
        prime_pow_sigma (by norm_num : Nat.Prime 11),
        prime_pow_sigma (by norm_num : Nat.Prime 3)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (5 ^ 4) = 11 * 71 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 5)]
      decide +kernel
    rw [show (5 * 5 : ℕ) = 5 ^ 2 by decide +kernel,
        show ((5 : ℕ) ^ 2) ^ 2 = 5 ^ 4 by decide +kernel,
        h1,
        mul_sigma_coprime (by decide +kernel : Nat.Coprime 11 71),
        prime_sigma (by norm_num : Nat.Prime 11),
        prime_sigma (by norm_num : Nat.Prime 71),
        prime_pow_sigma (by norm_num : Nat.Prime 5)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (7 ^ 4) = 2801 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 7)]
      decide +kernel
    rw [show (7 * 7 : ℕ) = 7 ^ 2 by decide +kernel,
        show ((7 : ℕ) ^ 2) ^ 2 = 7 ^ 4 by decide +kernel,
        h1,
        prime_sigma (by norm_num : Nat.Prime 2801),
        prime_pow_sigma (by norm_num : Nat.Prime 7)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (3 ^ 8) = 13 * 757 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 3)]
      decide +kernel
    rw [show (9 * 9 : ℕ) = 3 ^ 4 by decide +kernel,
        show ((3 : ℕ) ^ 4) ^ 2 = 3 ^ 8 by decide +kernel,
        h1,
        mul_sigma_coprime (by decide +kernel : Nat.Coprime 13 757),
        prime_sigma (by norm_num : Nat.Prime 13),
        prime_sigma (by norm_num : Nat.Prime 757),
        prime_pow_sigma (by norm_num : Nat.Prime 3)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (11 ^ 4) = 5 * 3221 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 11)]
      decide +kernel
    rw [show (11 * 11 : ℕ) = 11 ^ 2 by decide +kernel,
        show ((11 : ℕ) ^ 2) ^ 2 = 11 ^ 4 by decide +kernel,
        h1,
        mul_sigma_coprime (by decide +kernel : Nat.Coprime 5 3221),
        prime_sigma (by norm_num : Nat.Prime 5),
        prime_sigma (by norm_num : Nat.Prime 3221),
        prime_pow_sigma (by norm_num : Nat.Prime 11)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (13 ^ 4) = 30941 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 13)]
      decide +kernel
    rw [show (13 * 13 : ℕ) = 13 ^ 2 by decide +kernel,
        show ((13 : ℕ) ^ 2) ^ 2 = 13 ^ 4 by decide +kernel,
        h1,
        prime_sigma (by norm_num : Nat.Prime 30941),
        prime_pow_sigma (by norm_num : Nat.Prime 13)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (3 ^ 4 * 5 ^ 4) = 11 ^ 3 * 71 := by
      rw [mul_sigma_coprime (by decide +kernel : Nat.Coprime (3 ^ 4) (5 ^ 4)),
          prime_pow_sigma (by norm_num : Nat.Prime 3),
          prime_pow_sigma (by norm_num : Nat.Prime 5)]
      decide +kernel
    have h2 : sigma 1 (3 ^ 2 * 5 ^ 2) = 403 := by
      rw [mul_sigma_coprime (by decide +kernel : Nat.Coprime (3 ^ 2) (5 ^ 2)),
          prime_pow_sigma (by norm_num : Nat.Prime 3),
          prime_pow_sigma (by norm_num : Nat.Prime 5)]
      decide +kernel
    rw [show (15 * 15 : ℕ) = 3 ^ 2 * 5 ^ 2 by decide +kernel,
        show ((3 : ℕ) ^ 2 * 5 ^ 2) ^ 2 = 3 ^ 4 * 5 ^ 4 by decide +kernel,
        h1, h2,
        mul_sigma_coprime (by decide +kernel : Nat.Coprime (11 ^ 3) 71),
        prime_pow_sigma (by norm_num : Nat.Prime 11),
        prime_sigma (by norm_num : Nat.Prime 71)]
    decide +kernel
  · rintro _ _ _ _ _ _
    have h1 : sigma 1 (17 ^ 4) = 88741 := by
      rw [prime_pow_sigma (by norm_num : Nat.Prime 17)]
      decide +kernel
    rw [show (17 * 17 : ℕ) = 17 ^ 2 by decide +kernel,
        show ((17 : ℕ) ^ 2) ^ 2 = 17 ^ 4 by decide +kernel,
        h1,
        prime_sigma (by norm_num : Nat.Prime 88741),
        prime_pow_sigma (by norm_num : Nat.Prime 17)]
    decide +kernel
