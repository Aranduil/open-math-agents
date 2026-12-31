import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1

-- Credit: @s618392
-- Finite check: for each odd k with 5 ≤ k ≤ 305 and 3 ∤ k, sigma(k^2) is computed
-- from multiplicativity and the prime-power formula, and the equation fails.

open scoped ArithmeticFunction.sigma

theorem ap_c5 : ¬ (1 + 3 * σ 1 (5 ^ 2) = 4 * 5 ^ 2) := by
  have h : σ 1 (5 ^ 2) = 31 := by
    rw [show (5 : ℕ) ^ 2 = 5 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c7 : ¬ (1 + 3 * σ 1 (7 ^ 2) = 4 * 7 ^ 2) := by
  have h : σ 1 (7 ^ 2) = 57 := by
    rw [show (7 : ℕ) ^ 2 = 7 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c11 : ¬ (1 + 3 * σ 1 (11 ^ 2) = 4 * 11 ^ 2) := by
  have h : σ 1 (11 ^ 2) = 133 := by
    rw [show (11 : ℕ) ^ 2 = 11 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c13 : ¬ (1 + 3 * σ 1 (13 ^ 2) = 4 * 13 ^ 2) := by
  have h : σ 1 (13 ^ 2) = 183 := by
    rw [show (13 : ℕ) ^ 2 = 13 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c17 : ¬ (1 + 3 * σ 1 (17 ^ 2) = 4 * 17 ^ 2) := by
  have h : σ 1 (17 ^ 2) = 307 := by
    rw [show (17 : ℕ) ^ 2 = 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c19 : ¬ (1 + 3 * σ 1 (19 ^ 2) = 4 * 19 ^ 2) := by
  have h : σ 1 (19 ^ 2) = 381 := by
    rw [show (19 : ℕ) ^ 2 = 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c23 : ¬ (1 + 3 * σ 1 (23 ^ 2) = 4 * 23 ^ 2) := by
  have h : σ 1 (23 ^ 2) = 553 := by
    rw [show (23 : ℕ) ^ 2 = 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c25 : ¬ (1 + 3 * σ 1 (25 ^ 2) = 4 * 25 ^ 2) := by
  have h : σ 1 (25 ^ 2) = 781 := by
    rw [show (25 : ℕ) ^ 2 = 5 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c29 : ¬ (1 + 3 * σ 1 (29 ^ 2) = 4 * 29 ^ 2) := by
  have h : σ 1 (29 ^ 2) = 871 := by
    rw [show (29 : ℕ) ^ 2 = 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c31 : ¬ (1 + 3 * σ 1 (31 ^ 2) = 4 * 31 ^ 2) := by
  have h : σ 1 (31 ^ 2) = 993 := by
    rw [show (31 : ℕ) ^ 2 = 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c35 : ¬ (1 + 3 * σ 1 (35 ^ 2) = 4 * 35 ^ 2) := by
  have h : σ 1 (35 ^ 2) = 1767 := by
    rw [show (35 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c37 : ¬ (1 + 3 * σ 1 (37 ^ 2) = 4 * 37 ^ 2) := by
  have h : σ 1 (37 ^ 2) = 1407 := by
    rw [show (37 : ℕ) ^ 2 = 37 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c41 : ¬ (1 + 3 * σ 1 (41 ^ 2) = 4 * 41 ^ 2) := by
  have h : σ 1 (41 ^ 2) = 1723 := by
    rw [show (41 : ℕ) ^ 2 = 41 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c43 : ¬ (1 + 3 * σ 1 (43 ^ 2) = 4 * 43 ^ 2) := by
  have h : σ 1 (43 ^ 2) = 1893 := by
    rw [show (43 : ℕ) ^ 2 = 43 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c47 : ¬ (1 + 3 * σ 1 (47 ^ 2) = 4 * 47 ^ 2) := by
  have h : σ 1 (47 ^ 2) = 2257 := by
    rw [show (47 : ℕ) ^ 2 = 47 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c49 : ¬ (1 + 3 * σ 1 (49 ^ 2) = 4 * 49 ^ 2) := by
  have h : σ 1 (49 ^ 2) = 2801 := by
    rw [show (49 : ℕ) ^ 2 = 7 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c53 : ¬ (1 + 3 * σ 1 (53 ^ 2) = 4 * 53 ^ 2) := by
  have h : σ 1 (53 ^ 2) = 2863 := by
    rw [show (53 : ℕ) ^ 2 = 53 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c55 : ¬ (1 + 3 * σ 1 (55 ^ 2) = 4 * 55 ^ 2) := by
  have h : σ 1 (55 ^ 2) = 4123 := by
    rw [show (55 : ℕ) ^ 2 = 5 ^ 2 * 11 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c59 : ¬ (1 + 3 * σ 1 (59 ^ 2) = 4 * 59 ^ 2) := by
  have h : σ 1 (59 ^ 2) = 3541 := by
    rw [show (59 : ℕ) ^ 2 = 59 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c61 : ¬ (1 + 3 * σ 1 (61 ^ 2) = 4 * 61 ^ 2) := by
  have h : σ 1 (61 ^ 2) = 3783 := by
    rw [show (61 : ℕ) ^ 2 = 61 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c65 : ¬ (1 + 3 * σ 1 (65 ^ 2) = 4 * 65 ^ 2) := by
  have h : σ 1 (65 ^ 2) = 5673 := by
    rw [show (65 : ℕ) ^ 2 = 5 ^ 2 * 13 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c67 : ¬ (1 + 3 * σ 1 (67 ^ 2) = 4 * 67 ^ 2) := by
  have h : σ 1 (67 ^ 2) = 4557 := by
    rw [show (67 : ℕ) ^ 2 = 67 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c71 : ¬ (1 + 3 * σ 1 (71 ^ 2) = 4 * 71 ^ 2) := by
  have h : σ 1 (71 ^ 2) = 5113 := by
    rw [show (71 : ℕ) ^ 2 = 71 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c73 : ¬ (1 + 3 * σ 1 (73 ^ 2) = 4 * 73 ^ 2) := by
  have h : σ 1 (73 ^ 2) = 5403 := by
    rw [show (73 : ℕ) ^ 2 = 73 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c77 : ¬ (1 + 3 * σ 1 (77 ^ 2) = 4 * 77 ^ 2) := by
  have h : σ 1 (77 ^ 2) = 7581 := by
    rw [show (77 : ℕ) ^ 2 = 7 ^ 2 * 11 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c79 : ¬ (1 + 3 * σ 1 (79 ^ 2) = 4 * 79 ^ 2) := by
  have h : σ 1 (79 ^ 2) = 6321 := by
    rw [show (79 : ℕ) ^ 2 = 79 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c83 : ¬ (1 + 3 * σ 1 (83 ^ 2) = 4 * 83 ^ 2) := by
  have h : σ 1 (83 ^ 2) = 6973 := by
    rw [show (83 : ℕ) ^ 2 = 83 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c85 : ¬ (1 + 3 * σ 1 (85 ^ 2) = 4 * 85 ^ 2) := by
  have h : σ 1 (85 ^ 2) = 9517 := by
    rw [show (85 : ℕ) ^ 2 = 5 ^ 2 * 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c89 : ¬ (1 + 3 * σ 1 (89 ^ 2) = 4 * 89 ^ 2) := by
  have h : σ 1 (89 ^ 2) = 8011 := by
    rw [show (89 : ℕ) ^ 2 = 89 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c91 : ¬ (1 + 3 * σ 1 (91 ^ 2) = 4 * 91 ^ 2) := by
  have h : σ 1 (91 ^ 2) = 10431 := by
    rw [show (91 : ℕ) ^ 2 = 7 ^ 2 * 13 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c95 : ¬ (1 + 3 * σ 1 (95 ^ 2) = 4 * 95 ^ 2) := by
  have h : σ 1 (95 ^ 2) = 11811 := by
    rw [show (95 : ℕ) ^ 2 = 5 ^ 2 * 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c97 : ¬ (1 + 3 * σ 1 (97 ^ 2) = 4 * 97 ^ 2) := by
  have h : σ 1 (97 ^ 2) = 9507 := by
    rw [show (97 : ℕ) ^ 2 = 97 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c101 : ¬ (1 + 3 * σ 1 (101 ^ 2) = 4 * 101 ^ 2) := by
  have h : σ 1 (101 ^ 2) = 10303 := by
    rw [show (101 : ℕ) ^ 2 = 101 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c103 : ¬ (1 + 3 * σ 1 (103 ^ 2) = 4 * 103 ^ 2) := by
  have h : σ 1 (103 ^ 2) = 10713 := by
    rw [show (103 : ℕ) ^ 2 = 103 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c107 : ¬ (1 + 3 * σ 1 (107 ^ 2) = 4 * 107 ^ 2) := by
  have h : σ 1 (107 ^ 2) = 11557 := by
    rw [show (107 : ℕ) ^ 2 = 107 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c109 : ¬ (1 + 3 * σ 1 (109 ^ 2) = 4 * 109 ^ 2) := by
  have h : σ 1 (109 ^ 2) = 11991 := by
    rw [show (109 : ℕ) ^ 2 = 109 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c113 : ¬ (1 + 3 * σ 1 (113 ^ 2) = 4 * 113 ^ 2) := by
  have h : σ 1 (113 ^ 2) = 12883 := by
    rw [show (113 : ℕ) ^ 2 = 113 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c115 : ¬ (1 + 3 * σ 1 (115 ^ 2) = 4 * 115 ^ 2) := by
  have h : σ 1 (115 ^ 2) = 17143 := by
    rw [show (115 : ℕ) ^ 2 = 5 ^ 2 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c119 : ¬ (1 + 3 * σ 1 (119 ^ 2) = 4 * 119 ^ 2) := by
  have h : σ 1 (119 ^ 2) = 17499 := by
    rw [show (119 : ℕ) ^ 2 = 7 ^ 2 * 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c121 : ¬ (1 + 3 * σ 1 (121 ^ 2) = 4 * 121 ^ 2) := by
  have h : σ 1 (121 ^ 2) = 16105 := by
    rw [show (121 : ℕ) ^ 2 = 11 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c125 : ¬ (1 + 3 * σ 1 (125 ^ 2) = 4 * 125 ^ 2) := by
  have h : σ 1 (125 ^ 2) = 19531 := by
    rw [show (125 : ℕ) ^ 2 = 5 ^ 6 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c127 : ¬ (1 + 3 * σ 1 (127 ^ 2) = 4 * 127 ^ 2) := by
  have h : σ 1 (127 ^ 2) = 16257 := by
    rw [show (127 : ℕ) ^ 2 = 127 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c131 : ¬ (1 + 3 * σ 1 (131 ^ 2) = 4 * 131 ^ 2) := by
  have h : σ 1 (131 ^ 2) = 17293 := by
    rw [show (131 : ℕ) ^ 2 = 131 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c133 : ¬ (1 + 3 * σ 1 (133 ^ 2) = 4 * 133 ^ 2) := by
  have h : σ 1 (133 ^ 2) = 21717 := by
    rw [show (133 : ℕ) ^ 2 = 7 ^ 2 * 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c137 : ¬ (1 + 3 * σ 1 (137 ^ 2) = 4 * 137 ^ 2) := by
  have h : σ 1 (137 ^ 2) = 18907 := by
    rw [show (137 : ℕ) ^ 2 = 137 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c139 : ¬ (1 + 3 * σ 1 (139 ^ 2) = 4 * 139 ^ 2) := by
  have h : σ 1 (139 ^ 2) = 19461 := by
    rw [show (139 : ℕ) ^ 2 = 139 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c143 : ¬ (1 + 3 * σ 1 (143 ^ 2) = 4 * 143 ^ 2) := by
  have h : σ 1 (143 ^ 2) = 24339 := by
    rw [show (143 : ℕ) ^ 2 = 11 ^ 2 * 13 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c145 : ¬ (1 + 3 * σ 1 (145 ^ 2) = 4 * 145 ^ 2) := by
  have h : σ 1 (145 ^ 2) = 27001 := by
    rw [show (145 : ℕ) ^ 2 = 5 ^ 2 * 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c149 : ¬ (1 + 3 * σ 1 (149 ^ 2) = 4 * 149 ^ 2) := by
  have h : σ 1 (149 ^ 2) = 22351 := by
    rw [show (149 : ℕ) ^ 2 = 149 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c151 : ¬ (1 + 3 * σ 1 (151 ^ 2) = 4 * 151 ^ 2) := by
  have h : σ 1 (151 ^ 2) = 22953 := by
    rw [show (151 : ℕ) ^ 2 = 151 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c155 : ¬ (1 + 3 * σ 1 (155 ^ 2) = 4 * 155 ^ 2) := by
  have h : σ 1 (155 ^ 2) = 30783 := by
    rw [show (155 : ℕ) ^ 2 = 5 ^ 2 * 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c157 : ¬ (1 + 3 * σ 1 (157 ^ 2) = 4 * 157 ^ 2) := by
  have h : σ 1 (157 ^ 2) = 24807 := by
    rw [show (157 : ℕ) ^ 2 = 157 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c161 : ¬ (1 + 3 * σ 1 (161 ^ 2) = 4 * 161 ^ 2) := by
  have h : σ 1 (161 ^ 2) = 31521 := by
    rw [show (161 : ℕ) ^ 2 = 7 ^ 2 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c163 : ¬ (1 + 3 * σ 1 (163 ^ 2) = 4 * 163 ^ 2) := by
  have h : σ 1 (163 ^ 2) = 26733 := by
    rw [show (163 : ℕ) ^ 2 = 163 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c167 : ¬ (1 + 3 * σ 1 (167 ^ 2) = 4 * 167 ^ 2) := by
  have h : σ 1 (167 ^ 2) = 28057 := by
    rw [show (167 : ℕ) ^ 2 = 167 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c169 : ¬ (1 + 3 * σ 1 (169 ^ 2) = 4 * 169 ^ 2) := by
  have h : σ 1 (169 ^ 2) = 30941 := by
    rw [show (169 : ℕ) ^ 2 = 13 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c173 : ¬ (1 + 3 * σ 1 (173 ^ 2) = 4 * 173 ^ 2) := by
  have h : σ 1 (173 ^ 2) = 30103 := by
    rw [show (173 : ℕ) ^ 2 = 173 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c175 : ¬ (1 + 3 * σ 1 (175 ^ 2) = 4 * 175 ^ 2) := by
  have h : σ 1 (175 ^ 2) = 44517 := by
    rw [show (175 : ℕ) ^ 2 = 5 ^ 4 * 7 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c179 : ¬ (1 + 3 * σ 1 (179 ^ 2) = 4 * 179 ^ 2) := by
  have h : σ 1 (179 ^ 2) = 32221 := by
    rw [show (179 : ℕ) ^ 2 = 179 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c181 : ¬ (1 + 3 * σ 1 (181 ^ 2) = 4 * 181 ^ 2) := by
  have h : σ 1 (181 ^ 2) = 32943 := by
    rw [show (181 : ℕ) ^ 2 = 181 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c185 : ¬ (1 + 3 * σ 1 (185 ^ 2) = 4 * 185 ^ 2) := by
  have h : σ 1 (185 ^ 2) = 43617 := by
    rw [show (185 : ℕ) ^ 2 = 5 ^ 2 * 37 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c187 : ¬ (1 + 3 * σ 1 (187 ^ 2) = 4 * 187 ^ 2) := by
  have h : σ 1 (187 ^ 2) = 40831 := by
    rw [show (187 : ℕ) ^ 2 = 11 ^ 2 * 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c191 : ¬ (1 + 3 * σ 1 (191 ^ 2) = 4 * 191 ^ 2) := by
  have h : σ 1 (191 ^ 2) = 36673 := by
    rw [show (191 : ℕ) ^ 2 = 191 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c193 : ¬ (1 + 3 * σ 1 (193 ^ 2) = 4 * 193 ^ 2) := by
  have h : σ 1 (193 ^ 2) = 37443 := by
    rw [show (193 : ℕ) ^ 2 = 193 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c197 : ¬ (1 + 3 * σ 1 (197 ^ 2) = 4 * 197 ^ 2) := by
  have h : σ 1 (197 ^ 2) = 39007 := by
    rw [show (197 : ℕ) ^ 2 = 197 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c199 : ¬ (1 + 3 * σ 1 (199 ^ 2) = 4 * 199 ^ 2) := by
  have h : σ 1 (199 ^ 2) = 39801 := by
    rw [show (199 : ℕ) ^ 2 = 199 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c203 : ¬ (1 + 3 * σ 1 (203 ^ 2) = 4 * 203 ^ 2) := by
  have h : σ 1 (203 ^ 2) = 49647 := by
    rw [show (203 : ℕ) ^ 2 = 7 ^ 2 * 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c205 : ¬ (1 + 3 * σ 1 (205 ^ 2) = 4 * 205 ^ 2) := by
  have h : σ 1 (205 ^ 2) = 53413 := by
    rw [show (205 : ℕ) ^ 2 = 5 ^ 2 * 41 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c209 : ¬ (1 + 3 * σ 1 (209 ^ 2) = 4 * 209 ^ 2) := by
  have h : σ 1 (209 ^ 2) = 50673 := by
    rw [show (209 : ℕ) ^ 2 = 11 ^ 2 * 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c211 : ¬ (1 + 3 * σ 1 (211 ^ 2) = 4 * 211 ^ 2) := by
  have h : σ 1 (211 ^ 2) = 44733 := by
    rw [show (211 : ℕ) ^ 2 = 211 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c215 : ¬ (1 + 3 * σ 1 (215 ^ 2) = 4 * 215 ^ 2) := by
  have h : σ 1 (215 ^ 2) = 58683 := by
    rw [show (215 : ℕ) ^ 2 = 5 ^ 2 * 43 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c217 : ¬ (1 + 3 * σ 1 (217 ^ 2) = 4 * 217 ^ 2) := by
  have h : σ 1 (217 ^ 2) = 56601 := by
    rw [show (217 : ℕ) ^ 2 = 7 ^ 2 * 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c221 : ¬ (1 + 3 * σ 1 (221 ^ 2) = 4 * 221 ^ 2) := by
  have h : σ 1 (221 ^ 2) = 56181 := by
    rw [show (221 : ℕ) ^ 2 = 13 ^ 2 * 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c223 : ¬ (1 + 3 * σ 1 (223 ^ 2) = 4 * 223 ^ 2) := by
  have h : σ 1 (223 ^ 2) = 49953 := by
    rw [show (223 : ℕ) ^ 2 = 223 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c227 : ¬ (1 + 3 * σ 1 (227 ^ 2) = 4 * 227 ^ 2) := by
  have h : σ 1 (227 ^ 2) = 51757 := by
    rw [show (227 : ℕ) ^ 2 = 227 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c229 : ¬ (1 + 3 * σ 1 (229 ^ 2) = 4 * 229 ^ 2) := by
  have h : σ 1 (229 ^ 2) = 52671 := by
    rw [show (229 : ℕ) ^ 2 = 229 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c233 : ¬ (1 + 3 * σ 1 (233 ^ 2) = 4 * 233 ^ 2) := by
  have h : σ 1 (233 ^ 2) = 54523 := by
    rw [show (233 : ℕ) ^ 2 = 233 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c235 : ¬ (1 + 3 * σ 1 (235 ^ 2) = 4 * 235 ^ 2) := by
  have h : σ 1 (235 ^ 2) = 69967 := by
    rw [show (235 : ℕ) ^ 2 = 5 ^ 2 * 47 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c239 : ¬ (1 + 3 * σ 1 (239 ^ 2) = 4 * 239 ^ 2) := by
  have h : σ 1 (239 ^ 2) = 57361 := by
    rw [show (239 : ℕ) ^ 2 = 239 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c241 : ¬ (1 + 3 * σ 1 (241 ^ 2) = 4 * 241 ^ 2) := by
  have h : σ 1 (241 ^ 2) = 58323 := by
    rw [show (241 : ℕ) ^ 2 = 241 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c245 : ¬ (1 + 3 * σ 1 (245 ^ 2) = 4 * 245 ^ 2) := by
  have h : σ 1 (245 ^ 2) = 86831 := by
    rw [show (245 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 4 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c247 : ¬ (1 + 3 * σ 1 (247 ^ 2) = 4 * 247 ^ 2) := by
  have h : σ 1 (247 ^ 2) = 69723 := by
    rw [show (247 : ℕ) ^ 2 = 13 ^ 2 * 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c251 : ¬ (1 + 3 * σ 1 (251 ^ 2) = 4 * 251 ^ 2) := by
  have h : σ 1 (251 ^ 2) = 63253 := by
    rw [show (251 : ℕ) ^ 2 = 251 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c253 : ¬ (1 + 3 * σ 1 (253 ^ 2) = 4 * 253 ^ 2) := by
  have h : σ 1 (253 ^ 2) = 73549 := by
    rw [show (253 : ℕ) ^ 2 = 11 ^ 2 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c257 : ¬ (1 + 3 * σ 1 (257 ^ 2) = 4 * 257 ^ 2) := by
  have h : σ 1 (257 ^ 2) = 66307 := by
    rw [show (257 : ℕ) ^ 2 = 257 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c259 : ¬ (1 + 3 * σ 1 (259 ^ 2) = 4 * 259 ^ 2) := by
  have h : σ 1 (259 ^ 2) = 80199 := by
    rw [show (259 : ℕ) ^ 2 = 7 ^ 2 * 37 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c263 : ¬ (1 + 3 * σ 1 (263 ^ 2) = 4 * 263 ^ 2) := by
  have h : σ 1 (263 ^ 2) = 69433 := by
    rw [show (263 : ℕ) ^ 2 = 263 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c265 : ¬ (1 + 3 * σ 1 (265 ^ 2) = 4 * 265 ^ 2) := by
  have h : σ 1 (265 ^ 2) = 88753 := by
    rw [show (265 : ℕ) ^ 2 = 5 ^ 2 * 53 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c269 : ¬ (1 + 3 * σ 1 (269 ^ 2) = 4 * 269 ^ 2) := by
  have h : σ 1 (269 ^ 2) = 72631 := by
    rw [show (269 : ℕ) ^ 2 = 269 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c271 : ¬ (1 + 3 * σ 1 (271 ^ 2) = 4 * 271 ^ 2) := by
  have h : σ 1 (271 ^ 2) = 73713 := by
    rw [show (271 : ℕ) ^ 2 = 271 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c275 : ¬ (1 + 3 * σ 1 (275 ^ 2) = 4 * 275 ^ 2) := by
  have h : σ 1 (275 ^ 2) = 103873 := by
    rw [show (275 : ℕ) ^ 2 = 5 ^ 4 * 11 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c277 : ¬ (1 + 3 * σ 1 (277 ^ 2) = 4 * 277 ^ 2) := by
  have h : σ 1 (277 ^ 2) = 77007 := by
    rw [show (277 : ℕ) ^ 2 = 277 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c281 : ¬ (1 + 3 * σ 1 (281 ^ 2) = 4 * 281 ^ 2) := by
  have h : σ 1 (281 ^ 2) = 79243 := by
    rw [show (281 : ℕ) ^ 2 = 281 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c283 : ¬ (1 + 3 * σ 1 (283 ^ 2) = 4 * 283 ^ 2) := by
  have h : σ 1 (283 ^ 2) = 80373 := by
    rw [show (283 : ℕ) ^ 2 = 283 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c287 : ¬ (1 + 3 * σ 1 (287 ^ 2) = 4 * 287 ^ 2) := by
  have h : σ 1 (287 ^ 2) = 98211 := by
    rw [show (287 : ℕ) ^ 2 = 7 ^ 2 * 41 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c289 : ¬ (1 + 3 * σ 1 (289 ^ 2) = 4 * 289 ^ 2) := by
  have h : σ 1 (289 ^ 2) = 88741 := by
    rw [show (289 : ℕ) ^ 2 = 17 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c293 : ¬ (1 + 3 * σ 1 (293 ^ 2) = 4 * 293 ^ 2) := by
  have h : σ 1 (293 ^ 2) = 86143 := by
    rw [show (293 : ℕ) ^ 2 = 293 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c295 : ¬ (1 + 3 * σ 1 (295 ^ 2) = 4 * 295 ^ 2) := by
  have h : σ 1 (295 ^ 2) = 109771 := by
    rw [show (295 : ℕ) ^ 2 = 5 ^ 2 * 59 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c299 : ¬ (1 + 3 * σ 1 (299 ^ 2) = 4 * 299 ^ 2) := by
  have h : σ 1 (299 ^ 2) = 101199 := by
    rw [show (299 : ℕ) ^ 2 = 13 ^ 2 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c301 : ¬ (1 + 3 * σ 1 (301 ^ 2) = 4 * 301 ^ 2) := by
  have h : σ 1 (301 ^ 2) = 107901 := by
    rw [show (301 : ℕ) ^ 2 = 7 ^ 2 * 43 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

theorem ap_c305 : ¬ (1 + 3 * σ 1 (305 ^ 2) = 4 * 305 ^ 2) := by
  have h : σ 1 (305 ^ 2) = 117273 := by
    rw [show (305 : ℕ) ^ 2 = 5 ^ 2 * 61 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

set_option maxRecDepth 20000 in
theorem ap_ch2 (P : ℕ → Prop) (h5 : P 5) (h7 : P 7) (h11 : P 11) (h13 : P 13) (h17 : P 17) (h19 : P 19) (h23 : P 23) (h25 : P 25) (h29 : P 29) (h31 : P 31) (m : ℕ) (h1 : 2 ≤ m) (h2 : m ≤ 16)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h5
  · exact h7
  · exact absurd h3 (by decide)
  · exact h11
  · exact h13
  · exact absurd h3 (by decide)
  · exact h17
  · exact h19
  · exact absurd h3 (by decide)
  · exact h23
  · exact h25
  · exact absurd h3 (by decide)
  · exact h29
  · exact h31
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch17 (P : ℕ → Prop) (h35 : P 35) (h37 : P 37) (h41 : P 41) (h43 : P 43) (h47 : P 47) (h49 : P 49) (h53 : P 53) (h55 : P 55) (h59 : P 59) (h61 : P 61) (m : ℕ) (h1 : 17 ≤ m) (h2 : m ≤ 31)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h35
  · exact h37
  · exact absurd h3 (by decide)
  · exact h41
  · exact h43
  · exact absurd h3 (by decide)
  · exact h47
  · exact h49
  · exact absurd h3 (by decide)
  · exact h53
  · exact h55
  · exact absurd h3 (by decide)
  · exact h59
  · exact h61
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch32 (P : ℕ → Prop) (h65 : P 65) (h67 : P 67) (h71 : P 71) (h73 : P 73) (h77 : P 77) (h79 : P 79) (h83 : P 83) (h85 : P 85) (h89 : P 89) (h91 : P 91) (m : ℕ) (h1 : 32 ≤ m) (h2 : m ≤ 46)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h65
  · exact h67
  · exact absurd h3 (by decide)
  · exact h71
  · exact h73
  · exact absurd h3 (by decide)
  · exact h77
  · exact h79
  · exact absurd h3 (by decide)
  · exact h83
  · exact h85
  · exact absurd h3 (by decide)
  · exact h89
  · exact h91
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch47 (P : ℕ → Prop) (h95 : P 95) (h97 : P 97) (h101 : P 101) (h103 : P 103) (h107 : P 107) (h109 : P 109) (h113 : P 113) (h115 : P 115) (h119 : P 119) (h121 : P 121) (m : ℕ) (h1 : 47 ≤ m) (h2 : m ≤ 61)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h95
  · exact h97
  · exact absurd h3 (by decide)
  · exact h101
  · exact h103
  · exact absurd h3 (by decide)
  · exact h107
  · exact h109
  · exact absurd h3 (by decide)
  · exact h113
  · exact h115
  · exact absurd h3 (by decide)
  · exact h119
  · exact h121
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch62 (P : ℕ → Prop) (h125 : P 125) (h127 : P 127) (h131 : P 131) (h133 : P 133) (h137 : P 137) (h139 : P 139) (h143 : P 143) (h145 : P 145) (h149 : P 149) (h151 : P 151) (m : ℕ) (h1 : 62 ≤ m) (h2 : m ≤ 76)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h125
  · exact h127
  · exact absurd h3 (by decide)
  · exact h131
  · exact h133
  · exact absurd h3 (by decide)
  · exact h137
  · exact h139
  · exact absurd h3 (by decide)
  · exact h143
  · exact h145
  · exact absurd h3 (by decide)
  · exact h149
  · exact h151
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch77 (P : ℕ → Prop) (h155 : P 155) (h157 : P 157) (h161 : P 161) (h163 : P 163) (h167 : P 167) (h169 : P 169) (h173 : P 173) (h175 : P 175) (h179 : P 179) (h181 : P 181) (m : ℕ) (h1 : 77 ≤ m) (h2 : m ≤ 91)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h155
  · exact h157
  · exact absurd h3 (by decide)
  · exact h161
  · exact h163
  · exact absurd h3 (by decide)
  · exact h167
  · exact h169
  · exact absurd h3 (by decide)
  · exact h173
  · exact h175
  · exact absurd h3 (by decide)
  · exact h179
  · exact h181
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch92 (P : ℕ → Prop) (h185 : P 185) (h187 : P 187) (h191 : P 191) (h193 : P 193) (h197 : P 197) (h199 : P 199) (h203 : P 203) (h205 : P 205) (h209 : P 209) (h211 : P 211) (m : ℕ) (h1 : 92 ≤ m) (h2 : m ≤ 106)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h185
  · exact h187
  · exact absurd h3 (by decide)
  · exact h191
  · exact h193
  · exact absurd h3 (by decide)
  · exact h197
  · exact h199
  · exact absurd h3 (by decide)
  · exact h203
  · exact h205
  · exact absurd h3 (by decide)
  · exact h209
  · exact h211
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch107 (P : ℕ → Prop) (h215 : P 215) (h217 : P 217) (h221 : P 221) (h223 : P 223) (h227 : P 227) (h229 : P 229) (h233 : P 233) (h235 : P 235) (h239 : P 239) (h241 : P 241) (m : ℕ) (h1 : 107 ≤ m) (h2 : m ≤ 121)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h215
  · exact h217
  · exact absurd h3 (by decide)
  · exact h221
  · exact h223
  · exact absurd h3 (by decide)
  · exact h227
  · exact h229
  · exact absurd h3 (by decide)
  · exact h233
  · exact h235
  · exact absurd h3 (by decide)
  · exact h239
  · exact h241
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch122 (P : ℕ → Prop) (h245 : P 245) (h247 : P 247) (h251 : P 251) (h253 : P 253) (h257 : P 257) (h259 : P 259) (h263 : P 263) (h265 : P 265) (h269 : P 269) (h271 : P 271) (m : ℕ) (h1 : 122 ≤ m) (h2 : m ≤ 136)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h245
  · exact h247
  · exact absurd h3 (by decide)
  · exact h251
  · exact h253
  · exact absurd h3 (by decide)
  · exact h257
  · exact h259
  · exact absurd h3 (by decide)
  · exact h263
  · exact h265
  · exact absurd h3 (by decide)
  · exact h269
  · exact h271
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch137 (P : ℕ → Prop) (h275 : P 275) (h277 : P 277) (h281 : P 281) (h283 : P 283) (h287 : P 287) (h289 : P 289) (h293 : P 293) (h295 : P 295) (h299 : P 299) (h301 : P 301) (m : ℕ) (h1 : 137 ≤ m) (h2 : m ≤ 151)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h275
  · exact h277
  · exact absurd h3 (by decide)
  · exact h281
  · exact h283
  · exact absurd h3 (by decide)
  · exact h287
  · exact h289
  · exact absurd h3 (by decide)
  · exact h293
  · exact h295
  · exact absurd h3 (by decide)
  · exact h299
  · exact h301
  · exact absurd h3 (by decide)

set_option maxRecDepth 20000 in
theorem ap_ch152 (P : ℕ → Prop) (h305 : P 305) (m : ℕ) (h1 : 152 ≤ m) (h2 : m ≤ 152)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h305

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1.H1 := by
  intro k h5 h305 hodd h3 _
  obtain ⟨m, rfl⟩ := hodd
  have hc : (2 ≤ m ∧ m ≤ 16) ∨ (17 ≤ m ∧ m ≤ 31) ∨ (32 ≤ m ∧ m ≤ 46) ∨ (47 ≤ m ∧ m ≤ 61) ∨ (62 ≤ m ∧ m ≤ 76) ∨ (77 ≤ m ∧ m ≤ 91) ∨ (92 ≤ m ∧ m ≤ 106) ∨ (107 ≤ m ∧ m ≤ 121) ∨ (122 ≤ m ∧ m ≤ 136) ∨ (137 ≤ m ∧ m ≤ 151) ∨ (152 ≤ m ∧ m ≤ 152) := by omega
  rcases hc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact ap_ch2 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c5 ap_c7 ap_c11 ap_c13 ap_c17 ap_c19 ap_c23 ap_c25 ap_c29 ap_c31 m (by omega) (by omega) h3
  · exact ap_ch17 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c35 ap_c37 ap_c41 ap_c43 ap_c47 ap_c49 ap_c53 ap_c55 ap_c59 ap_c61 m (by omega) (by omega) h3
  · exact ap_ch32 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c65 ap_c67 ap_c71 ap_c73 ap_c77 ap_c79 ap_c83 ap_c85 ap_c89 ap_c91 m (by omega) (by omega) h3
  · exact ap_ch47 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c95 ap_c97 ap_c101 ap_c103 ap_c107 ap_c109 ap_c113 ap_c115 ap_c119 ap_c121 m (by omega) (by omega) h3
  · exact ap_ch62 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c125 ap_c127 ap_c131 ap_c133 ap_c137 ap_c139 ap_c143 ap_c145 ap_c149 ap_c151 m (by omega) (by omega) h3
  · exact ap_ch77 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c155 ap_c157 ap_c161 ap_c163 ap_c167 ap_c169 ap_c173 ap_c175 ap_c179 ap_c181 m (by omega) (by omega) h3
  · exact ap_ch92 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c185 ap_c187 ap_c191 ap_c193 ap_c197 ap_c199 ap_c203 ap_c205 ap_c209 ap_c211 m (by omega) (by omega) h3
  · exact ap_ch107 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c215 ap_c217 ap_c221 ap_c223 ap_c227 ap_c229 ap_c233 ap_c235 ap_c239 ap_c241 m (by omega) (by omega) h3
  · exact ap_ch122 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c245 ap_c247 ap_c251 ap_c253 ap_c257 ap_c259 ap_c263 ap_c265 ap_c269 ap_c271 m (by omega) (by omega) h3
  · exact ap_ch137 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c275 ap_c277 ap_c281 ap_c283 ap_c287 ap_c289 ap_c293 ap_c295 ap_c299 ap_c301 m (by omega) (by omega) h3
  · exact ap_ch152 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c305 m (by omega) (by omega) h3
