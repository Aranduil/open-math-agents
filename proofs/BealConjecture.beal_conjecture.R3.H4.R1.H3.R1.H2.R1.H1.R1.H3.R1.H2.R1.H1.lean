import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

theorem OMA_beal_nsq_aux (x k N : ℤ) (hk : 0 ≤ k) (h : x ^ 2 = N) (h1 : k * k < N)
    (h2 : N < (k + 1) * (k + 1)) : False := by
  have hx : |x| * |x| = x * x := abs_mul_abs_self x
  have hx0 := abs_nonneg x
  rw [sq] at h
  rcases le_or_gt |x| k with hle | hlt
  · nlinarith [mul_le_mul hle hle hx0 hk]
  · have h' : k + 1 ≤ |x| := Int.lt_iff_add_one_le.mp hlt
    nlinarith [mul_le_mul h' h' (by linarith) hx0]

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro a b t hlo hhi u v c d ha h5a hb hb150 hb11 ht hcop h3a hbp huv hb_eq hcop5 hc0 hd_abs ha_cd hs hn3c hd30 hd5_11 hv25 hd_primes heven hnorm ht_eq hQ
  have h4b : 4 * (b : ℤ) = (625 * c ^ 5) ^ 2 + 3 * v ^ 2 := by
    linear_combination (-4) * hb_eq + (2 * u - v + 625 * c ^ 5) * hs
  have hy5 : 5 * (2 * (b : ℤ) - (625 * c ^ 5) ^ 2) ^ 2 = 5 * (5 ^ 15 * c ^ 20 + 4 * d ^ 5) := by
    linear_combination 4 * hQ + (4 * (b : ℤ) + 12 * v ^ 2 - 4 * (625 * c ^ 5) ^ 2) * h4b
  have hy : (2 * (b : ℤ) - (625 * c ^ 5) ^ 2) ^ 2 = 5 ^ 15 * c ^ 20 + 4 * d ^ 5 :=
    mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) hy5
  have hP : (a : ℤ) = 5 * (c * d) := by rw [ha_cd]; ring
  generalize hcd : c * d = P at hP
  have hP1 : 60 < P := by omega
  have hP2 : P ≤ 120 := by omega
  have hdd : (59 : ℤ) ≤ d ∨ d ≤ -59 := by omega
  rcases hdd with hdp | hdn
  · have hc1 : 1 ≤ c := by
      by_contra h
      have h' : c ≤ 0 := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -c by omega) (show (0:ℤ) ≤ d by omega)]
    have hc2 : c ≤ 2 := by
      by_contra h
      have h' : 3 ≤ c := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ c - 3 by omega) (show (0:ℤ) ≤ d - 59 by omega)]
    have hcv : c = 1 ∨ c = 2 := by omega
    rcases hcv with rfl | rfl
    · have hdv : d = 89 ∨ d = 119 := by omega
      rcases hdv with rfl | rfl
      · exact OMA_beal_nsq_aux _ 229899 _ (by norm_num) hy (by norm_num) (by norm_num)
      · have hh := hd_primes 7 (by norm_num) ⟨17, by norm_num⟩
        omega
    · have hdv : d = 59 := by omega
      subst hdv
      have h2 : 2 ∣ a := by omega
      have hh := (heven h2).2.2
      omega
  · have hc1 : c ≤ -1 := by
      by_contra h
      have h' : 0 ≤ c := by omega
      nlinarith [mul_nonneg h' (show (0:ℤ) ≤ -d by omega)]
    have hc2 : -2 ≤ c := by
      by_contra h
      have h' : c ≤ -3 := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -c - 3 by omega) (show (0:ℤ) ≤ -d - 59 by omega)]
    have hcv : c = -1 ∨ c = -2 := by omega
    rcases hcv with rfl | rfl
    · have hdv : d = -61 ∨ d = -91 := by omega
      rcases hdv with rfl | rfl
      · exact OMA_beal_nsq_aux _ 164739 _ (by norm_num) hy (by norm_num) (by norm_num)
      · have hh := hd_primes 7 (by norm_num) ⟨-13, by norm_num⟩
        omega
    · exfalso
      omega
