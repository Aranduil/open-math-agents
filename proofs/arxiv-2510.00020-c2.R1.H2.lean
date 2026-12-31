import OMAReductions.R_arxiv_2510_00020_c2_R1

theorem OMA.solution : OMA.R_arxiv_2510_00020_c2_R1.H2 := by
  intro a n hn
  have h1x : (1 - Polynomial.X : Polynomial ℚ) ^ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1 : ℚ) ^ k * (n.choose k : ℚ)) *
        Polynomial.X ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hneg : (-Polynomial.X : Polynomial ℚ) ^ k = Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k := by
      rw [← mul_one (-Polynomial.X), show (-Polynomial.X : Polynomial ℚ) * 1 =
        Polynomial.C (-1 : ℚ) * Polynomial.X by simp, mul_pow, ← map_pow]
    rw [hneg, one_pow, mul_one, ← Polynomial.C_eq_natCast, map_mul]
    ring
  have hcoeff_1x (k : ℕ) : ((1 - Polynomial.X : Polynomial ℚ) ^ n).coeff k =
      if k ≤ n then (-1 : ℚ) ^ k * (n.choose k : ℚ) else 0 := by
    rw [h1x, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp only [eq_comm (a := k)]
    rw [Finset.sum_ite_eq']
    simp
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have hne : ((Polynomial.X : Polynomial ℚ) ^ (m + m) + (1 - Polynomial.X) ^ (m + m) +
        Polynomial.C (a ^ (m + m))).coeff (m + m) ≠ 0 := by
      have hpos : m + m ≠ 0 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_true, hcoeff_1x,
        le_refl, Nat.choose_self, Nat.cast_one, mul_one, Polynomial.coeff_C,
        if_neg hpos, add_zero]
      have hev : (-1 : ℚ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by ring, pow_mul]
        norm_num
      rw [hev]
      norm_num
    have hle := Polynomial.le_natDegree_of_ne_zero hne
    omega
  · have hm : 1 ≤ m := by omega
    have hne : ((Polynomial.X : Polynomial ℚ) ^ (2 * m + 1) + (1 - Polynomial.X) ^ (2 * m + 1) +
        Polynomial.C (a ^ (2 * m + 1))).coeff (2 * m) ≠ 0 := by
      have hlt : 2 * m ≠ 2 * m + 1 := by omega
      have hpos : 2 * m ≠ 0 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hlt, zero_add,
        hcoeff_1x, (by omega : 2 * m ≤ 2 * m + 1), if_true, Polynomial.coeff_C,
        if_neg hpos, add_zero]
      have hev : (-1 : ℚ) ^ (2 * m) = 1 := by
        rw [pow_mul]; norm_num
      rw [hev, one_mul, Nat.choose_succ_self_right (2 * m)]
      norm_cast
    have hle := Polynomial.le_natDegree_of_ne_zero hne
    omega
