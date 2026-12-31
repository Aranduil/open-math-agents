import OMAStatements.S_mse_4263930

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  let A : ℤ := (2 : ℤ) ^ r
  have hApos : 0 < A := by
    dsimp [A]
    exact pow_pos (by norm_num) r
  by_cases h : A ≤ t
  · have hmin : min A t = A := min_eq_left h
    have hmax : max A t = t := max_eq_right h
    have hm' : A < m ∧ m < t := by
      simpa [A, hmin, hmax] using hm
    have hAm : A < m := hm'.1
    have hmt : m < t := hm'.2
    have habs : |A - t| = t - A := by
      rw [abs_of_nonpos (by linarith : A - t ≤ 0)]
      ring
    change m ^ 2 - A * t ≤ m * |A - t| - (m + min A t)
    rw [hmin, habs]
    have h1 : 0 ≤ m + A := by linarith
    have h2 : m - t + 1 ≤ 0 := by omega
    have hprod : (m + A) * (m - t + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    nlinarith [hprod]
  · have htA : t < A := lt_of_not_ge h
    have hmin : min A t = t := min_eq_right (le_of_lt htA)
    have hmax : max A t = A := max_eq_left (le_of_lt htA)
    have hm' : t < m ∧ m < A := by
      simpa [A, hmin, hmax] using hm
    have htm : t < m := hm'.1
    have hmA : m < A := hm'.2
    have habs : |A - t| = A - t := by
      rw [abs_of_nonneg (by linarith : 0 ≤ A - t)]
    change m ^ 2 - A * t ≤ m * |A - t| - (m + min A t)
    rw [hmin, habs]
    have h1 : 0 ≤ m + t := by linarith
    have h2 : m - A + 1 ≤ 0 := by omega
    have hprod : (m + t) * (m - A + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    nlinarith [hprod]
