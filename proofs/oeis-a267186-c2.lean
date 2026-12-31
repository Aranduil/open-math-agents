import OMAStatements.S_oeis_a267186_c2

open OMA.S_oeis_a267186_c2 PowerSeries

private theorem step (n : ℕ) (hn : 3 < n) : a (n + 3) = a n + 1 := by
  unfold a
  have hs (m : ℕ) (hm : 3 < m) : T m 3 = T 3 m + 1 := by
    rw [T]
    simp [show m ≠ 0 by omega, show m ≠ 3 by omega, hm]
  rw [hs (n + 3) (by omega), hs n hn]
  have ht : T 3 (n + 3) = T 3 n + 1 := by
    rw [T]
    simp [show n ≠ 0 by omega, show 3 ≠ n + 3 by omega, show ¬ n + 3 < 3 by omega]
  rw [ht]

private theorem barkerRec (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
  have h := step (n - 3) (by omega)
  have h' := step (n - 4) (by omega)
  rw [show n - 3 + 3 = n by omega] at h
  rw [show n - 4 + 3 = n - 1 by omega] at h'
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267186_c2.main := by
  refine ⟨barkerRec, ?_⟩
  let F : PowerSeries ℤ := mk (fun n => (a n : ℤ))
  change F * _ = _
  have hd : (1 - X) ^ 2 * (1 + X + X ^ 2) =
      (1 - X - X ^ 3 + X ^ 4 : PowerSeries ℤ) := by ring
  have hp : (X * (2 + X - 3 * X ^ 2 + 3 * X ^ 3 - X ^ 5 - X ^ 6) : PowerSeries ℤ) =
      C 2 * X ^ 1 + X ^ 2 - C 3 * X ^ 3 + C 3 * X ^ 4 - X ^ 6 - X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [hd, hp]
  have shift (n k : ℕ) : coeff n (F * X ^ k) =
      if k ≤ n then (a (n - k) : ℤ) else 0 := by
    rw [coeff_mul_X_pow']
    simp only [F, coeff_mk]
  have shiftOne (n : ℕ) : coeff n (F * X) =
      if 1 ≤ n then (a (n - 1) : ℤ) else 0 := by
    simpa only [pow_one] using shift n 1
  apply PowerSeries.ext
  intro n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, shift, shiftOne,
    coeff_C_mul_X_pow, coeff_X_pow, F, coeff_mk]
  by_cases hn : 7 < n
  · have hr := barkerRec n hn
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega)]
    omega
  · interval_cases n <;> norm_num [a] <;> (repeat (rw [T] <;> norm_num))
