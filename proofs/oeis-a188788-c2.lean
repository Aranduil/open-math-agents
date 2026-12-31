import OMAStatements.S_oeis_a188788_c2

open OMA.S_oeis_a188788_c2


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem walk_poly (m : ℕ) :
    sequence (m + 4) =
      2696 * ((m : ℤ) + 4)^4 - 9968 * ((m : ℤ) + 4)^3 +
      11424 * ((m : ℤ) + 4)^2 - 4416 * ((m : ℤ) + 4) + 384 := by
  norm_num [OMA.S_oeis_a188788_c2.sequence, OMA.S_oeis_a188788_c2.extend, OMA.S_oeis_a188788_c2.translations, Finset.sum_range_succ,
    Finset.prod_range_succ, OMA.S_oeis_a188788_c2.shift, OMA.S_oeis_a188788_c2.coord, min_def, max_def]
  push_cast
  simp (disch := omega) only [if_neg, Nat.cast_sub, Int.toNat_of_nonneg, Int.natCast_add]
  ring

private theorem lag_tail (t d : ℕ) (hd : d ≤ 5) :
    lag d (t + 9) = sequence ((t + (5 - d)) + 4) := by
  unfold lag
  rw [if_pos (by omega)]
  congr 1
  omega

private theorem tail (t : ℕ) :
    lag 0 (t + 9) - 5*lag 1 (t + 9) + 10*lag 2 (t + 9) -
      10*lag 3 (t + 9) + 5*lag 4 (t + 9) - lag 5 (t + 9) = 0 := by
  rw [lag_tail t 0 (by decide), lag_tail t 1 (by decide),
      lag_tail t 2 (by decide), lag_tail t 3 (by decide),
      lag_tail t 4 (by decide), lag_tail t 5 (by decide)]
  simp only [walk_poly]
  push_cast
  norm_num
  <;> ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188788_c2.main := by
  constructor
  · intro n
    by_cases hn : n < 9
    · interval_cases n <;> decide
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 9 := ⟨n - 9, by omega⟩
      rw [tail]
      simp (disch := omega) [numerator]
  · intro k
    have h := tail k
    simp only [lag, if_pos (show 0 ≤ k + 9 by omega),
      if_pos (show 1 ≤ k + 9 by omega), if_pos (show 2 ≤ k + 9 by omega),
      if_pos (show 3 ≤ k + 9 by omega), if_pos (show 4 ≤ k + 9 by omega),
      if_pos (show 5 ≤ k + 9 by omega),
      show k + 9 - 0 = k + 9 by omega, show k + 9 - 1 = k + 8 by omega,
      show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega,
      show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega] at h
    linarith
