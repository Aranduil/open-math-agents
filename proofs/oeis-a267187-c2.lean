import OMAStatements.S_oeis_a267187_c2

open OMA.S_oeis_a267187_c2 PowerSeries

private theorem step (n : ℕ) (hn : 4 < n) : a (n + 4) = a n + 1 := by
  have swap (m : ℕ) (hm : 4 < m) : T m 4 = T 4 m + 1 := by
    rw [T.eq_def]
    simp [show m ≠ 0 by omega, show m ≠ 4 by omega, hm]
  have down : T 4 (n + 4) = T 4 n + 1 := by
    rw [T.eq_def]
    simp [show 4 ≠ n + 4 by omega, show n ≠ 0 by omega, show ¬ n + 4 < 4 by omega]
  unfold a
  rw [swap (n + 4) (by omega), down, swap n hn]

private theorem rec (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
  have h := step (n - 4) (by omega)
  have h' := step (n - 5) (by omega)
  rw [show n - 4 + 4 = n by omega] at h
  rw [show n - 5 + 4 = n - 1 by omega] at h'
  rw [h, h']
  push_cast
  ring

private theorem shift (d n : ℕ) (f : PowerSeries ℤ) :
    coeff n (X ^ d * f) = if d ≤ n then coeff (n - d) f else 0 := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero =>
      have h : coeff 0 (X * (X ^ d * f)) = 0 := by exact?
      simpa using h
    | succ n =>
      have h : coeff (n + 1) (X * (X ^ d * f)) = coeff n (X ^ d * f) := by exact?
      rw [h, ih]
      simp

theorem OMA.solution : type_of% @OMA.S_oeis_a267187_c2.main := by
  refine ⟨rec, ?_⟩
  let f : PowerSeries ℤ := mk (fun n => (a n : ℤ))
  change f * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2)) = _
  have left : f * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2)) =
      f - X ^ 1 * f - X ^ 4 * f + X ^ 5 * f := by ring
  have right :
      (X * (3 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 - X ^ 7 - X ^ 8) :
        PowerSeries ℤ) =
      X ^ 1 * C 3 - X ^ 2 * C 2 + X ^ 3 * C 3 - X ^ 4 * C 4 +
        X ^ 5 * C 3 - X ^ 8 * C 1 - X ^ 9 * C 1 := by
    simp
    ring
  rw [left, right]
  ext n
  simp only [map_add, map_sub, shift, f, coeff_mk, coeff_C]
  by_cases hn : 9 < n
  · simp (disch := omega) only [if_pos, if_neg, sub_zero]
    linarith [rec n hn]
  · interval_cases n <;> norm_num <;> decide +kernel
