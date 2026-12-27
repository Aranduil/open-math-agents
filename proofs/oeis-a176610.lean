import OMAStatements.S_oeis_a176610

open OMA.S_oeis_a176610 PowerSeries

private theorem prefixLength : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, prefixLength (n+1)]

private theorem entry (n j : ℕ) (hj : j ≤ n) : (aList n).getD j 0 = a j := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            rfl
  | succ n ih =>
    rcases hj.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : j = 0 := by omega
        rfl
      · simp_all [aList, prefixLength]
    · rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a176610.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have conv (k : ℕ) : a (k+2) = ∑ p ∈ Finset.range (k+2), a p * a (k+1-p) + ((k : ℤ) + 2) + 1 := by
    rw [a, aList]
    simp only [List.getD_append_right, prefixLength, le_refl, Nat.sub_self,
      List.getD_cons_zero, add_left_inj]
    exact Finset.sum_congr rfl fun p hp => by
      rw [entry _ _ (by simp at hp; omega), entry _ _ (by omega)]
  let F : ℤ⟦X⟧ := mk a
  -- Encode the affine correction to the convolution using the geometric series.
  have quad : F = 1 - X + X*F^2 + X^2*(mk 1^2+2*(mk 1)) := by
    ext (_|_|k)
    · simp [F, a, aList]
    · simp [coeff_X_pow_mul', coeff_succ_X_mul, F, a, aList, ← map_ofNat C, -eq_intCast]
    · simp only [map_add, map_sub, coeff_X, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul', F, coeff_mk, ← map_ofNat C, coeff_C_mul]
      simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j), -eq_intCast]
      linear_combination conv k
  have hs : ((1-X)*(1-2*X*F))^2 = 1-6*X+13*X^2-24*X^3+12*X^4 := by
    linear_combination -4*X*(1-X)^2*quad -
      4*X^3*(mk 1*(1-X)+1+2*(1-X))*mk_one_mul_one_sub_eq_one ℤ
  have ode {Y P : ℤ⟦X⟧} (h : Y^2 = P) : 2*P*d⁄dX ℤ Y = d⁄dX ℤ P*Y := by
    rw [← h]
    simp
    ring
  have h := ode hs
  simp [← map_ofNat C, -eq_intCast] at h
  have c := congrArg (coeff (m+5)) h
  have t (j : ℕ) : coeff j (X * d⁄dX ℤ F) = j * a j := by
    cases j <;> simp [coeff_derivative, F, mul_comm]
  have f (j : ℕ) : coeff j F = a j := by simp [F]
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, f, coeff_X, -eq_intCast] at c ⊢
  linarith
