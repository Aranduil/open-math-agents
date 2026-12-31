import OMAStatements.S_oeis_a087214

/-! Multiplying the generating function by its denominator gives a
two-step identity. Subtracting consecutive instances yields the recurrence. -/
open PowerSeries OMA.S_oeis_a087214 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087214.main := fun
  | m+3,_ => by
    have e : (1-(1/2:ℚ) • X^2)*E=PowerSeries.exp ℚ := by
      rw [E,mul_left_comm,PowerSeries.mul_inv_cancel _ (by simp),mul_one]
    have step (k : ℕ) : 2*a (k+2)-((k:ℚ)+2)*(k+1)*a k=2 := by
      have h := congr(coeff (k+2) $e)
      simp [sub_mul,smul_mul_assoc,coeff_X_pow_mul',coeff_exp] at h
      have : (0:ℚ) < k.factorial := by exact_mod_cast k.factorial_pos
      simp [a,Nat.factorial_succ] at h ⊢
      field_simp at h
      linarith
    have h := step (m+1)
    simp at h ⊢
    linear_combination h-step m
