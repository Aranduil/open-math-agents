import OMAStatements.S_oeis_a108630_c2

open PowerSeries OMA.S_oeis_a108630_c2

private theorem radical_sq : S ^ 2 = R := by
  have h : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have hbin : PowerSeries.binomialSeries ℚ (1 / 2 + 1 / 2 : ℚ) = (1 : PowerSeries ℚ) + X := by
    norm_num
    simpa using (binomialSeries_nat (R := ℚ) (A := ℚ) 1)
  unfold S
  rw [pow_two, ← subst_mul h, ← binomialSeries_add, hbin]
  rw [← coe_substAlgHom h, map_add, map_one, substAlgHom_X]
  ring

private noncomputable def F : PowerSeries ℚ :=
  (1 + X - S) * (2 * (1 + X + X ^ 2) : PowerSeries ℚ)⁻¹

private theorem ode :
    X ^ 1 * derivative ℚ F - X ^ 2 * derivative ℚ F -
      C 8 * (X ^ 3 * derivative ℚ F) - C 17 * (X ^ 4 * derivative ℚ F) -
      C 19 * (X ^ 5 * derivative ℚ F) - C 12 * (X ^ 6 * derivative ℚ F) -
      C 4 * (X ^ 7 * derivative ℚ F) +
      C 2 * (X ^ 1 * F) + C 8 * (X ^ 2 * F) + C 9 * (X ^ 3 * F) + C 5 * (X ^ 4 * F) =
      X ^ 1 + C 3 * X ^ 2 + C 6 * X ^ 3 + C 6 * X ^ 4 + C 2 * X ^ 5 := by
  let x : PowerSeries ℚ := X
  let D : PowerSeries ℚ := 1 + x + x ^ 2
  let P : PowerSeries ℚ := -1 - 7 * x - 12 * x ^ 2 - 8 * x ^ 3
  have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg (constantCoeff (R := ℚ)) h
    norm_num [map_ofNat] at h'
  have hF : 2 * D * F = 1 + x - S := by
    unfold F
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel]
    · ring
    · norm_num [D, x, map_ofNat]
  have dOfNat (n : ℕ) [n.AtLeastTwo] :
      derivative ℚ (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat (C (R := ℚ)) n, derivative_C]
  have hRd : derivative ℚ R = 2 * P := by
    simp [R, P, x, map_sub, derivative_one, derivative_pow, Derivation.leibniz,
      dOfNat, smul_eq_mul]
    ring
  have hSd : S * derivative ℚ S = P := by
    have h := congrArg (derivative ℚ) radical_sq
    rw [hRd, derivative_pow] at h
    apply mul_left_cancel₀ htwo
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_assoc] using h
  have hRS : R * derivative ℚ S = S * P := by
    rw [← radical_sq, pow_two, mul_assoc, hSd]
  have hFd : 2 * D * derivative ℚ F + 2 * (1 + 2 * x) * F =
      1 - derivative ℚ S := by
    have h := congrArg (derivative ℚ) hF
    simp [D, x, derivative_one, derivative_pow, Derivation.leibniz, dOfNat,
      smul_eq_mul] at h
    linear_combination h
  simp only [map_ofNat]
  apply mul_left_cancel₀ htwo
  linear_combination (norm := {dsimp [D, P, x, R]; ring}) (X : PowerSeries ℚ) * R * hFd -
    (X : PowerSeries ℚ) * P * hF - (X : PowerSeries ℚ) * hRS

theorem OMA.solution : type_of% @OMA.S_oeis_a108630_c2.main := by
  intro n hn
  have hd (j : ℕ) (hj : j ≤ 7) :
      coeff (n - 1) (X ^ j * derivative ℚ F) = a (n - j) * ((n : ℚ) - j) := by
    by_cases hj' : j ≤ n - 1
    · rw [coeff_X_pow_mul', if_pos hj', coeff_derivative]
      change a (n - 1 - j + 1) * (((n - 1 - j : ℕ) : ℚ) + 1) = _
      rw [show n - 1 - j + 1 = n - j by omega,
        Nat.cast_sub hj', Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    · rw [coeff_X_pow_mul', if_neg hj', show n - j = 0 by omega, show j = n by omega, sub_self, mul_zero]
  have hf (j : ℕ) (hj : j ≤ 6) :
      coeff (n - 1) (X ^ j * F) = a (n - (j + 1)) := by
    rw [coeff_X_pow_mul', if_pos (by omega), show n - 1 - j = n - (j + 1) by omega]
    rfl
  have h := congrArg (coeff (R := ℚ) (n - 1)) ode
  simp (disch := omega) only [map_add, map_sub, coeff_C_mul, coeff_X_pow, if_neg,
    mul_zero, add_zero] at h
  rw [hd 1 (by decide),
    hd 2 (by decide),
    hd 3 (by decide),
    hd 4 (by decide),
    hd 5 (by decide),
    hd 6 (by decide),
    hd 7 (by decide),
    hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide)] at h
  norm_num at h
  linear_combination h
