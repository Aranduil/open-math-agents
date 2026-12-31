import OMAStatements.S_oeis_a218045

-- Problem: A218045: Number of truth tables of bracketed formulas (case 3).
-- Upstream: formal-conjectures statements/oeis-a218045.lean:0 (declaration OMA.S_oeis_a218045.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a218045.main := by
  intro T W G hT _ hW hW0 hG n hn
  -- Use a first-order linear system for T, W and their product.
  obtain ⟨V,hv⟩ : ∃ V, V = T*W := ⟨_,rfl⟩
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dw
  have b : 8*G - 2 - 2*T + W + V = 0 := by rw [hv]; linear_combination hG
  have a : 2*(1-8*X)*derivative ℚ T + 8*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have c : (1-8*X)*(4*X*(1+X))*derivative ℚ W - (1+2*X)*(1-8*X)*W - (2*X-1)*V = 0 := by
    have nz : W ≠ 0 := by intro h; simp [h] at hW0
    rw [hv]
    apply mul_left_cancel₀ nz
    linear_combination (1-8*X)*(2*X*(1+X))*dw + (2*X*(1+X))*a -
      ((1+2*X)*(1-8*X)+(2*X-1)*T)*hW - 2*(2*X-1)*hT
  have d : (1-8*X)*(4*X*(1+X))*derivative ℚ V -
      ((1+2*X)*(1-8*X)-8*(2*X*(1+X)))*V - (2*X-1)*(1-8*X)*W = 0 := by
    simp only [hv, Derivation.leibniz, smul_eq_mul] at c ⊢
    linear_combination T*c + W*(2*X*(1+X))*a + (2*X-1)*W*hT
  have b1 := congrArg (derivative ℚ) b
  have b2 := congrArg (derivative ℚ) b1
  have b3 := congrArg (derivative ℚ) b2
  have a1 := congrArg (derivative ℚ) a
  have a2 := congrArg (derivative ℚ) a1
  have c1 := congrArg (derivative ℚ) c
  have c2 := congrArg (derivative ℚ) c1
  have d1 := congrArg (derivative ℚ) d
  have d2 := congrArg (derivative ℚ) d1
  simp only [Derivation.leibniz, smul_eq_mul,
    map_add, map_sub, map_zero, Derivation.map_one_eq_zero,
    derivative_X, dnum, mul_one, mul_zero, add_zero, zero_add, sub_zero] at b1 b2 b3 a1 a2 c1 c2 d1 d2
  have ode : (2 * X ^ 3 - 22 * X ^ 4 - 24 * X ^ 5 + 512 * X ^ 6 + 512 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (X ^ 2 - 32 * X ^ 3 + 120 * X ^ 4 + 448 * X ^ 5 + 1024 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-2 * X ^ 2 - 48 * X ^ 3 + 96 * X ^ 4 - 128 * X ^ 5) * derivative ℚ G + (8 * X ^ 2 - 128 * X ^ 3 + 128 * X ^ 4) * G =
      2 * X ^ 2 - 32 * X ^ 3 + 32 * X ^ 4 := by
    have nz : (32*(X + 1)^2*(8*X - 1) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ nz
    linear_combination
      (8*X^3*(X + 1)^3*(4*X + 1)*(8*X - 1)^3) * b3 +
      (-8*X^3*(X + 1)^3*(4*X + 1)*(8*X - 1)^2) * a2 +
      (2*X^2*(X + 1)^2*(4*X + 1)*(8*X - 1)^2) * c2 +
      (2*X^2*(X + 1)^2*(4*X + 1)*(8*X - 1)^2) * d2 +
      (4*X^2*(X + 1)^2*(8*X - 1)^2*(128*X^3 + 72*X^2 + 24*X - 1)) * b2 +
      (-4*X^2*(X + 1)^2*(8*X - 1)*(32*X^3 - 48*X^2 - 1)) * a1 +
      (-3*X*(X + 1)*(8*X - 1)*(64*X^3 + 80*X^2 + 6*X - 1)) * c1 +
      (-3*X*(X + 1)*(8*X - 1)*(64*X^3 + 64*X^2 + 2*X - 1)) * d1 +
      (-8*X^2*(X + 1)^2*(8*X - 1)*(64*X^3 - 48*X^2 + 24*X + 1)) * b1 +
      (8*X^2*(X + 1)^2*(8*X - 1)*(16*X^2 - 16*X + 1)) * a +
      (3*(640*X^5 + 1568*X^4 + 808*X^3 - 50*X^2 - 10*X + 1)) * c +
      (3*(640*X^5 + 1120*X^4 + 440*X^3 - 78*X^2 - 10*X + 1)) * d +
      (32*X^2*(X + 1)^2*(8*X - 1)*(16*X^2 - 16*X + 1)) * b
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e
