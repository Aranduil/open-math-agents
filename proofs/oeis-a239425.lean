import OMAStatements.S_oeis_a239425
import Mathlib

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239425.main := by
  intro T W G hT _ hW hW0 h0 _ n hn
  have hV : (W - T - 1) * (W + T + 1) = 16 * X := by linear_combination hW - hT
  have hG : 16*X^2*G = 16-16*X^2-(W+T+1)^2 := by
    have nz : (16*X^2 : ℚ⟦X⟧) ≠ 0 := by simp [X_ne_zero, ← map_ofNat (C : ℚ →+* _)]
    apply mul_left_cancel₀ nz
    linear_combination (W+T+1)^2*h0 - (G*X^2-(1-X^2))*((W-T-1)*(W+T+1)+16*X)*hV
  -- Use a first-order linear system for T, W and their product.
  obtain ⟨V,hv⟩ : ∃ V, V = T*W := ⟨_,rfl⟩
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dw
  have b : 16*X^2*G + 16*X^2 + 8*X - 12 + 4*T + 2*W + 2*V = 0 := by
    rw [hv]
    linear_combination hG - hW - hT
  have a : 2*(1-4*X)*derivative ℚ T + 4*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have c : (1-4*X)*(2*X*(4+9*X))*derivative ℚ W - (2+9*X)*(1-4*X)*W - (3*X-2)*V = 0 := by
    have nz : W ≠ 0 := by intro h; simp [h] at hW0
    rw [hv]
    apply mul_left_cancel₀ nz
    linear_combination (1-4*X)*(X*(4+9*X))*dw + (X*(4+9*X))*a -
      ((2+9*X)*(1-4*X)+(3*X-2)*T)*hW - 2*(3*X-2)*hT
  have d : (1-4*X)*(2*X*(4+9*X))*derivative ℚ V -
      ((2+9*X)*(1-4*X)-4*(X*(4+9*X)))*V - (3*X-2)*(1-4*X)*W = 0 := by
    simp only [hv, Derivation.leibniz, smul_eq_mul] at c ⊢
    linear_combination T*c + W*(X*(4+9*X))*a + (3*X-2)*W*hT
  have b1 := congrArg (derivative ℚ) b
  have b2 := congrArg (derivative ℚ) b1
  have b3 := congrArg (derivative ℚ) b2
  have a1 := congrArg (derivative ℚ) a
  have a2 := congrArg (derivative ℚ) a1
  have c1 := congrArg (derivative ℚ) c
  have c2 := congrArg (derivative ℚ) c1
  have d1 := congrArg (derivative ℚ) d
  have d2 := congrArg (derivative ℚ) d1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_zero, Derivation.map_one_eq_zero, Derivation.map_natCast,
    derivative_X, dnum, mul_one, mul_zero, add_zero, zero_add, sub_zero,
    Nat.cast_ofNat, Nat.reduceSub] at b1 b2 b3 a1 a2 c1 c2 d1 d2
  have ode : (864*X^7 + 96*X^6 - 146*X^5 + X^4 + 4*X^3) * (derivative ℚ (derivative ℚ (derivative ℚ G))) +
      (6912*X^6 + 552*X^5 - 906*X^4 - 20*X^3 + 26*X^2) * (derivative ℚ (derivative ℚ G)) +
      (11880*X^5 + 540*X^4 - 1068*X^3 - 96*X^2 + 32*X) * (derivative ℚ G) +
      (3240*X^4 - 192*X^2 - 48*X + 4) * G =
      -3240*X^4 + 360*X^2 + 24*X + 4 := by
    have nz : (16*(4*X - 1)*(9*X + 4)^2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) nz)
    linear_combination
      (X^3*(4*X - 1)^3*(6*X + 1)*(9*X + 4)^3) * b3 +
      (2*X^3*(4*X - 1)^2*(6*X + 1)*(9*X + 4)^3) * a2 +
      (X^2*(4*X - 1)^2*(6*X + 1)*(9*X + 4)^2) * c2 +
      (X^2*(4*X - 1)^2*(6*X + 1)*(9*X + 4)^2) * d2 +
      (2*X^2*(4*X - 1)^2*(9*X + 4)^2*(216*X^3 + 51*X^2 + 9*X - 1)) * b2 +
      (4*X^2*(4*X - 1)*(9*X + 4)^2*(54*X^3 - 48*X^2 - 3*X - 1)) * a1 +
      (-2*X*(4*X - 1)*(9*X + 4)*(360*X^3 + 147*X^2 - 16*X - 3)) * c1 +
      (-2*X*(4*X - 1)*(9*X + 4)*(324*X^3 + 105*X^2 - 22*X - 3)) * d1 +
      (-2*X^2*(4*X - 1)*(9*X + 4)^2*(108*X^3 - 30*X^2 + 36*X - 1)) * b1 +
      (-12*X^2*(4*X - 1)*(9*X + 4)^2*(18*X^2 - 6*X + 1)) * a +
      (6*(5508*X^5 + 3984*X^4 - 67*X^3 - 275*X^2 + 22*X + 4)) * c +
      (6*(4860*X^5 + 2340*X^4 - 561*X^3 - 273*X^2 + 22*X + 4)) * d +
      (12*X^2*(4*X - 1)*(9*X + 4)^2*(18*X^2 - 6*X + 1)) * b
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e
