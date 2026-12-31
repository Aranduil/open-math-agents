import OMAStatements.S_oeis_a275207
import Mathlib

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275207.main := by
  intro T W G hT _ hW _ hG _ n hn
  -- Linearize in the two square roots before differentiating.
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dw
  have b : 8*X^4*G + 2*(1-X)*T + 2*W - 4 + 4*X + 4*X^2 = 0 := by
    linear_combination hG + hT
  have a : 2*(1-2*X-3*X^2)*derivative ℚ T + (2+6*X)*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have c : 2*(1-2*X^2-3*X^4)*derivative ℚ W + (4*X+12*X^3)*W = 0 := by
    linear_combination W*dw - 2*derivative ℚ W*hW
  have b1 := congrArg (derivative ℚ) b
  have b2 := congrArg (derivative ℚ) b1
  have b3 := congrArg (derivative ℚ) b2
  have a1 := congrArg (derivative ℚ) a
  have a2 := congrArg (derivative ℚ) a1
  have c1 := congrArg (derivative ℚ) c
  have c2 := congrArg (derivative ℚ) c1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_zero, Derivation.map_one_eq_zero, Derivation.map_natCast,
    derivative_X, dnum, mul_one, mul_zero, add_zero, zero_add, sub_zero,
    Nat.cast_ofNat, Nat.reduceSub] at b1 b2 b3 a1 a2 c1 c2
  have ode : (855*X^11 + 1614*X^10 + 198*X^9 + 206*X^8 - 272*X^7 - 1118*X^6 + 298*X^5 + 290*X^4 -
        87*X^3) * (derivative ℚ (derivative ℚ (derivative ℚ G))) +
      (12474*X^10 + 25686*X^9 + 396*X^8 + 306*X^7 - 1956*X^6 - 12654*X^5 + 3396*X^4 + 2790*X^3 -
        774*X^2) * (derivative ℚ (derivative ℚ G)) +
      (44064*X^9 + 101916*X^8 - 8748*X^7 - 8016*X^6 - 1092*X^5 - 32772*X^4 + 8748*X^3 + 4920*X^2 -
        972*X) * (derivative ℚ G) +
      (33804*X^8 + 88452*X^7 - 16596*X^6 - 13200*X^5 + 3516*X^4 - 13548*X^3 + 3372*X^2 - 1320*X + 1152) * G =
      5904*X^4 - 708*X^3 - 48*X^2 - 1140*X + 1152 := by
    have nz : (8 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) nz)
    linear_combination
      (X*(X + 1)*(3*X - 1)*(X^2 + 1)*(3*X^2 - 1)*(95*X^2 + 116*X - 87)) * b3 +
      (-X*(X - 1)*(X^2 + 1)*(3*X^2 - 1)*(95*X^2 + 116*X - 87)) * a2 +
      (X*(X + 1)*(3*X - 1)*(95*X^2 + 116*X - 87)) * c2 +
      (6*(369*X^8 + 1053*X^7 - 330*X^6 - 361*X^5 + 218*X^4 + 127*X^3 - 30*X^2 - 115*X + 45)) * b2 +
      (-6*(123*X^7 + 336*X^6 - 412*X^5 + 329*X^4 - 9*X^3 - 94*X^2 - 70*X + 45)) * a1 +
      (-6*(162*X^4 + 187*X^3 - 27*X^2 - 115*X + 45)) * c1 +
      (-12*X*(369*X^6 + 561*X^5 + 3*X^4 - 158*X^3 + 147*X^2 - 115*X + 45)) * b1 +
      (6*(123*X^6 - 279*X^5 - 225*X^4 + 382*X^3 - 171*X^2 - 115*X + 45)) * a +
      (468*X^3) * c +
      (12*(369*X^6 + 69*X^5 + 213*X^4 + 22*X^3 + 117*X^2 - 115*X + 45)) * b
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
