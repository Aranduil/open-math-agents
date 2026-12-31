import OMAStatements.S_oeis_a290265
import Mathlib

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

private theorem xd (F : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative ℚ F) = k * coeff k F := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290265.main := by
  intro T m B hT _ hm hB a ha n hn
  -- Both series are linear in the same square root.
  have dt := congrArg (derivative ℚ) hT
  have dm := congrArg (derivative ℚ) hm
  have db := congrArg (derivative ℚ) hB
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dm db
  have r : 2*(1-2*X-3*X^2)*derivative ℚ T + (2+6*X)*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have rm : (1-2*X-3*X^2)*(X*derivative ℚ m) + (2-3*X-3*X^2)*m = 2 := by
    have nz : (4*X : ℚ⟦X⟧) ≠ 0 := by simp [X_ne_zero, ← map_ofNat (C : ℚ →+* _)]
    apply mul_left_cancel₀ nz
    linear_combination 2*(1-2*X-3*X^2)*dm + 2*(1+3*X)*hm - r
  have rb : (1-2*X-3*X^2)*derivative ℚ B = 2*B-1 := by
    have nz : (4*(1-3*X) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have e := congrArg constantCoeff h
      norm_num [map_ofNat] at e
    apply mul_left_cancel₀ nz
    linear_combination 2*(1-2*X-3*X^2)*db + 2*(1+3*X)*hB + r
  have u (k : ℕ) : ((k : ℚ)+4)*coeff (k+2) m =
      (2*k+5)*coeff (k+1) m + (3*k+3)*coeff k m := by
    have e := congrArg (coeff (k+2)) rm
    simp [sub_mul, sq, mul_assoc, ← map_ofNat (C : ℚ →+* _), xd, coeff_derivative] at e
    linear_combination e
  have v (k : ℕ) : -((k : ℚ)+2)*coeff (k+2) B +
      (2*k+4)*coeff (k+1) B + 3*k*coeff k B = 0 := by
    have e := congrArg (coeff (k+1)) rb
    simp [sub_mul, sq, mul_assoc, ← map_ofNat (C : ℚ →+* _), xd, coeff_derivative] at e
    linear_combination -e
  -- Combine seven shifts of u and three of v, with the latter indexed by parity.
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+8 ∨ n = 2*k+9 := ⟨(n-8)/2, by omega⟩
  all_goals
    have half (j : ℕ) : 1+(2*k+j)/2 = k+(1+j/2) := by omega
    have even : 1+(2*k)/2 = k+1 := by omega
    simp only [ha, Nat.reduceSubDiff, half, even, Nat.reduceDiv, Nat.reduceAdd]
  · let z : ℚ := 2*k+8
    linear_combination (norm := (dsimp [z]; push_cast; ring))
      -((z+1)*(16*z-47)) * u (2*k+6) + (-41*z^2+245*z-141)*u (2*k+5) +
      3*(3*z^2+74*z-140)*u (2*k+4) + 2*(41*z^2-163*z+72)*u (2*k+3) +
      (94*z^2-441*z+725)*u (2*k+2) + 3*(41*z^2-245*z+299)*u (2*k+1) +
      3*(z-6)*(23*z-82)*u (2*k) -
      (1458 + 900 * (k : ℚ) + 128 * (k : ℚ) ^ 2) * v (k+3) -
      (-8352 - 5096 * (k : ℚ) - 784 * (k : ℚ) ^ 2) * v (k+2) -
      (-7410 - 7708 * (k : ℚ) - 1904 * (k : ℚ) ^ 2) * v (k+1)
  · let z : ℚ := 2*k+9
    linear_combination (norm := (dsimp [z]; push_cast; ring))
      -((z+1)*(16*z-47)) * u (2*k+7) + (-41*z^2+245*z-141)*u (2*k+6) +
      3*(3*z^2+74*z-140)*u (2*k+5) + 2*(41*z^2-163*z+72)*u (2*k+4) +
      (94*z^2-441*z+725)*u (2*k+3) + 3*(41*z^2-245*z+299)*u (2*k+2) +
      3*(z-6)*(23*z-82)*u (2*k+1) -
      (962 + 1072 * (k : ℚ) + 200 * (k : ℚ) ^ 2) * v (k+3) -
      (-19600 - 13208 * (k : ℚ) - 2208 * (k : ℚ) ^ 2) * v (k+2) -
      (-2250 - 2328 * (k : ℚ) - 552 * (k : ℚ) ^ 2) * v (k+1)
