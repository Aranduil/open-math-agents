import OMAStatements.S_oeis_a128726

open PowerSeries OMA.S_oeis_a128726

theorem OMA.solution : type_of% @OMA.S_oeis_a128726.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  -- After clearing the denominator, differentiate once to eliminate the square root.
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V*S) :
      2*R*V*d⁄dX ℚ (B-P) = (2*R*d⁄dX ℚ V + V*d⁄dX ℚ R)*(B-P) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  have h2 := congrArg (d⁄dX ℚ) h
  have h3 := congrArg (d⁄dX ℚ) h2
  simp [R, ← map_ofNat C] at h h2 h3
  simp only [map_ofNat] at h h2 h3
  have q : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))*(8*X^2-52*X^3+64*X^4-20*X^5) +
      d⁄dX ℚ (d⁄dX ℚ A)*(-24*X+24*X^2+140*X^3-100*X^4) +
      d⁄dX ℚ A*(32-24*X-8*X^2-80*X^3) +
      A*(16) = 0 := by
    apply mul_left_cancel₀ (show (16 - 448 * X + 5416 * X ^ 2 - 37144 * X ^ 3 + 160105 * X ^ 4 - 455938 * X ^ 5 + 882765 * X ^ 6 - 1184256 * X ^ 7 + 1112958 * X ^ 8 - 734252 * X ^ 9 + 336974 * X ^ 10 - 104936 * X ^ 11 + 21065 * X ^ 12 - 2450 * X ^ 13 + 125 * X ^ 14 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (4 * X ^ 2 - 68 * X ^ 3 + 445 * X ^ 4 - 1420 * X ^ 5 + 2363 * X ^ 6 - 2140 * X ^ 7 + 1051 * X ^ 8 - 260 * X ^ 9 + 25 * X ^ 10) * h3 + (-12 * X + 276 * X ^ 2 - 2291 * X ^ 3 + 8932 * X ^ 4 - 17755 * X ^ 5 + 18876 * X ^ 6 - 10721 * X ^ 7 + 3020 * X ^ 8 - 325 * X ^ 9) * h2 + (16 - 384 * X + 3688 * X ^ 2 - 16753 * X ^ 3 + 38493 * X ^ 4 - 47350 * X ^ 5 + 31066 * X ^ 6 - 10065 * X ^ 7 + 1225 * X ^ 8) * h
  have c := congrArg (coeff (k+2)) q
  rcases k with _ | _ | _ | k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢ <;>
  linarith
