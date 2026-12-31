import OMAStatements.S_oeis_a032123

-- Credit: @ivillar (first proof, #24150), @Cameron-Lyons (#182099), @czm111111 (shorter proof).
-- Source: https://oeis.org/A032123, recurrence by R. J. Mathar.
-- Source: Tong Niu, https://arxiv.org/abs/2605.14213.
-- Split the two summands as in Niu. Here the certificate is a
-- common differential operator on their ordinary generating series.

open PowerSeries

noncomputable abbrev D := d⁄dX ℚ

lemma reciprocal (T U R : ℚ⟦X⟧) (i : T*U = 1) (s : T^2 = R) :
    2*R*D U + U*D R = 0 := by
  have h := congrArg D i
  rw [← s]
  simp at h ⊢
  linear_combination 2*T*h

theorem OMA.solution : type_of% @OMA.S_oeis_a032123.main := by
  intro T W G s a t b g _ n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  rw [coeff_zero_eq_constantCoeff_apply] at a b
  let U := T⁻¹
  let V := W⁻¹
  have i : T*U = 1 := PowerSeries.mul_inv_cancel _ (by simp [a])
  have j : W*V = 1 := PowerSeries.mul_inv_cancel _ (by simp [b])
  have e : U+V = 2*G := by
    apply mul_left_cancel₀ (show T*W ≠ 0 by
      intro z
      simpa [a,b] using congrArg constantCoeff z)
    linear_combination W*i + T*j - g
  have h := reciprocal T U _ i s
  have l := reciprocal W V _ j t
  have m := congrArg D h
  have p := congrArg D l
  have q : (1-4*X)*(1-4*X^2)*(1-2*X+4*X^2)*(2*D (D (U+V))) +
      (-4-16*X+96*X^2-128*X^3+160*X^4)*(2*D (U+V)) +
      (-4+40*X-32*X^2+32*X^3)*(2*(U+V)) = 0 := by
    simp [← map_ofNat C] at h l m p ⊢
    simp only [map_ofNat] at h l m p ⊢
    linear_combination (1-2*X+4*X^2)*((1-4*X^2)*m+(1-4*X)*p) +
      (2-20*X+16*X^2-16*X^3)*h + (-4-4*X+8*X^2)*l
  have c := congrArg (coeff (k+3)) q
  rcases k with _|_|k <;>
    simp [e, -coeff_zero_eq_constantCoeff, coeff_zero_X_mul, ← map_ofNat C, add_mul, sub_mul, pow_succ,
      mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢ <;>
    linear_combination c/4
