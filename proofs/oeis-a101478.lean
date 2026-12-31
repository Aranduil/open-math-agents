import OMAStatements.S_oeis_a101478

open PowerSeries

-- D = (1-8X) d/dX acts polynomially on G.
private noncomputable def D (F : ℚ⟦X⟧) := (1-8*X) * d⁄dX ℚ F

theorem OMA.solution : type_of% @OMA.S_oeis_a101478.main := by
  intro G h0 hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : constantCoeff G = 0 := by simpa using h0
  have q : (1-G)^4 = (1-8*X)*(1+G)^4 := by linear_combination -8*hG
  have d1 : D G = 1-G^2 := by
    have d := congrArg (d⁄dX ℚ) q
    simp [← map_ofNat C] at d
    simp only [map_ofNat] at d
    apply mul_left_cancel₀ (a := 8*(1+G)^3)
    · intro hz
      simpa [hc, ← map_ofNat C] using congrArg constantCoeff hz
    unfold D
    linear_combination -(1-G)*d - 4*d⁄dX ℚ G*q
  have d2 : D (D G) = -2*G*(1-G^2) := by
    rw [d1]
    unfold D at *
    simp
    linear_combination 2*G*d1
  have d3 : D (D (D G)) = (6*G^2-2)*(1-G^2) := by
    rw [d2]
    unfold D at *
    simp [← map_ofNat C]
    simp only [map_ofNat]
    linear_combination (6*G^2-2)*d1
  have ode : X*D (D (D G))+(3-12*X)*D (D G)+44*X*D G+(12-48*X)*G = 48*X := by
    rw [d3, d2, d1]
    linear_combination 6*hG
  let E (F : ℚ⟦X⟧) := X*d⁄dX ℚ F
  have coeffE (j : ℕ) (F : ℚ⟦X⟧) : coeff j (E F) = j * coeff j F := by
    cases j <;> simp [E, coeff_derivative, mul_comm]
  have key : (1-24*X+192*X^2-512*X^3)*E (E (E G)) +
      (192*X^2-12*X-768*X^3)*E (E G) + (-1+12*X+12*X^2-352*X^3)*E G +
      (12*X^2-48*X^3)*G = 48*X^3 := by
    simp [E, D, ← map_ofNat C] at ode ⊢
    simp only [map_ofNat] at ode ⊢
    linear_combination X^2*ode
  have h := congrArg (coeff (m+4)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_X_pow, coeffE] at h ⊢
  linear_combination h