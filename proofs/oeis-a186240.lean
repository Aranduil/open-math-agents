import OMAStatements.S_oeis_a186240

open PowerSeries

private noncomputable def eulerD (f : ℚ⟦X⟧) := X * derivative ℚ f

private theorem coeffEulerD (j : ℕ) (f : ℚ⟦X⟧) : coeff j (eulerD f) = j * coeff j f := by
  cases j <;> simp [eulerD, coeff_derivative, mul_comm]

-- For Y=XG implicit differentiation takes place over the unit
-- D=1-X(1+2Y+9Y²), so only its cube has to be cleared.
private theorem differential (Y : ℚ⟦X⟧) (root : Y = X*(1+Y+Y^2+3*Y^3)) :
    (12+277*X-930*X^2-724*X^3-5304*X^4)*eulerD (eulerD Y)
      + (6-191*X-30*X^2-668*X^3-5304*X^4)*eulerD Y
      + (144*X^2-162*X)*Y = 18*X-16*X^2 := by
  let D := 1-X*(1+2*Y+9*Y^2)
  have first : D*eulerD Y = Y := by
    have d := congrArg (derivative ℚ) root
    simp [← map_ofNat C] at d
    simp only [map_ofNat] at d
    unfold eulerD D
    linear_combination X*d - root
  have second : D*eulerD (eulerD Y) = (2-D)*eulerD Y + X*(2+18*Y)*(eulerD Y)^2 := by
    have d := congrArg (derivative ℚ) first
    simp [D, eulerD, ← map_ofNat C] at d
    simp only [map_ofNat] at d
    simp [eulerD, D]
    linear_combination X*d
  have clearD : D^3*eulerD (eulerD Y) = (2-D)*D*Y + X*(2+18*Y)*Y^2 := by
    linear_combination D^2*second + ((2-D)*D + X*(2+18*Y)*(D*eulerD Y+Y))*first
  have hn : D ≠ 0 := by
    intro h
    simpa [D] using congrArg constantCoeff h
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  dsimp only [D] at first clearD ⊢
  linear_combination (12+277*X-930*X^2-724*X^3-5304*X^4)*clearD +
    (6-191*X-30*X^2-668*X^3-5304*X^4)*(1-X*(1+2*Y+9*Y^2))^2*first +
    (18 + X*(-70+18*Y+162*Y^2) + X^2*(102+2862*Y+12636*Y^2)
      + X^3*(-66+7560*Y-27216*Y^2-17496*Y^3-39366*Y^4)
      + X^4*(16-10440*Y+1080*Y^2+15552*Y^3+34992*Y^4))*root

theorem OMA.solution : type_of% @OMA.S_oeis_a186240.main := by
  intro G h n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have root : X*G = X*(1+X*G+(X*G)^2+3*(X*G)^3) := by
    linear_combination X*h
  have c := congrArg (coeff (k+5)) (differential _ root)
  simp [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_X_pow,
    coeffEulerD] at c ⊢
  linarith only [c]
