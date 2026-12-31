import OMAStatements.S_oeis_a114190

open PowerSeries

-- Rationalize G and take a second difference of the recurrence for sqrt(1+8X).
theorem OMA.solution : type_of% @OMA.S_oeis_a114190.main := fun
  | S, c, G, s, _, h, a, m+5, _ => by
    have d := congrArg (d⁄dX ℚ) (by linear_combination s : S*S = 1+X+X+X+X+X+X+X+X)
    simp [Derivation.leibniz] at d
    have r k := congrArg (coeff (k+2)) (show 2 • d⁄dX ℚ S + 16 • (X * d⁄dX ℚ S) = 8 • S by
      linear_combination S*d - 2*d⁄dX ℚ S*s)
    have g k := congrArg (coeff (k+5)) (show
        (8*X^2 + 16*X^4 - 8*X^5)*G = 12*X^2 + 4*X^3 + (-4*X^2 + 4*X^3)*S by grind)
    simp [coeff_derivative, coeff_X, pow_succ, mul_assoc, add_mul, sub_mul,
      ← map_ofNat (C (R := ℚ)), -nsmul_eq_mul] at r g ⊢
    linear_combination (norm := (push_cast; ring)) ((m+5)*g (m+2) + (7*m+25)*g (m+1) - (8*m+12)*g m)/8 -
      (r (m+2) - 2*r (m+1) + r m)/4
