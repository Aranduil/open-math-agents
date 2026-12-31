import OMAStatements.S_oeis_a186239

open PowerSeries

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186239.main := by
  intro G h n hn
  have z (j : ℕ) [j.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat j) = 0 := Derivation.map_natCast _ j
  have d := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz,Derivation.leibniz_pow,z] at d
  let Q : ℚ⟦X⟧ := 83*X^3+14*X^2+23*X-8
  have r : X*Q*d⁄dX ℚ G = 2*X^2*(17*X+1)*G^2 + (-83*X^3-5*X^2-30*X+12)*G + 2*(5*X-6) := by
    apply mul_left_cancel₀ (show -6*X^3*G^2-2*X^2*G+(1-X) ≠ 0 from
      ne_of_apply_ne constantCoeff (by simp))
    dsimp [Q]
    linear_combination X*(83*X^3+14*X^2+23*X-8)*d -
      2*(51*G*X^3+3*G*X^2+5*X^2-11*X+6)*h
  dsimp [Q] at r
  have t := congrArg (d⁄dX ℚ) r
  simp [Derivation.leibniz,Derivation.leibniz_pow,z] at t
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := congrArg (coeff (m+4)) (show (-1411*X^6 - 321*X^5 - 405*X^4 + 113*X^3 + 8*X^2) * d⁄dX ℚ (d⁄dX ℚ G) +
      (-5644*X^5 - 1248*X^4 - 1236*X^3 + 248*X^2 + 28*X) * d⁄dX ℚ G +
      (-2822*X^4 - 606*X^3 - 366*X^2 - 50*X + 12) * G =
      12 - 10*X by
    apply mul_left_cancel₀ (show Q ≠ 0 from ne_of_apply_ne constantCoeff (by simp [Q,← map_ofNat C]))
    dsimp [Q]
    linear_combination -X*(17*X+1)*(83*X^3+14*X^2+23*X-8)*t +
      (-4*G*X^2*(17*X+1)^2 + 1411*X^4-34*X^3+103*X^2-16*X+8)*r +
      4*X*(17*X+1)^3*h)
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul,sub_mul,mul_assoc,← map_ofNat C,coeff_X_pow_mul',
      coeff_derivative] at e ⊢ <;> linear_combination e
