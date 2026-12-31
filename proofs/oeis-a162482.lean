import OMAStatements.S_oeis_a162482

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a162482.main := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hW : ((1-X)^3 - X - 2*X^2*G)^2 = 1-8*X+18*X^2-26*X^3+17*X^4-6*X^5+X^6 := by
    rw [hG]
    linear_combination hT
  have h := congrArg (derivative ℚ) hW
  simp [← map_ofNat C] at h
  simp only [map_ofNat] at h
  have E : -4*(X*(X*((1-8*X+18*X^2-26*X^3+17*X^4-6*X^5+X^6)*derivative ℚ G)))
      - 8*(X*((1-8*X+18*X^2-26*X^3+17*X^4-6*X^5+X^6)*G))
      + 2*(X*(X*((-8+36*X-78*X^2+68*X^3-30*X^4+6*X^5)*G))) + 8*X - 24*X^3 + 16*X^4 = 0 :=
    by linear_combination ((1-X)^3-X-2*X^2*G)*h +
      2*(3*(1-X)^2+1+4*X*G+2*X^2*derivative ℚ G)*hW
  simp only [← map_ofNat (C (R := ℚ))] at E
  have c := congrArg (coeff (m+7)) E
  rcases m with _ | m <;>
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢ <;>
  linear_combination (-1/4 : ℚ) * c
