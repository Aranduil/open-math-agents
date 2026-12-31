import OMAStatements.S_oeis_a177181

open OMA.S_oeis_a177181 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177181.main := fun
  | 5, _ => by decide +kernel
  | m+6, _ => by
    let A := mk a
    let T : ℤ⟦X⟧ := mk fun n => -n-3
    let B := 1-X-2*X*(1-X)*A
    let G : ℤ⟦X⟧ := 1-6*X-11*X^2+48*X^3-28*X^4
    have q : A = 1 + 5*X + X*(A*A) + X^2*T := by
      ext (_|_|n) <;> simp [←map_ofNat C,-eq_intCast,A,a,T,coeff_X_pow_mul',coeff_mul _ (mk a),Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_add_distrib,sum_range]
      ring
    have t : T - 2*(X*T) + X^2*T = 2 * X - 3 := by
      ext (_|_|n) <;> simp [←map_ofNat C,-eq_intCast,T,coeff_X_pow_mul'];ring
    have s : B*B=G := by unfold B G; linear_combination -4*X*(1-X)^2*q-4*X^3*t
    have h := congr(coeff (m+6) $(show 2*G*d⁄dX ℤ B=d⁄dX ℤ G*B by rw [←s];simp;ring))
    simp [←map_ofNat C,-eq_intCast,A,B,G,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative,coeff_X] at h ⊢
    linarith
