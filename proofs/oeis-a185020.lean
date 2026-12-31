import OMAStatements.S_oeis_a185020

open OMA.S_oeis_a185020 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185020.main := by
  rintro (_|_|k) _
  repeat omega
  have r (j : ℕ) : ((j:ℤ)+2) * catalan (j+1) = 2*(2*j+1) * catalan j := by
    have h := Nat.succ_mul_centralBinom_succ j
    simp [← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  have r1 := r (k+1)
  simp [a, s, add_assoc] at r1 ⊢
  linear_combination (k+2:ℤ)*(6*s (k+1)+4*s k)*r1 + 4*(2*k+3:ℤ)*s (k+1)*r k
