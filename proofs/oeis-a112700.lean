import OMAStatements.S_oeis_a112700

theorem OMA.solution : type_of% @OMA.S_oeis_a112700.main := by
  rintro (_|_|k) h <;> try omega
  have H := (k+1).succ_mul_centralBinom_succ
  zify [← succ_mul_catalan_eq_centralBinom] at H
  simp [OMA.S_oeis_a112700.a,Finset.sum_range_succ,add_assoc] at H ⊢
  exact mul_left_cancel₀ (by omega : (k:ℤ)+2 ≠ 0) (by linear_combination 6^(k+2) * H)
