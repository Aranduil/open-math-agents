import OMAStatements.S_oeis_a003237

open OMA.S_oeis_a003237 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003237.main) := by
  intro h
  ring_nf at h
  have e := congrArg (coeff 12) h
  simp [-eq_intCast, ← map_ofNat C, coeff_mul_X_pow', coeff_mul_C, coeff_X_pow, coeff_X] at e
  revert e
  decide
