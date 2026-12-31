import OMAStatements.S_oeis_a003243

-- DuYeon. The original counterexample was formalized by @ceejcake.
open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003243.main) := by
  intro h
  apply_fun coeff 11 at h
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc,
    ← map_ofNat (C : ℤ →+* _), map_add, map_sub,
    coeff_mul_X_pow', coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_X_pow, coeff_C] at h
  norm_num at h
  exact absurd h (by decide)
