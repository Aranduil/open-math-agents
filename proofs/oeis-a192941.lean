import OMAStatements.S_oeis_a192941

open Polynomial OMA.S_oeis_a192941

theorem OMA.solution : type_of% @OMA.S_oeis_a192941.main := by
  rintro (_|_|k) _ <;> try omega
  simp only [a,←smul_eq_mul,←coeff_smul,←coeff_add,←smul_modByMonic,←add_modByMonic]
  convert coeff_zero 0 using 2
  rw [modByMonic_eq_zero_iff_dvd (by monicity!)]
  use 4 * p k
  simp [p, Finset.prod_Icc_succ_top, smul_eq_C_mul]; ring
