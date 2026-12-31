import OMAStatements.S_oeis_a108475

open OMA.S_oeis_a108475 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a108475.main := by
  intro n
  rw [a, ← coeff_mk n (fun n => (pell (n+1)*pellLucas n : ℚ))]
  congr 1
  symm
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|m) <;>
    simp [mul_sub,mul_add,←map_ofNat C,←mul_assoc,coeff_mul_X_pow',
      mul_comm _ (C _),pell,pellLucas] <;> ring
