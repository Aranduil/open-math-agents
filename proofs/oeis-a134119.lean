import OMAStatements.S_oeis_a134119
import Mathlib

open OMA.S_oeis_a134119 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a134119.main := by
  have A (n : ℕ) : a n = (n:ℤ)^2/(10:ℕ) - ((n:ℤ)-1)^2/(10:ℕ) := by
    rw [a, ← Rat.floor_intCast_div_natCast, ← Rat.floor_intCast_div_natCast]
    push_cast
    rfl
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|m) <;>
    simp [coeff_X_pow_mul', coeff_mul_X_pow', coeff_succ_mul_X, coeff_X_pow, A] <;>
    ring_nf <;> omega
