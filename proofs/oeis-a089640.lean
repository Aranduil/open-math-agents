import OMAStatements.S_oeis_a089640
import Mathlib

open OMA.S_oeis_a089640 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a089640.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, ways]
    ring
  ring_nf
  ext (_|_|_|_|_|_|n) <;>
    simp [-eq_intCast, ← map_ofNat C, coeff_mul_X_pow', coeff_mul_C, coeff_X_pow, coeff_X, a, ways] <;> ring
