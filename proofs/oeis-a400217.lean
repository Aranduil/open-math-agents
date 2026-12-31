import OMAStatements.S_oeis_a400217
import Mathlib

open OMA.S_oeis_a400217 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a400217.main := by
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [mul_sub, mul_add, ← mul_assoc, pow_succ, coeff_X, a, v,
      ← map_ofNat (C : ℚ →+* _)] <;>
    (try split_ifs) <;> first | omega | ring
