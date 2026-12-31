import OMAStatements.S_oeis_a400218
import Mathlib

open OMA.S_oeis_a400218 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a400218.main := by
  have w (n : ℕ) : (v (n+3)).2.2 = -(v (n+2)).2.2/3 + (v (n+1)).2.2/3 + (v n).2.2 := by
    induction n with
    | zero => norm_num [v]
    | succ n ih =>
      simp [v, step] at ih ⊢
      linarith
  ext (_ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [mul_sub, mul_add, ← mul_assoc, pow_succ, coeff_X, a, w, v, step,
      ← map_ofNat (C : ℚ →+* _)] <;>
    (try split_ifs) <;> first | omega | ring
