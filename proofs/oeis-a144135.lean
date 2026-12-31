import OMAStatements.S_oeis_a144135
import Mathlib

open PowerSeries OMA.S_oeis_a144135 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144135.main := by
  have R (k : ℕ) : a (k+4) = 32 * a (k+3) - 258 * a (k+2) + 32 * a (k+1) - a k := by
    simp [a, gegenbauer, add_assoc]
    ring_nf
    field_simp
    ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact R k
  · suffices h : mk a * (X^2 - 16*X + 1)^2 = 1 by rw [mul_assoc, h, mul_one]
    ring_nf
    ext (_ | _ | _ | _ | k) <;>
      simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_succ_mul_X, coeff_one] <;>
      try (norm_num [a, gegenbauer]; done)
    linarith [R k]
