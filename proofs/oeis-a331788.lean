import OMAStatements.S_oeis_a331788
import Mathlib

open OMA.S_oeis_a331788 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a331788.main := by
  have step (n : ℕ) : a (n+10) = 10 * a (n+1) + 9 := by
    simp [a, Nat.add_div_right, pow_succ]
    ring
  have h (n : ℕ) : a (n+11) = a (n+10) + 10 * a (n+2) - 10 * a (n+1) := by
    linarith [step (n+1), step n]
  constructor
  · rw [show ((1 - X) * (1 - 10 * X ^ 9) : ℤ⟦X⟧) = 1 - X - 10*X^9 + 10*X^10 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | norm_num [a]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
