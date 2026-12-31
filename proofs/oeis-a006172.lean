import OMAStatements.S_oeis_a006172

-- Credit: @agchua (original proof), @hb6026-blip (coefficient proof in factored form).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1f6efc1c92d3a29c8cb3d15540f9bbf40d588c06/proofs/oeis-a006172.lean
-- Source: https://oeis.org/A006172 (Berselli's generating function, offset zero).
-- Each multiplication by X shifts the coefficients once. Keep the three
-- annihilating factors for 1, (-1)^n L(n) and F(2n+1) in place.
open OMA.S_oeis_a006172 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a006172.main := by
  constructor
  · intro h
    have := congrArg (coeff 0) h
    simp [← map_ofNat (C : ℚ →+* _), a, L] at this
  · have c (n m : ℕ) : (Nat.fib (2*n+(m+4)) : ℚ) =
        3*Nat.fib (2*n+(m+2)) - Nat.fib (2*n+m) := by
      simp only [← add_assoc, Nat.fib_add_two]
      push_cast
      ring
    ext (_ | _ | _ | _ | _ | n) <;>
      simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
        ← map_ofNat (C : ℚ →+* _), a, L, add_assoc, c] <;> ring
