import OMAStatements.S_oeis_a119975

open OMA.S_oeis_a119975 PowerSeries

-- Keep the two Bessel series separate. They satisfy a first-order system.
private theorem pair (n : ℕ) :
    ((n : ℚ) + 1) * b0 (n + 1) = 4 * b1 n ∧ ((n : ℚ) + 2) * b1 (n + 1) = 2 * b0 n := by
  obtain ⟨k, h⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases h with rfl | rfl <;>
    simp [b0, b1, Nat.even_iff, Nat.odd_iff, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1 + 1) % 2 = 0 by omega, Nat.factorial_succ, pow_succ] <;> field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a119975.main := by
  let U := exp ℚ * mk b0
  let V := exp ℚ * mk b1
  have du : d⁄dX ℚ U = U + 4 * V := by
    have d : d⁄dX ℚ (mk b0) = 4 * mk b1 := by
      ext k
      simp [coeff_derivative, ← map_ofNat C]
      linear_combination (pair k).1
    simp [U, V, derivative_exp, d]
    ring
  have dv : X * d⁄dX ℚ V + V = X * (V + 2 * U) := by
    have d : X * d⁄dX ℚ (mk b1) + mk b1 = X * (2 * mk b0) := by
      ext (_ | k)
      · simp [b1]
      · simp [coeff_derivative, ← map_ofNat C]
        linear_combination (pair k).2
    simp [U, V, derivative_exp]
    linear_combination exp ℚ * d
  rintro (_ | _ | _ | m) hn <;> try omega
  have p (k : ℕ) := congrArg (coeff k) du
  have q (k : ℕ) := congrArg (coeff (k + 1)) dv
  simp [coeff_derivative, ← map_ofNat C] at p q
  have split (k : ℕ) : a k = k.factorial * (coeff k U + coeff k V) := by
    simp [a, U, V, mul_add]
  simp [split, Nat.factorial_succ]
  have := p m
  have := p (m + 1)
  have := p (m + 2)
  have := q m
  have := q (m + 1)
  have := q (m + 2)
  push_cast at *
  grind (ematch := 0) (splits := 0)
