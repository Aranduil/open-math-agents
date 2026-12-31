import OMAStatements.S_oeis_a127767

open Matrix Nat OMA.S_oeis_a127767

-- triangle = diag(catalan)⁻¹ * U with U a unit lower-triangular integer matrix, so its inverse is U⁻¹ * diag(catalan).
theorem OMA.solution : type_of% @OMA.S_oeis_a127767.main := fun N i j => by
  let f := algebraMap ℤ ℚ
  let U := of fun r c : Fin (N + 1) => if c.1 ≤ r ∧ r.1 ≤ 2 * c then (1 : ℤ) else 0
  have h : IsUnit U.det := by
    rw [U.det_of_isLowerTriangular fun r c h => if_neg (by simp_all)]
    simp [U, two_mul]
  have c k := right_ne_zero_of_mul (succ_mul_catalan_eq_centralBinom k ▸ k.centralBinom_ne_zero)
  use U⁻¹ i j * catalan j
  rw [inv_eq_left_inv (B := f.mapMatrix U⁻¹ * .diagonal (catalan ·))]
  · simp [mul_diagonal]
  rw [mul_assoc, show diagonal _ * triangle N = f.mapMatrix U by
    ext
    simp [triangle, U, c], ← map_mul, U.nonsing_inv_mul h, map_one]
