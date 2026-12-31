import OMAStatements.S_oeis_a127755
import Mathlib

open Matrix Nat OMA.S_oeis_a127755

-- triangle = D⁻¹ * U with U a unit lower-triangular integer matrix and D the diagonal denominator matrix, so its inverse is U⁻¹ * D.
theorem OMA.solution : type_of% @OMA.S_oeis_a127755.main := fun N i j => by
  let f := algebraMap ℤ ℚ
  let U := of fun r c : Fin (N + 1) => if c.1 ≤ r ∧ r.1 ≤ 2 * c then (1 : ℤ) else 0
  have h : IsUnit U.det := by
    rw [U.det_of_isLowerTriangular fun r c h => if_neg (by simp_all)]
    simp [U, two_mul]
  use U⁻¹ i j * factorial j.1
  rw [inv_eq_left_inv (B := f.mapMatrix U⁻¹ * .diagonal (factorial ·))]
  · simp [mul_diagonal]
  rw [mul_assoc, show diagonal _ * triangle N = f.mapMatrix U by
    ext
    simp [triangle, U, factorial_ne_zero], ← map_mul, U.nonsing_inv_mul h, map_one]
