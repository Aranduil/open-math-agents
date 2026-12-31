import OMAStatements.S_oeis_a187256
import Mathlib

open PowerSeries Finset OMA.S_oeis_a187256
theorem OMA.solution : type_of% @OMA.S_oeis_a187256.main := by
  rintro (_|_|_|_|n) _ <;> try omega
  let F := mk a
  have hW : F = 1 + X * (F + F + X * (F * F - F)) := by
    ext (_|_|n) <;> simp [F,a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
    ring
  have h := congr(d⁄dX ℤ $hW)
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n+5) $(show X * (X * (4 • U + 2 • F + X * (X * (4 • U - 2 • F + X * (F - U)) - 2 • U)) - F - U) = 2 • X ^ 3 - 2 • X by
    simp [U] at h ⊢
    linear_combination (-X^2+2*X^3-X^4+2*X^4*F) * h + (-2*X+2*X^3-4*X^4*d⁄dX ℤ F-4*X^3*F) * hW))
  simp [F,U,coeff_derivative,coeff_X,-nsmul_eq_mul,-Derivation.leibniz] at E ⊢
  linarith
