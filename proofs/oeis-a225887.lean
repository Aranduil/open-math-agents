import OMAStatements.S_oeis_a225887
import Mathlib

open PowerSeries Finset OMA.S_oeis_a225887
theorem OMA.solution : type_of% @OMA.S_oeis_a225887.main := by
  rintro (_|_|_|n) _ <;> try omega
  let F := mk a
  have hW : F = 1 + X * (5 • F - F * F + X * (6 • (F * F))) := by
    ext (_|_|n) <;> simp [F,a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, -nsmul_eq_mul]
  have h := congr(d⁄dX ℤ $hW)
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n+4) $(show X * (X * (12 • U + 3 • F + X * (X * (6 • U) - 17 • F - 37 • U)) - U) = 7 • X ^ 2 - X by
    simp [U,-nsmul_eq_mul] at h ⊢
    linear_combination (-X^2+11*X^3-30*X^4+(-2)*X^3*(1-6*X)^2*F) * h + (-X+7*X^2+4*X^3*(1-6*X)^2*d⁄dX ℤ F+(2*X^2-36*X^3+144*X^4)*F) * hW))
  simp [F,U,coeff_derivative,coeff_X,-nsmul_eq_mul,-Derivation.leibniz] at E ⊢
  linarith
