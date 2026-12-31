import OMAStatements.S_oeis_a346074
import Mathlib

open PowerSeries Finset OMA.S_oeis_a346074
theorem OMA.solution : type_of% @OMA.S_oeis_a346074.main := by
  rintro (_|_|_|_|_|_|n) _ <;> try omega
  let F := mk a
  have hW : F = mk (1:ℕ→ℤ) + X * (X * (X * (X * (X * (F * F))))) := by
    ext (_|_|_|_|_|n) <;> simp [F,a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  have hV : (1 - X) * (F - X ^ 5 * F ^ 2) = 1 := by
    linear_combination (1 - X) * hW + mk_one_mul_one_sub_eq_one ℤ
  have h := congr(d⁄dX ℤ $hV)
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (n+7) $(show X * (4 • F + U + X * (X * (4 • F + U + X * (X * (X * (X * (8 • F + 4 • U) - 4 • U - 6 • F)))) - 2 • U - 8 • F)) = 5 • X - 4 • X ^ 2 by
    simp [U] at h ⊢
    linear_combination (X^2*(1-X)*(1-2*X^5*F)) * h + (5*X-4*X^2+4*X^7*(1-X)*d⁄dX ℤ F+X^6*(10-12*X)*F) * hV))
  cases n <;> simp [F,U,coeff_derivative,coeff_X,-nsmul_eq_mul] at E ⊢ <;>
  linarith
