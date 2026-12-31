import OMAStatements.S_oeis_a157002
import Mathlib

open PowerSeries Finset OMA.S_oeis_a157002
abbrev F := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a157002.main := fun
  | n+4, _ => by
    have hW : F = 1 + X * (F * F - 1 + X * (F * F)) := by
      ext (_|_|n) <;> simp [a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
    have h := congr(d⁄dX ℤ $hW)
    simp at h
    let U := d⁄dX ℤ (X * F)
    have E := congr(coeff (n+4) $(show X * (3 • U - 3 • F + X * (4 • U + 2 • F + X * (6 • F - 4 • U + X * (2 • F - 4 • U)))) - U = 3 • X^2 - 1 by
      simp [U]
      linear_combination (-X-X^2+(2*X^2*(1+X)^2)*F) * h + (-1-2*X-(4*X^2*(1+X)^2)*d⁄dX ℤ F-(2*X+6*X^2+4*X^3)*F) * hW))
    simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
    linarith
