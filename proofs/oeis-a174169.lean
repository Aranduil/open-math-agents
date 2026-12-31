import OMAStatements.S_oeis_a174169
import Mathlib

open PowerSeries Finset OMA.S_oeis_a174169
abbrev F := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a174169.main := fun
  | n+4, _ => by
    have hW : F = 1 + X * (F + X * (F * F - F - F - F)) := by
      ext (_|_|n) <;> simp [a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
      ring
    have h := congr(d⁄dX ℤ $hW)
    simp at h
    let U := d⁄dX ℤ (X * F)
    have E := congr(coeff (n+4) $(show X * (2 • U + F + X * (X * (6 • U - 3 • F + X * (9 • F - 9 • U)) - 3 • U)) - F - U = 6 • X^2 - 1 - 1 by
      simp [U]
      linear_combination (-X+X^2-3*X^3+2*X^3*F) * h + (-2+6*X^2-4*X^3*d⁄dX ℤ F-4*X^2*F) * hW))
    simp [U, coeff_derivative, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
    linarith
