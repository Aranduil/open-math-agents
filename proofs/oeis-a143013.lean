import OMAStatements.S_oeis_a143013
import Mathlib

open PowerSeries Finset OMA.S_oeis_a143013
abbrev F := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a143013.main := fun
  | n+3, _ => by
    have hW : F = 1 + X * (1 + F + X * (F * F)) := by
      ext (_|_|n) <;> simp [a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
    have h := congr(d⁄dX ℤ $hW)
    simp at h
    let U := d⁄dX ℤ (X * F)
    have E := congr(coeff (n+3) $(show X * (2 • U + F + X * (3 • U + X * (4 • U - 2 • F))) - F - U = X^2 - 1 - 1 - 3 • X by
      simp [U]
      linear_combination (-X+X^2+2*X^3*F) * h + (-2-4*X^3*d⁄dX ℤ F-4*X^2*F) * hW))
    simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
    linarith
