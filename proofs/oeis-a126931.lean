import OMAStatements.S_oeis_a126931
import Mathlib

open PowerSeries Finset OMA.S_oeis_a126931
abbrev F := mk a
theorem OMA.solution : type_of% @OMA.S_oeis_a126931.main := fun
  | n+3, _ => by
    have hW : F = 1 + X * (6 • F - 3 • (F * F) + X * (10 • (F * F))) := by
      ext (_|_|n) <;> simp [a, coeff_mul _ F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, -nsmul_eq_mul]
    have h := congr(d⁄dX ℤ $hW)
    simp [-nsmul_eq_mul] at h
    let U := d⁄dX ℤ (X * F)
    have E := congr(coeff (n+3) $(show 3 • U + X * (X * (12 • F - 12 • U + X * (40 • U)) - 10 • F - 10 • U) = 1 + 1 + 1 - 2 • X by
      simp [U]
      linear_combination (3*X-28*X^2+60*X^3+(2*X^2*(3-10*X)^2)*F) * h + (3-2*X+(-4*X^2*(3-10*X)^2)*d⁄dX ℤ F+(-18*X+180*X^2-400*X^3)*F) * hW))
    simp [U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
    linarith
