import OMAStatements.S_oeis_a176954

/-! Adapted from the generating function proof on main. Verify the
convolution and the second difference of its linear correction in
one coefficient calculation, then differentiate the square identity.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_oeis_a176954 PowerSeries Finset

def A := mk a
def T : ℤ⟦X⟧ := mk fun n => -(n+3)
noncomputable def B := 1 - X - 2*X*(1-X)*A
noncomputable def G : ℤ⟦X⟧ := 1 - 6*X + 5*X^2 + 16*X^3 - 12*X^4

theorem OMA.solution : type_of% @OMA.S_oeis_a176954.main := by
  have ⟨q, t⟩ : (A = 1 + X + X*(A*A) + X^2*T) ∧ (T = -3 + 2*X + 2*(X*T) - X^2*T) := by
    constructor <;> ext (_ | _ | n) <;>
      simp [← map_ofNat C, -eq_intCast, A, a, T, coeff_X_pow_mul', coeff_X, coeff_mul _ (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_add_distrib, sum_range] <;> ring
  intro n hn
  obtain ⟨_|m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  · decide +kernel
  have h := congrArg (coeff (m+6)) (show 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B by rw [← show B*B = G by rw [B, G]; linear_combination -4*X*(1-X)^2*q - 4*X^3*t]; simp; ring)
  simp [← map_ofNat C, A, B, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_derivative, coeff_X, -eq_intCast] at h ⊢
  linarith
