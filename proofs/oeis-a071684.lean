import OMAStatements.S_oeis_a071684

-- Problem: A071684: Number of plane trees with n edges and having an odd number of leaves (Mathar's recurrence).
-- Upstream: formal-conjectures statements/oeis-a071684.lean:0 (declaration OMA.S_oeis_a071684.main)
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a071684.main := by
  intro T W G hT _ hW _ hG _ n hn
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := Derivation.map_natCast (derivative ℚ) 4
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, sq, d4] at dt dw
  have t : 2*((1-4*X)*d⁄dX ℚ T + 2*T) = 0 := by
    linear_combination T*dt - 2*d⁄dX ℚ T*hT
  have w : 2*((1+4*X^2)*d⁄dX ℚ W - 4*X*W) = 0 := by
    linear_combination W*dw - 2*d⁄dX ℚ W*hW
  have g (k : ℕ) : coeff k G =
      (coeff (k+1) W - coeff (k+1) T - (if k = 0 then 2 else 0))/4 := by
    have e := congrArg (coeff (k+1)) hG
    simp [mul_assoc, ← map_ofNat C, coeff_C] at e
    linear_combination e/4
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let z : ℚ := m+4
  -- Take coefficients of both differential equations in the final combination.
  have u (k : ℕ) := congrArg (coeff (k+1)) t
  have v (k : ℕ) := congrArg (coeff (k+2)) w
  simp [Nat.reduceSubDiff,g]
  linear_combination (norm := (simp [z,add_mul,sub_mul,sq,mul_assoc,← map_ofNat C,coeff_derivative]; split <;> (try subst m) <;> ring))
    (z*(10*z-37) * (v (m+2) - u (m+3)) +
      2*(5*z^2-42*z+91)*v (m+1) - 4*(2*z-7)*(25*z-51)*v m -
      2*(25*z^2-126*z+128)*u (m+2) - 4*(10*z^2-47*z+27)*u (m+1) -
      8*(z-4)*(25*z-51)*u m)/8
