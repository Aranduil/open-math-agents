import OMAStatements.S_oeis_a080894
import Mathlib

-- Credit: @SSmurf (first proof, #41269), @czm111111 (shorter proof).
-- Source: https://oeis.org/A080894, recurrence by R. J. Mathar.
-- The Euler operator, exponential rule and coefficient argument follow the original proof.

open PowerSeries OMA.S_oeis_a080894

private noncomputable def E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private lemma coeff_E (n : ℕ) (f : ℚ⟦X⟧) : coeff n (E f) = n * coeff n f := by
  change coeff n (X * (d⁄dX ℚ f)) = _
  cases n <;> simp [coeff_zero_eq_constantCoeff_apply, coeff_derivative, mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := fun
  | M, hm, k+3, _ => by
    let t := X*M
    let F := (exp ℚ).subst t
    have q : t = X*(1+t+t^2) := by unfold t; linear_combination X*hm
    have hf : E F = E t * F := by
      have hz : constantCoeff t = 0 := by simp [t]
      simp [F, E, Derivation.smul_apply, derivative_subst (HasSubst.of_constantCoeff_zero' hz),
        derivative_exp, mul_comm, mul_left_comm]
    have ex : E X = X := by simp [E, Derivation.smul_apply]
    have z (n : ℕ) [n.AtLeastTwo] : E (OfNat.ofNat n) = 0 := E.map_natCast n
    have dq := congrArg E q
    simp [Derivation.leibniz, ex] at dq
    let P : ℚ⟦X⟧ := 1-2*X-3*X^2
    have u : P * E F - 2*X*F + (1-X)*(t*F) = 0 := by
      unfold P
      rw [hf]
      linear_combination (1-X-2*X*t)*F*(dq-q) + (4*X*E t+2)*F*q
    -- Eliminate tF, then differentiate once more to obtain a recurrence of width four.
    have l : X*(1-X)*P * E (E F) + ((1-X^2)*P - 4*X^3) * E F - X*(1+X)*F = 0 := by
      apply mul_left_cancel₀ (show P ≠ 0 by
        intro h
        simpa [P] using congrArg constantCoeff h)
      unfold P at *
      have du := congrArg E u
      simp [Derivation.leibniz, ex, z] at du
      linear_combination (1-X)*(X*(1-2*X-3*X^2)*du -
        (1-X)*(X*(1+t)*u + (1-X)*F*q - X*(1-2*X-3*X^2)*hf)) - (3*X^4+2*X-1)*u
    unfold P at l
    have dl := congrArg E l
    simp [Derivation.leibniz, ex, z] at dl
    have h : (C 3 * E F - C 2 * E (E F)) +
        X * (-F + C 3 * E F + C 3 * E (E F) - C 2 * E (E (E F))) +
        X^2 * (C 9 * E F + C 14 * E (E F) + C 4 * E (E (E F))) +
        X^3 * (C 15 * E F + C 21 * E (E F) + C 6 * E (E (E F))) = 0 := by
      apply mul_left_cancel₀ (show (1-X : ℚ⟦X⟧) ≠ 0 by
        intro e
        simpa using congrArg constantCoeff e)
      simp only [map_ofNat]
      linear_combination 3*l - 2*dl
    have e := congrArg (coeff (k+3)) h
    simp [pow_succ, mul_assoc, coeff_E] at e
    simp [a, F, t, Nat.factorial_succ] at e ⊢
    linear_combination ((k+2)*(k+1)*(k.factorial : ℚ)) * e
