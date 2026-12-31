import OMAStatements.S_oeis_a097192

/-!
The cancellation step follows the upstream proof by @AlfredMelson.
The Euler operator sends the coefficient of X^m to m times itself,
including m = 0. We simplify both coefficient cases in the same step.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097192.main := by
  rintro G _ hG (_ | m) hn
  · omega
  have hd := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, ← map_ofNat C] at hd
  simp only [map_ofNat] at hd
  have key : 9 * d⁄dX ℚ G = 216 * G + 243 * (X * d⁄dX ℚ G) := by
    linear_combination G * (1 - 27 * X) * hd -
      (9 * ((1 - 27 * X) * d⁄dX ℚ G - 24 * G)) * hG
  apply_fun coeff m at key
  cases m <;> simp [← map_ofNat C, coeff_derivative] at key ⊢ <;> linarith
