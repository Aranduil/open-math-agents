-- corrects: mo-183107
import Mathlib

/-!
# Boersma-Glasser differentiation formula for half-integer Bessel functions for all `n ≥ 1` (corrected edition)

Source: https://mathoverflow.net/questions/183107
Credit: @yhay81

Correction of `mo-183107` (originally submitted by @Genbox): the original statement checked the
Boersma-Glasser operator identity only for the three special cases `n ∈ {1, 2, 3}`. This corrected
edition generalizes the exact same identity to every integer `n ≥ 1`, for every real `a` and
every `z > 0`, keeping the exact definitions of `T` and `Kh` from `mo-183107`.

Conventions:
* `T a f z = f z - Real.sqrt (z ^ 2 + a ^ 2) / z * deriv f z`.
* Since Mathlib does not define the modified Bessel function `K`, for half-integer order `m + 1/2`
  `Kh m z` is its standard closed form
  `Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * ∑ k ∈ range (m + 1), (m + k)! / (k! * (m - k)!) / (2 * z) ^ k`
  (taken as the definition, as in `mo-183107`).
* Not stated: the question's request for a group-theoretic interpretation of the formula.
-/

namespace OMA.S_mo_183107_c2

/-- The operator `f ↦ f - (sqrt(z^2+a^2)/z) f'`. -/
noncomputable def T (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun z => f z - Real.sqrt (z ^ 2 + a ^ 2) / z * deriv f z

/-- Closed form of the modified Bessel function `K_(m+1/2)(z)`. -/
noncomputable def Kh (m : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) *
    ∑ k ∈ Finset.range (m + 1),
      ((m + k).factorial : ℝ) / ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (2 * z) ^ k

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ a z : ℝ, 0 < z →
    ((T a)^[n] (fun w => w ^ ((n : ℝ) - 1 / 2) * Kh (n - 1) w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by
  sorry

end OMA.S_mo_183107_c2
