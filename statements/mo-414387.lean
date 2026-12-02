import Mathlib

/-!
# Do small damped Fourier coefficients force equidistribution of the angles?

Source: https://mathoverflow.net/questions/414387
Credit: @Aranduil

In each finite configuration the origin occurs once, and the other points occur
in pairs with real parts θ and −θ. The scale M is comparable to the number N
of pairs with positive constants independent of the row. The same constant in
the exponential error bound applies to all tested frequencies in all sufficiently
large rows. Uniform distribution modulo 2π is stated using continuous periodic
test functions, with normalized Lebesgue measure on one period. The source's
example with a growing parameter X motivates the interpretation by finite rows.
-/

namespace OMA.S_mo_414387

open Filter Finset
open scoped Topology BigOperators

/-- Average of a test function over the anchor and the N symmetric pairs. -/
noncomputable def angularAverage (N : ℕ) (angle : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  (f 0 + ∑ j ∈ range N, (f (angle j) + f (-(angle j)))) / (2 * N + 1)

theorem main :
    ∀ (height angle : ℕ → ℕ → ℝ) (M : ℕ → ℕ),
      (∀ N j, j < N → 0 < height N j ∧ 0 < angle N j) →
      (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ N : ℕ in atTop,
        l * N ≤ M N ∧ (M N : ℝ) ≤ u * N) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m < M N →
        |1 + 2 * ∑ j ∈ range N, Real.exp (-(height N j * m)) *
          Real.cos (angle N j * m)| ≤ C * Real.exp (-(m : ℝ))) →
      ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
        Tendsto (fun N => angularAverage N (angle N) f) atTop
          (𝓝 ((∫ t in (0 : ℝ)..(2 * Real.pi), f t) / (2 * Real.pi))) := by
  sorry

end OMA.S_mo_414387
