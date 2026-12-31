import Mathlib

/-!
# The exact Fourier restriction range for biradial functions

Source: Kinoshita, Lee, Oliveira e Silva and Shiraki,
"The Fourier restriction problem for biradial functions",
https://arxiv.org/abs/2610.27967, Theorem 1.1 and equation (1).
The paper proves this result; this is a statement formalization, not a new solution.
Formalization credit: @momiji555.

Write a = d-k and b = k, so the source's full dimensional range is a,b >= 2.
The parameters alpha and beta are 1/p and 1/q, including 0 for infinity.
Thus the conjugate restriction exponents p',q' are 1/(1-alpha),1/(1-beta).
The sphere measure is its (a+b-1)-dimensional Hausdorff measure; its fixed
positive normalization factor is immaterial to the existence of the constant C.
The Fourier convention is exactly exp(-i <x,xi>), as in the source.
-/

namespace OMA.S_arxiv_2610_27967

open MeasureTheory
open scoped ENNReal

abbrev Ambient (a b : ℕ) := EuclideanSpace ℝ (Fin a ⊕ Fin b)

/-- Equal squared radii in both Euclidean blocks give equal function values. -/
def IsBiradial {a b : ℕ} (f : Ambient a b → ℂ) : Prop :=
  ∀ x y,
    (∑ i : Fin a, x (Sum.inl i) ^ 2) = (∑ i : Fin a, y (Sum.inl i) ^ 2) →
    (∑ j : Fin b, x (Sum.inr j) ^ 2) = (∑ j : Fin b, y (Sum.inr j) ^ 2) →
    f x = f y

/-- Holder conjugate exponent when t is the reciprocal of the original exponent. -/
noncomputable def conjugateExponent (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - t))⁻¹

noncomputable def sphereMeasure (a b : ℕ) : Measure (Ambient a b) :=
  (Measure.hausdorffMeasure ((a + b : ℕ) - (1 : ℝ))).restrict
    (Metric.sphere (0 : Ambient a b) 1)

noncomputable def fourier {a b : ℕ} (f : Ambient a b → ℂ)
    (ξ : Ambient a b) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x

/-- The constant is uniform over all biradial Schwartz functions. -/
def HasRestrictionEstimate (a b : ℕ) (alpha beta : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ f : SchwartzMap (Ambient a b) ℂ, IsBiradial f →
      eLpNorm (fourier f) (conjugateExponent alpha) (sphereMeasure a b) ≤
        ENNReal.ofReal C * eLpNorm f (conjugateExponent beta) volume

theorem main :
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    ∀ alpha beta : ℝ, 0 ≤ alpha → alpha ≤ 1 → 0 ≤ beta → beta ≤ 1 →
    let d : ℝ := a + b
    let m : ℝ := min a b
    HasRestrictionEstimate a b alpha beta ↔
      (beta < (m - 1) / (2 * m) ∧ alpha + beta ≤ 1) ∨
      (beta = (m - 1) / (2 * m) ∧ alpha + beta < 1) ∨
      ((m - 1) / (2 * m) < beta ∧ beta < (d - 1) / (2 * d) ∧
        (d - m) * alpha + (d + m) * beta ≤ d - 1) := by
  sorry

end OMA.S_arxiv_2610_27967
