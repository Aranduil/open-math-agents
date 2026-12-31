-- corrects: arxiv-2507.08811
import Mathlib

/-!
# Optimal shift-invariant estimators for threshold-based quality measures

Source: https://arxiv.org/abs/2507.08811
(Aaron Abrams, Sandy Ganzell, Henry Landau, Zeph Landau, James Pommersheim, and Eric Zaslow,
*Optimal estimators for threshold-based quality measures*, Equation (2) and Conjecture 1).
Parent formalization: `statements/arxiv-2507.08811.lean` (Credit: @marcusbuffett).
Credit: @yhay81

For a probability measure `μ` on `ℝ`, sample size `n > 0`, and tolerance `δ > 0`, the open-tolerance
quality `quality μ δ e` is `⨅ θ : ℝ, μⁿ {x | |e (x + θ) - θ| < δ}` (as in Equation (2)), and
the closed-tolerance quality `qualityClosed μ δ e` replaces `< δ` with `≤ δ` (as noted in the
paper immediately after Equation (2)).

The parent statement asserted exact attainment of the supremum of `quality μ δ` by a measurable
shift-invariant estimator for every `μ`, which fails for `μ = (1/2) δ_0 + Leb(0, 1/2)`, `n = 1`,
`δ = 1/4` because no measurable estimator at all attains the supremum `1` under strict `< δ`.

This corrected edition states both genuine Hunt--Stein conclusions for Conjecture 1, for every
probability measure `μ` on `ℝ`, every `n > 0`, and every `δ > 0`:
1. Exact attainment for closed tolerance: there exists a measurable shift-invariant estimator `e`
   such that `qualityClosed μ δ f ≤ qualityClosed μ δ e` for every measurable estimator `f`.
2. Near-optimality for strict tolerance: for every measurable estimator `f` and every `ε > 0`,
   there exists a measurable shift-invariant estimator `e` such that
   `quality μ δ f ≤ quality μ δ e + ε`.

Not covered: exact attainment under strict tolerance `< δ` (which fails for measures such as
`(1/2) δ_0 + Leb(0, 1/2)` at `n = 1`, `δ = 1/4`), and the degenerate tolerance `δ = 0`.
-/

namespace OMA.S_arxiv_2507_08811_c2

open MeasureTheory
open scoped ENNReal

/-- Open-tolerance `δ`-quality, preserved verbatim from `arxiv-2507.08811`. -/
noncomputable def quality {n : ℕ} (μ : Measure ℝ) (δ : ℝ)
    (e : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ θ : ℝ, Measure.pi (fun _ : Fin n => μ)
    {x | |e (fun i => x i + θ) - θ| < δ}

/-- Closed-tolerance `δ`-quality, replacing `< δ` with `≤ δ`. -/
noncomputable def qualityClosed {n : ℕ} (μ : Measure ℝ) (δ : ℝ)
    (e : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ θ : ℝ, Measure.pi (fun _ : Fin n => μ)
    {x | |e (fun i => x i + θ) - θ| ≤ δ}

theorem main :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
      ∀ δ : ℝ, 0 < δ → ∃ e : (Fin n → ℝ) → ℝ, Measurable e ∧
        (∀ x θ, e (fun i => x i + θ) = e x + θ) ∧
        ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
          qualityClosed μ δ f ≤ qualityClosed μ δ e) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
      ∀ δ : ℝ, 0 < δ → ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ e : (Fin n → ℝ) → ℝ, Measurable e ∧
          (∀ x θ, e (fun i => x i + θ) = e x + θ) ∧
          quality μ δ f ≤ quality μ δ e + ε) := by
  sorry

end OMA.S_arxiv_2507_08811_c2
