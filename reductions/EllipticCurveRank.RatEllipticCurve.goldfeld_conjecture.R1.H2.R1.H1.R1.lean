import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1
import Mathlib

/-!
# Finite analytic order for quadratic twists via a normalized completion

Credit to @mjkang-estrella (Codex, gpt-6.3-astra and Claude Opus 5.5).
The completion is the rational case of the elliptic modularity clause in
constantterm/gln, after absorbing the conductor power into the completion.
https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/EllipticCurves/Modularity/Statement.lean#L27-L39

H2 and H3 remove both the nonvanishing requirement and the order requirement
from H1. In particular the Riemann hypothesis is unnecessary in this step.
-/
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1_H1_R1

open Complex WeierstrassCurve

/-- Completion on the entire plane with the ordinary Dirichlet sum on the right. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (fun n => (W.LFunction n : ℂ)) s
        (Λ s * (Gammaℂ s)⁻¹)

/-- The place product has multiplicative coefficients, with first coefficient one. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    W.LFunction.IsMultiplicative

/-- Recover finite order at every point for any such normalized Dirichlet series. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℂ), f 1 = 1 → ∀ Λ : ℂ → ℂ, Differentiable ℂ Λ →
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum f s (Λ s * (Gammaℂ s)⁻¹)) →
    ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries f s) ∧
      ∀ z : ℂ, ∃ a : ℕ, meromorphicOrderAt L z = a

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1.H1 := by
  intro modular coeff order E d hd
  have h := E.isElliptic_quadraticTwist hd
  let W : WeierstrassCurve ℚ := E.quadraticTwist d
  obtain ⟨Λ,hΛ,e⟩ := @modular W h
  obtain ⟨L,an,eq,ord⟩ := order (fun n => (W.LFunction n : ℂ))
    (by rw [(coeff ℚ W).map_one,Int.cast_one]) Λ hΛ e
  obtain ⟨a,ha⟩ := ord 1
  exact ⟨L,a,⟨fun z => (an z).meromorphicAt,eq⟩,ha⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1_H1_R1
