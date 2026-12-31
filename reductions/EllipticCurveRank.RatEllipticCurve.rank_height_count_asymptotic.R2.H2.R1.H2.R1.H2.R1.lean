import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1

-- Reduction EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R2.H2.R1.H2.R1.H2.R1 of step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open Filter Topology EllipticCurveRank.RatEllipticCurve

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → r % 2 ≠ 0 → r % 2 ≠ 0 → 2 ≤ r → r ≤ 20 →
    ∃ f : ℕ → ℝ, atTop.Tendsto f (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop,
        {E ∈ heightLE H | r ≤ E.rank}.ncard = (H : ℝ) ^ ((21 - r) / 24 + f H)

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → r % 2 ≠ 0 → r % 2 ≠ 0 → 2 ≤ r → r ≤ 20 →
    ∃ f : ℕ → ℝ, atTop.Tendsto f (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop,
        {E ∈ heightLE H | r ≤ E.rank}.ncard = (H : ℝ) ^ ((21 - r) / 24 + f H)

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1
