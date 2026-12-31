import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R1

-- Reduction EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1.R1.H1.R1 of step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R1_H1_R1

open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∀ S : Finset RatEllipticCurve, (∀ E ∈ S, E ∈ heightLE H) →
      (∑ E ∈ S, if E.rank % 2 = 0 then (H : ℝ) ^ (((min E.rank 20 : ℕ) : ℝ) / 24)
        else 0) ≤
        (H : ℝ) ^ ((21 : ℝ) / 24 + δ) / 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∀ S : Finset RatEllipticCurve, (∀ E ∈ S, E ∈ heightLE H) →
      (∑ E ∈ S, if E.rank % 2 = 0 then (H : ℝ) ^ (((min E.rank 20 : ℕ) : ℝ) / 24)
        else 0) ≤
        (H : ℝ) ^ ((21 : ℝ) / 24 + δ) / 2

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R1_H1_R1
