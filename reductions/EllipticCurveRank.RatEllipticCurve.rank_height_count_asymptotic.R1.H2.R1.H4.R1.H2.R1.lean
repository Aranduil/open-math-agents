import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1_H4_R1

-- Reduction EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H2.R1.H4.R1.H2.R1 of step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H2.R1.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1_H4_R1_H2_R1

open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → r % 2 ≠ 0 → 2 ≤ r → r ≤ 20 → ∀ m : ℕ, 1 ≤ m → ∀ᶠ t : ℕ in atTop,
    ∃ f : Fin (t^((21-r)*m-1)) → RatEllipticCurve, Function.Injective f ∧
      ∀ i, (f i).naiveHeight ≤ 27*t^(24*m) ∧ r ≤ (f i).rank

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → r % 2 ≠ 0 → 2 ≤ r → r ≤ 20 → ∀ m : ℕ, 1 ≤ m → ∀ᶠ t : ℕ in atTop,
    ∃ f : Fin (t^((21-r)*m-1)) → RatEllipticCurve, Function.Injective f ∧
      ∀ i, (f i).naiveHeight ≤ 27*t^(24*m) ∧ r ≤ (f i).rank

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1_H4_R1_H2_R1
