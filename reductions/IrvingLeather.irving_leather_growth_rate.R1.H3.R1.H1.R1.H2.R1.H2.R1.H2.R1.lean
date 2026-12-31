import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Reduction IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open StableMarriage IrvingLeather

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 300 < n → 0 < n → ∀ p : Profile n,
    (∀ m w, p.manRank m w = (p.womanRank w m).rev) →
    (numStableMatchings p : ℝ) ^ (1/(n : ℝ)) ≤
      ⨆ j : ℕ, (irvingLeatherCount j : ℝ) ^ (1/(2 : ℝ)^j)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 300 < n → 0 < n → ∀ p : Profile n,
    (∀ m w, p.manRank m w = (p.womanRank w m).rev) →
    (numStableMatchings p : ℝ) ^ (1/(n : ℝ)) ≤
      ⨆ j : ℕ, (irvingLeatherCount j : ℝ) ^ (1/(2 : ℝ)^j)

theorem main : H1 → H2 →
    OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
