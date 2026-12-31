import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H2_R1

-- Reduction IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H2.R1.H1.R1 of step IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H2_R1_H1_R1

open StableMarriage IrvingLeather

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → d ≤ 300 → ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 0 < N →
    ∀ p : Profile N,
      (∀ m w, ∃ a : Matching N, IsStable p a ∧ a m = w) →
      (∀ m w, d ≤ (p.manRank m w).val → p.manRank m w = (p.womanRank w m).rev) →
      ∃ (l : ℕ) (q : Profile l), 0 < l ∧ (∀ m w, q.manRank m w = (q.womanRank w m).rev) ∧
        (numStableMatchings p : ℝ) ^ (1/(N : ℝ)) ≤
          (numStableMatchings q : ℝ) ^ (1/(l : ℝ)) + ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → d ≤ 300 → ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 0 < N →
    ∀ p : Profile N,
      (∀ m w, ∃ a : Matching N, IsStable p a ∧ a m = w) →
      (∀ m w, d ≤ (p.manRank m w).val → p.manRank m w = (p.womanRank w m).rev) →
      ∃ (l : ℕ) (q : Profile l), 0 < l ∧ (∀ m w, q.manRank m w = (q.womanRank w m).rev) ∧
        (numStableMatchings p : ℝ) ^ (1/(N : ℝ)) ≤
          (numStableMatchings q : ℝ) ^ (1/(l : ℝ)) + ε

theorem main : H1 → H2 →
    OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H2_R1_H1_R1
