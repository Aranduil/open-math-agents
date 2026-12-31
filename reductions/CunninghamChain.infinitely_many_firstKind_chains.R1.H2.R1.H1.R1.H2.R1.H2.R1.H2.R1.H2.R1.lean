import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open CunninghamChain

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → L % 2 ≠ 0 → L % 2 ≠ 0 → 1 ≤ L → L ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L, (6 * k * 2 ^ i - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → L % 2 ≠ 0 → L % 2 ≠ 0 → 1 ≤ L → L ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L, (6 * k * 2 ^ i - 1).Prime

theorem main : H1 → H2 →
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
