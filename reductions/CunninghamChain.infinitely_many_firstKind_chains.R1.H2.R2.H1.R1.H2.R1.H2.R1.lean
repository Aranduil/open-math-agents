import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H1.R1.H2.R1.H2.R1 of step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1_H2_R1

open CunninghamChain
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → L % 2 ≠ 0 → 6 < L → ∃ p : ℕ, 2 < p ∧ ∀ i < L, (firstKindTerm p i).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → L % 2 ≠ 0 → 6 < L → ∃ p : ℕ, 2 < p ∧ ∀ i < L, (firstKindTerm p i).Prime

theorem main : H1 → H2 →
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1_H2_R1
