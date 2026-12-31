import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (L : ℕ), L % 2 = 0 → L % 2 ≠ 0 → 6 < L → ∃ p : ℕ, 2 < p ∧ ∀ i < L, (firstKindTerm p i).Prime

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro L h0 h1
  exact absurd h0 h1
