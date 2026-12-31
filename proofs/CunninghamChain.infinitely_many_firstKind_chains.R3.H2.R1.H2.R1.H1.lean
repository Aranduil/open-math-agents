import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1_H2_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction CunninghamChain.infinitely_many_firstKind_chains.R3.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (k : ℕ) (hk : 0 < k), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k}

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1_H2_R1.H1 := by
  intro k _ h0 h1
  exact absurd h0 h1
