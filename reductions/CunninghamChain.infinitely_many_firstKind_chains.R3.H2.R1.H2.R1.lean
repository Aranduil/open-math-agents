import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R3.H2.R1.H2.R1 of step CunninghamChain.infinitely_many_firstKind_chains.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1_H2_R1

open CunninghamChain

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 0 < k), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k}

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 0 < k), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k}

theorem main : H1 → H2 →
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k hk
  by_cases hc : k % 2 = 0
  · exact @h1 k hk hc
  · exact @h2 k hk hc

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1_H2_R1
