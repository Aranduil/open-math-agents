import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R2.H1.R2.H2.R1 of step CunninghamChain.infinitely_many_firstKind_chains.R2.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2_H2_R1

open CunninghamChain Finset
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2 (firstKindTerm_add_one)
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → ∃ B : ℕ, ∀ X ≥ B,
    let L := 2^r
    let f (t i : ℕ) := firstKindTerm ((2^L+1)*(t+1)-2) i
    let T := (Ioc X (2*X)).filter fun t => ∀ i ∈ range L, f t i < (f t i).minFac^3
    ∀ J ∈ (range L).powerset, J ≠ ∅ →
      -(T.card : ℤ) ≤ 2^(L+1) * ∑ t ∈ T, ∏ i ∈ J, (-1:ℤ)^((f t i).primeFactorsList.length + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → ∃ B : ℕ, ∀ X ≥ B,
    let L := 2^r
    let f (t i : ℕ) := firstKindTerm ((2^L+1)*(t+1)-2) i
    let T := (Ioc X (2*X)).filter fun t => ∀ i ∈ range L, f t i < (f t i).minFac^3
    ∀ J ∈ (range L).powerset, J ≠ ∅ →
      -(T.card : ℤ) ≤ 2^(L+1) * ∑ t ∈ T, ∏ i ∈ J, (-1:ℤ)^((f t i).primeFactorsList.length + 1)

theorem main : H1 → H2 →
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2_H2_R1
