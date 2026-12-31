import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R2.H1.R1.H2.R1 of step CunninghamChain.infinitely_many_firstKind_chains.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1_H2_R1

open Finset ArithmeticFunction CunninghamChain
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2
open scoped Classical
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (R : ℕ), R % 2 = 0 → 4 ≤ R → ∃ r ≥ R,
    let M := 2 ^ (2 ^ r) + 1
    let f := fun u i : ℕ => firstKindTerm (6 * M * u + (5 * M - 3) / 2) i
    (∀ B j : ℕ, j < 2 ^ r + 1 → ∃ u > B, (f u j).Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ∀ i < 2 ^ r + 1, ¬ q ∣ f u i) →
    ∃ u : ℕ, (∏ i ∈ range (2 ^ r + 1), Λ (f u i)) ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (R : ℕ), R % 2 ≠ 0 → 4 ≤ R → ∃ r ≥ R,
    let M := 2 ^ (2 ^ r) + 1
    let f := fun u i : ℕ => firstKindTerm (6 * M * u + (5 * M - 3) / 2) i
    (∀ B j : ℕ, j < 2 ^ r + 1 → ∃ u > B, (f u j).Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ∀ i < 2 ^ r + 1, ¬ q ∣ f u i) →
    ∃ u : ℕ, (∏ i ∈ range (2 ^ r + 1), Λ (f u i)) ≠ 0

theorem main : H1 → H2 →
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro R
  by_cases hc : R % 2 = 0
  · exact @h1 R hc
  · exact @h2 R hc

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1_H2_R1
