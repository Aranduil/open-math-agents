import OMAStatements.S_oeis_a276141

-- Reduction oeis-a276141.R1 of A276141: a(1)=2; thereafter a(n) is the least prime > a(n-1) such that 2*a(n-1)+a(n) is a prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a276141_R1
open OMA.S_oeis_a276141

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∃ i j : ℕ, s p i = s 2 j ∧
      (∀ k ≤ i, s p k ≠ 0) ∧ (∀ k ≤ j, s 2 k ≠ 0)

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∃ i j : ℕ, s p i = s 2 j ∧
      (∀ k ≤ i, s p k ≠ 0) ∧ (∀ k ≤ j, s 2 k ≠ 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a276141.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a276141_R1
