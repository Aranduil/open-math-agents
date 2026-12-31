import OMAStatements.S_oeis_a326228

-- Reduction oeis-a326228.R1 of A326228: Primes p such that m - p#/6 or p#/6 - n is not in A002822 (twin ranks), where m (resp. n) is the next larger (resp. smaller) twin 
-- Credit: @adavidzh

namespace OMA.R_oeis_a326228_R1
open OMA.S_oeis_a326228

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → 5 ≤ p →
      let x := primorial p / 6
      (∃ m : ℕ, IsNextLargerTwinRank x m ∧ IsTwinRank (m - x)) ∨
      (∃ n : ℕ, IsNextSmallerTwinRank x n ∧ IsTwinRank (x - n))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → 5 ≤ p →
      let x := primorial p / 6
      (∃ m : ℕ, IsNextLargerTwinRank x m ∧ IsTwinRank (m - x)) ∨
      (∃ n : ℕ, IsNextSmallerTwinRank x n ∧ IsTwinRank (x - n))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a326228.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a326228_R1
