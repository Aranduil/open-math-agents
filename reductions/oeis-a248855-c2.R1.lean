import OMAStatements.S_oeis_a248855_c2

-- Reduction oeis-a248855-c2.R1 of A248855: a(n) is the smallest positive integer m such that if k >= m then a(k+1,n)^(1/(k+1)) <= a(k,n)^(1/k), where a(k,n) is the k-th term
-- Credit: @adavidzh

namespace OMA.R_oeis_a248855_c2_R1
open OMA.S_oeis_a248855_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → d ≤ 3 → (pairStarts d).Infinite ∧
    ∀ k : ℕ, 1 ≤ k → pairPrime d (k + 1) ^ k ≤ pairPrime d k ^ (k + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → d ≤ 3 → (pairStarts d).Infinite ∧
    ∀ k : ℕ, 1 ≤ k → pairPrime d (k + 1) ^ k ≤ pairPrime d k ^ (k + 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a248855_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_oeis_a248855_c2_R1
