import OMAStatements.S_oeis_a244308

-- Reduction oeis-a244308.R1 of A244308: Positive integers n such that all the gaps prime(n+i+1) - prime(n+i) (i = 0, ..., 12) belong to the set {g > 0: g - 1 and g + 1 ar
-- Credit: @adavidzh

namespace OMA.R_oeis_a244308_R1
open OMA.S_oeis_a244308

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m →
    Set.Infinite {n : ℕ | 0 < n ∧ ∀ i < m,
      let g := primeGapAt (n + i)
      0 < g ∧ (g - 1).Prime ∧ (g + 1).Prime}

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m →
    Set.Infinite {n : ℕ | 0 < n ∧ ∀ i < m,
      let g := primeGapAt (n + i)
      0 < g ∧ (g - 1).Prime ∧ (g + 1).Prime}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a244308.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a244308_R1
